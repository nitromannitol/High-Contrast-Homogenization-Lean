module

public import HDHC.Statements.CellFour.InnerMeanMeasurable
import HDHC.Proofs.Cell.Closing
import HDHC.Proofs.Cell.RobinNetwork.Map
import HDHC.Proofs.CellFour.NodeCubes
import HDHC.Proofs.CellFour.RefinedNetworks
import HDHC.Proofs.Cell.RobinMean

/-!
# Proof of `InnerMeanMeasurable.Stmt`

The entry at a node `p` and a terminal `x` is the mean over the cube of `p` of the forward extension
of the voltage that is `1` at `x`. It is measurable by `ForwardMeanMeasurable`, and the means of the
extension of a general voltage are given by the matrix because the problem is linear.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

theorem InnerMeanMeasurable.proof : InnerMeanMeasurable.Stmt := by
  intro d _ n b N
  have hD : ∀ p : InnerNode d b N, IsTriadicDescendant (unitCell 0) p.cube := fun p =>
    (NodeCubes.proof d b).1 N p
  choose rule hmeas hrule using fun (p : InnerNode d b N) (x : Terminal d n) =>
    ForwardMeanMeasurable.proof d n (Pi.single x 1) p.cube (hD p)
  refine ⟨fun a => Matrix.of fun p x => rule p x a, ?_, fun a f => ?_⟩
  · let := coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet
    exact measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun x => hmeas p x
  have hO : (unitCell (0 : Fin d → ℤ)).toBox.IsNondegenerate := C6.cell_nondeg 0
  have ha := RobinMean.ellipticOn_unitCell a (0 : Fin d → ℤ)
  obtain ⟨h𝒦, -⟩ := CellContacts.proof d (unitCell 0) (by norm_num [unitCell]) n (mesh n)⁻¹
    (inv_pos.2 (C6.mesh_pos n))
  choose u g hu using fun x : Terminal d n =>
    (ForwardExtension.proof d _ hO a.field ha _ _ h𝒦 (Pi.single x 1)).1
  have hsum : ∀ s : Finset (Terminal d n), ∃ (w : H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
      (k : Vec d → ℝ), IsForwardExtension (unitCell 0).toBox
        ((unitCell 0).contacts n (mesh n)⁻¹) a.field
        (fun y => ∑ x ∈ s, f x * Pi.single (M := fun _ => ℝ) x 1 y) w k ∧
      ∀ z, w.toFun z = ∑ x ∈ s, f x * (u x).toFun z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨C3.const _ 0, fun _ => 0, ?_, fun z => by simp [C3.const]⟩
      simp only [Finset.sum_empty]
      exact C3.isForwardExtension_const hO 0
    | insert i s hi ih =>
      obtain ⟨w, k, hw, hwu⟩ := ih
      refine ⟨C3.add (C3.smul (f i) (u i)) w, fun y => f i * g i y + k y, ?_, fun z => ?_⟩
      · simp only [Finset.sum_insert hi]
        exact C3.isForwardExtension_add hO ha (C3.isForwardExtension_smul (f i) (hu i)) hw
      · rw [Finset.sum_insert hi, ← hwu]
        rfl
  obtain ⟨w, k, hw, hwu⟩ := hsum Finset.univ
  refine ⟨w, k, ?_, fun p => ?_⟩
  · have e : (fun y => ∑ x, f x * Pi.single (M := fun _ => ℝ) x 1 y) = f := by
      funext y
      simp [Pi.single_apply]
    rwa [e] at hw
  have htr : translateCoeff (0 : Fin d → ℤ) a = a := translateCoeff_zero a
  have haff : p.cube.affineImage (intVec (0 : Fin d → ℤ)) 1 = p.cube := by
    ext i
    · simp [Cube.affineImage, intVec]
    · simp [Cube.affineImage]
  have hmean : ∀ x, volumeAverage p.cube.toSet (u x).toFun = rule p x a := fun x => by
    have := hrule p x a 0 (u x) (g x) (hu x)
    rwa [haff, htr] at this
  have hsub : p.cube.toSet ⊆ (unitCell (0 : Fin d → ℤ)).toSet :=
    C3.toSet_subset_of_isTriadicDescendant (hD p) one_pos
  have : IsFiniteMeasure (volume.restrict p.cube.toSet) :=
    ⟨by
      rw [Measure.restrict_apply_univ, ← Cube.toBox_toSet]
      exact lt_top_iff_ne_top.2 p.cube.toBox.volume_ne_top⟩
  have hint : ∀ x, Integrable (u x).toFun (volume.restrict p.cube.toSet) := fun x => by
    exact ((u x).memL2.mono_measure (Measure.restrict_mono
      (hsub.trans (Cube.toBox_toSet _).symm.subset) le_rfl)).integrable one_le_two
  have e : ∫ y in p.cube.toSet, w.toFun y = ∑ x, f x * ∫ y in p.cube.toSet, (u x).toFun y := by
    simp only [hwu]
    rw [integral_finsetSum _ fun x _ => (hint x).const_mul _]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  change volumeAverage p.cube.toSet w.toFun = ∑ x, rule p x a * f x
  simp only [← hmean]
  unfold volumeAverage
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end HDHC
