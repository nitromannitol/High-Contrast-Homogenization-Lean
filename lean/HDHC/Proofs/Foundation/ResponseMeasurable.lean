module

public import HDHC.Proofs.Foundation.ResponseMeasurable.Representative
public import HDHC.Proofs.Foundation.ResponseMeasurable.Competitors
public import HDHC.Statements.Foundation.ResponseMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.Matrix

/-!
# `HDHC.ResponseMeasurable.Stmt`: `A(Q)` is measurable for the σ-field of the field in `Q`

`A(Q)[b]` is the infimum of the energies of countably many competitors, the same for every field,
and each energy is an integral over `Q` of a function jointly measurable in the field and the point.
-/

public section

open MeasureTheory

namespace HDHC

namespace F2

variable {d : ℕ}

/-- The energy density is measurable in a matrix given by its entries and in the pair. -/
private theorem measurable_pairEnergy {α : Type*} [MeasurableSpace α]
    {M : α → Fin d → Fin d → ℝ} (hM : ∀ i j, Measurable fun p => M p i j)
    {Y : α → BlockVec d} (hY : Measurable Y) :
    Measurable fun p => pairEnergy (Matrix.of (M p)) (Y p) := by
  have hS : Measurable fun p => fun i j => symmPart (Matrix.of (M p)) i j := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    simp only [symmPart, Matrix.of_apply]
    exact ((hM i j).add (hM j i)).div_const 2
  have hinv : ∀ i j, Measurable fun p => (symmPart (Matrix.of (M p)))⁻¹ i j := by
    intro i j
    have hdet : Continuous fun N : Fin d → Fin d → ℝ => (Matrix.of N).det :=
      Continuous.matrix_det continuous_id
    have hadj : Continuous fun N : Fin d → Fin d → ℝ => (Matrix.of N).adjugate i j :=
      (Continuous.matrix_adjugate (A := fun N : Fin d → Fin d → ℝ => Matrix.of N)
        continuous_id).matrix_elem i j
    have h : Measurable fun N : Fin d → Fin d → ℝ => (Matrix.of N)⁻¹ i j := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      exact hdet.measurable.inv.mul hadj.measurable
    exact h.comp hS
  have hK : ∀ i j, Measurable fun p => skewPart (Matrix.of (M p)) i j := by
    intro i j
    simp only [skewPart, Matrix.of_apply]
    exact ((hM i j).sub (hM j i)).div_const 2
  have hS' : ∀ i j, Measurable fun p => symmPart (Matrix.of (M p)) i j := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hS)
  have h1 : ∀ i, Measurable fun p => (Y p).1 i := fun i =>
    (measurable_pi_apply i).comp hY.fst
  have h2 : ∀ i, Measurable fun p => (Y p).2 i := fun i =>
    (measurable_pi_apply i).comp hY.snd
  have hw : ∀ i, Measurable fun p =>
      (Y p).2 i - ∑ j, skewPart (Matrix.of (M p)) i j * (Y p).1 j := fun i =>
    (h2 i).sub (Finset.measurable_fun_sum _ fun j _ => (hK i j).mul (h1 j))
  simp only [pairEnergy, vecDot, matVecMul, Pi.sub_apply]
  refine Measurable.add ?_ ?_
  · exact Finset.measurable_fun_sum _ fun i _ => (h1 i).mul
      (Finset.measurable_fun_sum _ fun j _ => (hS' i j).mul (h1 j))
  · exact Finset.measurable_fun_sum _ fun i _ => (hw i).mul
      (Finset.measurable_fun_sum _ fun j _ => (hinv i j).mul (hw j))

/-- `A(Q)[b]` is measurable for the σ-field of the field in `Q`. -/
theorem measurable_responseForm (Q : Cube d) (hQ : 0 < Q.side) (b : BlockVec d) :
    Measurable[coeffSigma d Q.toSet] fun a : CoeffSpace d => responseForm Q.toSet a.field b := by
  obtain ⟨Y, hY, hform⟩ := exists_countable_competitors Q hQ b
  obtain ⟨M, hM, hMa⟩ := exists_measurable_representative (d := d) Q.isOpen
  let _ : MeasurableSpace (CoeffSpace d) := coeffSigma d Q.toSet
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by
    rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
    exact Q.volume_ne_top⟩
  have heq : (fun a : CoeffSpace d => responseForm Q.toSet a.field b) = fun a =>
      ⨅ n, volumeAverage Q.toSet
        (fun x => pairEnergy (Matrix.of (M (a, x))) ((hY n).mk (Y n) x)) := by
    funext a
    rw [hform a]
    refine iInf_congr fun n => volumeAverage_congr_ae ?_
    filter_upwards [hMa a, (hY n).ae_eq_mk] with x hx hxY
    rw [hx, ← hxY]
  rw [heq]
  refine Measurable.iInf fun n => ?_
  have h : Measurable fun p : CoeffSpace d × Vec d =>
      pairEnergy (Matrix.of (M p)) ((hY n).mk (Y n) p.2) :=
    measurable_pairEnergy hM ((hY n).stronglyMeasurable_mk.measurable.comp measurable_snd)
  exact ((h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict Q.toSet)).measurable).const_mul _

end F2

theorem ResponseMeasurable.proof : ResponseMeasurable.Stmt := by
  intro d _ Q hQ α β
  let _ : MeasurableSpace (CoeffSpace d) := coeffSigma d Q.toSet
  have h := F2.measurable_responseForm Q hQ
  have heq : (fun a : CoeffSpace d => blockMatEntry (responseMatrix Q.toSet a.field) α β) =
      fun a => if α = β then responseForm Q.toSet a.field (blockBasis α)
        else (responseForm Q.toSet a.field (blockBasis α + blockBasis β) -
          responseForm Q.toSet a.field (blockBasis α) -
          responseForm Q.toSet a.field (blockBasis β)) / 2 := by
    funext a
    cases α <;> cases β <;> rfl
  rw [heq]
  by_cases hαβ : α = β
  · simp only [ite_eq_left hαβ]
    exact h _
  · simp only [ite_eq_right hαβ]
    exact (((h _).sub (h _)).sub (h _)).div_const 2

end HDHC
