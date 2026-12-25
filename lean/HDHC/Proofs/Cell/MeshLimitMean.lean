module

public import HDHC.Bridge.Response
public import HDHC.Defs.SanityField
public import HDHC.Proofs.Cell.MeshDomination
public import HDHC.Proofs.Cell.MeshLimit
public import HDHC.Statements.Cell.MeshLimitMean
public import HDHC.Statements.Cell.RobinMeasurable
public import HDHC.Statements.Cell.RobinNetwork
public import HDHC.Statements.Cube.CubeMeasurable
public import HDHC.Statements.Cube.CubeWellPosed

/-!
# Proof of `MeshLimitMean.Stmt`

Dominated convergence: the limit is `MeshLimit`, the bound is `MeshDomination`, integrable by
stationarity, and `M_{ε,L}[b]` is measurable by the measurability of the Robin maps and of the cube
problem. Hypotheses: `CellPrice.Stmt`, `CellContacts.Stmt`, `RobinNetwork.Stmt`,
`RobinMeasurable.Stmt`, `CubeWellPosed.Stmt` and `CubeMeasurable.Stmt`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace HDHC

namespace MeshLimitMean

open MeshDomination

variable {d : ℕ}

theorem integrable_blockForm {P : Measure (CoeffSpace d)} {E : CoeffSpace d → BlockMat d}
    (hE : ∀ α β, Integrable (fun a => blockMatEntry (E a) α β) P) (b : BlockVec d) :
    Integrable (fun a => blockForm (E a) b) P := by
  have h11 : ∀ i j, Integrable (fun a => (E a).upperLeft i j) P := fun i j =>
    hE (.inl i) (.inl j)
  have h12 : ∀ i j, Integrable (fun a => (E a).upperRight i j) P := fun i j =>
    hE (.inl i) (.inr j)
  have h21 : ∀ i j, Integrable (fun a => (E a).lowerLeft i j) P := fun i j =>
    hE (.inr i) (.inl j)
  have h22 : ∀ i j, Integrable (fun a => (E a).lowerRight i j) P := fun i j =>
    hE (.inr i) (.inr j)
  have h : ∀ (A B : CoeffSpace d → Mat d), (∀ i j, Integrable (fun a => A a i j) P) →
      (∀ i j, Integrable (fun a => B a i j) P) → ∀ (x y z : Vec d),
      Integrable (fun a => vecDot x (matVecMul (A a) y + matVecMul (B a) z)) P := by
    intro A B hA hB x y z
    refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
    exact (integrable_finsetSum _ fun j _ => (hA i j).mul_const _).add
      (integrable_finsetSum _ fun j _ => (hB i j).mul_const _)
  exact (h _ _ h11 h12 b.1 b.1 b.2).add (h _ _ h21 h22 b.2 b.1 b.2)

theorem measurable_blockForm {E : CoeffSpace d → BlockMat d}
    (hE : ∀ α β, Measurable fun a => blockMatEntry (E a) α β) (b : BlockVec d) :
    Measurable fun a => blockForm (E a) b := by
  have h11 : ∀ i j, Measurable fun a => (E a).upperLeft i j := fun i j => hE (.inl i) (.inl j)
  have h12 : ∀ i j, Measurable fun a => (E a).upperRight i j := fun i j => hE (.inl i) (.inr j)
  have h21 : ∀ i j, Measurable fun a => (E a).lowerLeft i j := fun i j => hE (.inr i) (.inl j)
  have h22 : ∀ i j, Measurable fun a => (E a).lowerRight i j := fun i j => hE (.inr i) (.inr j)
  have h : ∀ (A B : CoeffSpace d → Mat d), (∀ i j, Measurable fun a => A a i j) →
      (∀ i j, Measurable fun a => B a i j) → ∀ (x y z : Vec d),
      Measurable fun a => vecDot x (matVecMul (A a) y + matVecMul (B a) z) := by
    intro A B hA hB x y z
    refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
    exact (Finset.measurable_sum _ fun j _ => (hA i j).mul_const _).add
      (Finset.measurable_sum _ fun j _ => (hB i j).mul_const _)
  exact (h _ _ h11 h12 b.1 b.1 b.2).add (h _ _ h21 h22 b.2 b.1 b.2)

/-- `M_{ε,L}[b]` is a measurable function of the field. -/
theorem measurable_cubePrice_field (hN : RobinNetwork.Stmt) (hc : CellContacts.Stmt)
    (hR : RobinMeasurable.Stmt) (hW : CubeWellPosed.Stmt) (hM : CubeMeasurable.Stmt) [NeZero d]
    {n : ℕ} {F : Finset (Fin d → ℤ)} (hF : F.Nonempty)
    (Λ : CoeffSpace d → (Fin d → ℤ) → CellMap d n)
    (hΛ : ∀ a z, IsCellRobinMap a.field z (Λ a z)) (b : BlockVec d) :
    Measurable fun a => cubePrice (Λ a) F b := by
  obtain ⟨rule, -, hrule⟩ := hR d n
  have hnet := fun (a : CoeffSpace d) (z : Fin d → ℤ) =>
    hN d (unitCell z).toBox (unitCell_isNondegenerate z) a.field (isEllipticOn_unitCell a z) _ _
      (isValid_contacts hc z n)
  have huniq : ∀ (z : Fin d → ℤ), (fun a => Λ a z) = fun a => rule (translateCoeff z a) := by
    intro z
    funext a
    exact (hnet a z).1.unique (hΛ a z) ((hrule z).1 a)
  have hmeas : ∀ z : Fin d → ℤ, Measurable fun a => Λ a z := fun z => by
    rw [huniq z]
    exact (hrule z).2.mono (coeffSigma_le _) le_rfl
  have hirr : ∀ a, ∀ z ∈ F, IsNetwork (Λ a z) ∧ IsIrreducible (Λ a z) := fun a z _ =>
    have h := (hnet a z).2 _ (hΛ a z)
    ⟨h.1, h.2.1⟩
  have heq : (fun a => cubePrice (Λ a) F b) =
      fun a => blockForm (cubeMatrix (Λ a) F) b := by
    funext a
    exact (((hW d n F hF).2 (Λ a) (hirr a)).2.1 b).symm
  rw [heq]
  refine measurable_blockForm (fun α β => ?_) b
  obtain ⟨m, hm, he⟩ := hM d n F hF α β
  have h : (fun a => blockMatEntry (cubeMatrix (Λ a) F) α β) =
      fun a => m fun z => Λ a z.1 := funext fun a => he (Λ a) (hirr a)
  rw [h]
  exact hm.comp (Measurable.of_eval fun z : F => hmeas z.1)

/-- `A(C_z)[b]` is integrable, by stationarity. -/
theorem integrable_responseForm_unitCell {P : Measure (CoeffSpace d)} (hst : IsStationaryLaw P)
    (h1 : HasFiniteResponse P (unitCell 0).toSet) (z : Fin d → ℤ) (b : BlockVec d) :
    Integrable (fun a : CoeffSpace d => responseForm (unitCell z).toSet a.field b) P := by
  have h0 : Integrable
      (fun a : CoeffSpace d => responseForm (unitCell 0).toSet a.field b) P := by
    refine (integrable_blockForm h1.integrable b).congr (Eventually.of_forall fun a => ?_)
    exact blockForm_responseMatrix a (unitCell 0) one_pos b
  rw [← hst z] at h0
  refine (h0.comp_measurable (measurable_translateCoeff z)).congr
    (Eventually.of_forall fun a => ?_)
  have hcube : (unitCell (0 : Fin d → ℤ)).affineImage (intVec z) 1 = unitCell z := by
    refine Cube.ext ?_ (one_mul _)
    funext i
    simp [Cube.affineImage, unitCell, intVec]
  change responseForm (unitCell 0).toSet (translateCoeff z a).field b = _
  rw [responseForm_translateCoeff, hcube]

end MeshLimitMean

open MeshDomination MeshLimitMean

/-- **Lemma 2.2 in expectation.** -/
theorem MeshLimitMean.proof_of (hP : CellPrice.Stmt) (hc : CellContacts.Stmt)
    (hN : RobinNetwork.Stmt) (hR : RobinMeasurable.Stmt) (hW : CubeWellPosed.Stmt)
    (hM : CubeMeasurable.Stmt) : MeshLimitMean.Stmt := by
  intro d _ P hprob hst h1 L hLodd hfin Λ hΛ b M A
  have hL : 0 < L := hLodd.pos
  set F := cubeCells (centeredBase d L) L with hF
  set B := vecNormSq b.1 + vecNormSq b.2 with hB
  have hB0 : 0 ≤ B := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  set g : CoeffSpace d → ℝ := fun a =>
    ((L : ℝ) ^ d)⁻¹ * ∑ z ∈ F, responseForm (unitCell z).toSet a.field b + 2 * d ^ 2 * B with hg
  have hgi : Integrable g P :=
    ((integrable_finsetSum _ fun z _ =>
      integrable_responseForm_unitCell hst h1 z b).const_mul _).add (integrable_const _)
  have hA : Integrable A P := by
    refine (integrable_blockForm hfin.integrable b).congr (Eventually.of_forall fun a => ?_)
    exact blockForm_responseMatrix a (centeredCube d L) (Nat.cast_pos.2 hL) b
  have hMm : ∀ n, Measurable (M n) := fun n =>
    measurable_cubePrice_field hN hc hR hW hM (cubeCells_nonempty _ hL) (Λ n) (hΛ n) b
  have hbound : ∀ n a, 0 ≤ M n a ∧ M n a ≤ g a := by
    intro n a
    have h := MeshDomination.proof_of hP hc d a (centeredBase d L) L hL n (Λ n a) (hΛ n a) b
    refine ⟨h.1, h.2.1.trans (add_le_add le_rfl ?_)⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (mesh_le_one n)) hB0
  have hMi : ∀ n, Integrable (M n) P := fun n => by
    refine hgi.mono' (hMm n).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (hbound n a).1]
    exact (hbound n a).2
  refine ⟨hMi, hA, ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n a => |M n a - A a|)
    (f := fun _ => 0) (fun a => g a + |A a|)
    (fun n => ((hMi n).sub hA).abs.aestronglyMeasurable) (hgi.add hA.abs)
    (fun n => Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (hbound n a).1]
      exact (hbound n a).2)
    (Eventually.of_forall fun a => by
      have h2 := MeshLimit.proof_of hP hc d a L hLodd (fun n => Λ n a) (fun n z => hΛ n a z) b
      have h3 := (h2.sub_const (A a)).abs
      rwa [sub_self, abs_zero] at h3)
  rwa [integral_zero] at h

end HDHC
