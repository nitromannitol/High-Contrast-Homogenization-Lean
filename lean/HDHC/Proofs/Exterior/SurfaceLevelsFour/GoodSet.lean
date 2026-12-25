module

public import HDHC.Proofs.CellFour.CellNetworks
public import HDHC.Proofs.Cube.PriceForm
public import HDHC.Proofs.Exterior.SurfaceLevels
public import HDHC.Proofs.Network.ReductionClosed
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The properties of a network with nodes form measurable sets

Helper for `SurfaceLevelsFour` (case `d = 4`; Theorem E32b). The claims of Proposition
4.1(i)-(ii) are known for almost every field. To pass them to the law of the array of the cell data
one needs that they are measurable events of the data: the elimination is a solvability of a linear
system, (4.4) and the comparisons of energy and pairing are closed, and the comparison of the prices
is a countable intersection.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.X10

/-- A real matrix has the Borel σ-field of the product topology. -/
theorem borelSpace_matrix (X Y : Type*) [Countable X] [Countable Y] :
    BorelSpace (Matrix X Y ℝ) :=
  inferInstanceAs (BorelSpace (X → Y → ℝ))

/-- The product topology of real matrices is second countable. -/
theorem secondCountable_matrix (X Y : Type*) [Countable X] [Countable Y] :
    SecondCountableTopology (Matrix X Y ℝ) :=
  inferInstanceAs (SecondCountableTopology (X → Y → ℝ))

attribute [local instance] borelSpace_matrix secondCountable_matrix

/-- The existence of a solution of a closed system in a proper space is a measurable event: it is
a countable union of closed sets. -/
theorem measurableSet_exists_of_isClosed {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup β] [ProperSpace β] {C : Set (α × β)}
    (hC : IsClosed C) : MeasurableSet {a | ∃ b, (a, b) ∈ C} := by
  have : {a | ∃ b, (a, b) ∈ C} = ⋃ N : ℕ,
      Prod.fst '' {p : α × Metric.closedBall (0 : β) N | (p.1, (p.2 : β)) ∈ C} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨N, hN⟩ := exists_nat_ge ‖b‖
      exact ⟨N, (a, ⟨b, mem_closedBall_zero_iff.2 hN⟩), hb, rfl⟩
    · rintro ⟨N, p, hp, rfl⟩
      exact ⟨p.2, hp⟩
  rw [this]
  refine MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
  have : CompactSpace (Metric.closedBall (0 : β) N) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact isClosedMap_fst_of_compactSpace _
    (hC.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- The elimination is a measurable event of the two matrices. -/
theorem measurableSet_isElimination {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] :
    MeasurableSet {p : Matrix (X ⊕ Y) (X ⊕ Y) ℝ × Matrix X X ℝ | IsElimination p.1 p.2} := by
  -- it is enough to extend the unit voltages
  let C : X → Set ((Matrix (X ⊕ Y) (X ⊕ Y) ℝ × Matrix X X ℝ) × (Y → ℝ)) := fun x =>
    {q | (∀ y, (q.1.1 *ᵥ Sum.elim (Pi.single x 1) q.2) (Sum.inr y) = 0) ∧
      ∀ x', (q.1.2 *ᵥ Pi.single x 1) x' = (q.1.1 *ᵥ Sum.elim (Pi.single x 1) q.2) (Sum.inl x')}
  have hC : ∀ x, IsClosed (C x) := fun x => by
    have hv : Continuous fun q : (Matrix (X ⊕ Y) (X ⊕ Y) ℝ × Matrix X X ℝ) × (Y → ℝ) =>
        q.1.1 *ᵥ Sum.elim (Pi.single x 1) q.2 := by
      refine continuous_fst.fst.matrix_mulVec (continuous_pi fun i => ?_)
      cases i with
      | inl x' => exact continuous_const
      | inr y => exact (continuous_apply y).comp continuous_snd
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun y => ?_) (isClosed_iInter fun x' => ?_)
    · exact isClosed_eq ((continuous_apply _).comp hv) continuous_const
    · exact isClosed_eq ((continuous_apply _).comp
        (continuous_fst.snd.matrix_mulVec continuous_const)) ((continuous_apply _).comp hv)
  have : {p : Matrix (X ⊕ Y) (X ⊕ Y) ℝ × Matrix X X ℝ | IsElimination p.1 p.2} =
      ⋂ x : X, {p | ∃ g, (p, g) ∈ C x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x
      obtain ⟨fh, hext, hΛ⟩ := h (Pi.single x 1)
      have hfh : Sum.elim (Pi.single x 1) (fun y => fh (Sum.inr y)) = fh := by
        funext i
        cases i with
        | inl x' => exact (hext.eq_terminal x').symm
        | inr y => rfl
      refine ⟨fun y => fh (Sum.inr y), ?_, fun x' => ?_⟩
      · intro y
        rw [hfh]
        exact hext.eq_zero y
      · rw [hfh]
        exact hΛ x'
    · intro h f
      choose g hg0 hg1 using h
      set fh : X ⊕ Y → ℝ := ∑ x, f x • Sum.elim (Pi.single x 1) (g x) with hfh
      have hf : ∑ x, f x • (Pi.single x (1 : ℝ) : X → ℝ) = f := by
        simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
        exact Finset.univ_sum_single f
      have hmul : p.1 *ᵥ fh = ∑ x, f x • (p.1 *ᵥ Sum.elim (Pi.single x 1) (g x)) := by
        rw [hfh, mulVec_sum]
        simp only [mulVec_smul]
      refine ⟨fh, ⟨fun x' => ?_, fun y => ?_⟩, fun x' => ?_⟩
      · have := congrFun hf x'
        simpa [hfh, Finset.sum_apply] using this
      · change (p.1 *ᵥ fh) (Sum.inr y) = 0
        simp [hmul, Finset.sum_apply, hg0]
      · conv_lhs => rw [← hf]
        rw [mulVec_sum, hmul]
        simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [hg1]
  rw [this]
  exact MeasurableSet.iInter fun x => measurableSet_exists_of_isClosed (hC x)

theorem isClosed_hasNodeBound {d n b N : ℕ} (k : ℕ) (M : ℝ) :
    IsClosed {T : RefinedMap d n b N | HasNodeBound k M T} := by
  simp only [HasNodeBound, Set.ofPred_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_iInter fun ℓ =>
    isClosed_iInter fun _ => isClosed_le ?_ ?_
  · unfold pairing
    fun_prop
  · unfold energy pairing
    fun_prop

/-- (4.4) and the elimination form a measurable event of the pair of maps. -/
theorem measurableSet_isNodeNetwork {d n b N : ℕ} (l M : ℝ) :
    MeasurableSet {p : RefinedMap d n b N × CellMap d n | IsNodeNetwork l M p.1 p.2} := by
  have : {p : RefinedMap d n b N × CellMap d n | IsNodeNetwork l M p.1 p.2} =
      {_p | nodeDepth l ≤ N} ∩ (Prod.fst ⁻¹' {T | IsNetwork T} ∩
        ((fun p => (p.1, l • p.2)) ⁻¹' {q | IsElimination q.1 q.2} ∩
          Prod.fst ⁻¹' {T | HasNodeBound (nodeDepth l) M T})) := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [this]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact (isClosed_setOf_isNetwork.preimage continuous_fst).measurableSet
  · have h : Measurable fun p : RefinedMap d n b N × CellMap d n => (p.1, l • p.2) :=
      (continuous_fst.prodMk (continuous_snd.const_smul l)).measurable
    exact h measurableSet_isElimination
  · exact ((isClosed_hasNodeBound _ _).preimage continuous_fst).measurableSet

/-- The comparison (4.3) of a map `A` at the lower level with a map `B` at the higher level, `s`
the square root of the quotient of the levels, with the prices written as forms. -/
def ComparedForm {d n : ℕ} (κ s : ℝ) (A B : CellMap d n) : Prop :=
  (∀ f : Terminal d n → ℝ, energy A f ≤ κ * s * energy B f ∧ energy B f ≤ κ * s * energy A f) ∧
  (∀ z f : Terminal d n → ℝ,
    |pairing A z f + pairing B f z| ≤ κ * √s * √(energy B z * energy A f)) ∧
  ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
    CubeQ1.priceForm A (f, h) (f, h) ≤ κ * s * CubeQ1.priceForm B (f, h) (f, h) ∧
    CubeQ1.priceForm B (f, h) (f, h) ≤ κ * s * CubeQ1.priceForm A (f, h) (f, h)

theorem measurableSet_comparedForm {d n : ℕ} (κ s : ℝ) :
    MeasurableSet {p : CellMap d n × CellMap d n | ComparedForm κ s p.1 p.2} := by
  -- a countable dense set of pairs with a current of total zero
  let Z : Set ((Terminal d n → ℝ) × (Terminal d n → ℝ)) := {y | IsZeroTotal y.2}
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Z
  let F (A : CellMap d n) (y : Z) : ℝ := CubeQ1.priceForm A y.1 y.1
  have hFc : ∀ A, Continuous (F A) := fun A => by
    simp only [F, CubeQ1.priceForm_apply]
    unfold dotProduct mulVec dotProduct
    simp only [Pi.sub_apply]
    fun_prop
  have hFm : ∀ y : Z, Measurable fun A : CellMap d n => F A y := fun y =>
    CubeQ1.measurable_priceForm (Λ := fun A : CellMap d n => A) (y := fun _ => y.1)
      (y' := fun _ => y.1) (fun i j => (measurable_pi_apply j).comp (measurable_pi_apply i))
      (fun _ => measurable_const) (fun _ => measurable_const) (fun _ => measurable_const)
      (fun _ => measurable_const)
  have hprice : MeasurableSet {p : CellMap d n × CellMap d n |
      ∀ y : Z, F p.1 y ≤ κ * s * F p.2 y ∧ F p.2 y ≤ κ * s * F p.1 y} := by
    have : {p : CellMap d n × CellMap d n |
        ∀ y : Z, F p.1 y ≤ κ * s * F p.2 y ∧ F p.2 y ≤ κ * s * F p.1 y} =
        ⋂ y ∈ D, {p | F p.1 y ≤ κ * s * F p.2 y} ∩ {p | F p.2 y ≤ κ * s * F p.1 y} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      refine ⟨fun h y _ => h y, fun h y => ?_⟩
      have hcl : IsClosed {y : Z | F p.1 y ≤ κ * s * F p.2 y ∧ F p.2 y ≤ κ * s * F p.1 y} :=
        (isClosed_le (hFc p.1) ((hFc p.2).const_mul _)).inter
          (isClosed_le (hFc p.2) ((hFc p.1).const_mul _))
      exact hcl.closure_subset_iff.2 (fun y hy => h y hy) (hDd y)
    rw [this]
    refine MeasurableSet.biInter hDc fun y _ => MeasurableSet.inter ?_ ?_
    · exact measurableSet_le ((hFm y).comp measurable_fst)
        (((hFm y).comp measurable_snd).const_mul _)
    · exact measurableSet_le ((hFm y).comp measurable_snd)
        (((hFm y).comp measurable_fst).const_mul _)
  have : {p : CellMap d n × CellMap d n | ComparedForm κ s p.1 p.2} =
      {p | ∀ f : Terminal d n → ℝ,
        energy p.1 f ≤ κ * s * energy p.2 f ∧ energy p.2 f ≤ κ * s * energy p.1 f} ∩
      ({p | ∀ z f : Terminal d n → ℝ,
        |pairing p.1 z f + pairing p.2 f z| ≤ κ * √s * √(energy p.2 z * energy p.1 f)} ∩
      {p | ∀ y : Z, F p.1 y ≤ κ * s * F p.2 y ∧ F p.2 y ≤ κ * s * F p.1 y}) := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2.1, fun y => h.2.2 y.1.1 y.1.2 y.2⟩,
      fun h => ⟨h.1, h.2.1, fun f g hg => h.2.2 ⟨(f, g), hg⟩⟩⟩
  rw [this]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ hprice)
  · refine IsClosed.measurableSet ?_
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun f => IsClosed.inter (isClosed_le ?_ ?_) (isClosed_le ?_ ?_) <;>
      · unfold energy pairing
        fun_prop
  · refine IsClosed.measurableSet ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun f => isClosed_le ?_ ?_
    · unfold pairing
      fun_prop
    · unfold energy pairing
      fun_prop

/-- For irreducible networks the comparison of forms is the comparison (4.3). -/
theorem comparedForm_iff {d n : ℕ} {κ U W : ℝ} {A B : CellMap d n} (hA : IsNetwork A)
    (hAi : IsIrreducible A) (hB : IsNetwork B) (hBi : IsIrreducible B) :
    ComparedForm κ √(W / U) A B ↔ IsCompared κ U W A B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun f h hh => ?_⟩
    rw [CubeQ1.price_eq_priceForm hA hAi f hh, CubeQ1.price_eq_priceForm hB hBi f hh]
    exact h3 f h hh
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun f h hh => ?_⟩
    rw [← CubeQ1.price_eq_priceForm hA hAi f hh, ← CubeQ1.price_eq_priceForm hB hBi f hh]
    exact h3 f h hh

end HDHC.X10
