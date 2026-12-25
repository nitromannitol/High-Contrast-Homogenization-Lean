module

public import HDHC.Proofs.Exterior.LocalEnergyNodes.Sum
public import HDHC.Proofs.Compact.FieldIdentities.Potential

/-!
# The entropy densities of the stopped problem as functions of the networks

The densities of the two exit problems, summed over the terminals and nodes of a cell, depend only
on the networks of the box and the mass on its terminals, commute with the integer shifts, are
measurable and nonnegative. They contain no value of the solution.

`J_y` and its covariance.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination
open scoped Classical

variable {d n b N : ℕ} {B : Finset (Fin d → ℤ)} {L : (Fin d → ℤ) → RefinedMap d n b N}
  {m : Contact d n → ℝ} {μ : ℝ} {K : Finset (B × InnerNode d b N)}

/-! ## Locality -/

theorem problem_congr {L' : (Fin d → ℤ) → RefinedMap d n b N} {m' : Contact d n → ℝ}
    (hL : ∀ z ∈ B, L z = L' z) (hm : ∀ x ∈ boxContacts n B, m x = m' x)
    (k : State n b N B → Bool → ℝ) : problem B L m μ K k = problem B L' m' μ K k := by
  have hrate : rate B L = rate B L' := by
    funext p q
    unfold rate
    exact Finset.sum_congr rfl fun z _ => by rw [hL z.1 z.2]
  have hloose : Loose B L = Loose B L' := by
    funext p
    rcases p with x | ⟨z, i⟩
    · rfl
    · simp only [Loose, Sum.elim_inr, hL z.1 z.2]
  unfold problem
  rw [hrate, hloose]
  congr 1
  funext p
  rcases p with x | ⟨z, i⟩
  · simp only [Sum.elim_inl, hm x.1 x.2]
  · simp only [Sum.elim_inr, hL z.1 z.2]

/-! ## Shifts -/

variable (B) in
/-- The cells of the shifted box. -/
def cellShift (c : Fin d → ℤ) : B ≃ (B.map (addRightEmbedding c) : Finset (Fin d → ℤ)) :=
  Equiv.subtypeEquiv (Equiv.addRight c) fun z => by
    simp [Finset.mem_map, addRightEmbedding_apply]

variable (B) in
/-- The states of the shifted box. -/
noncomputable def stateShift (c : Fin d → ℤ) :
    State n b N B ≃ State n b N (B.map (addRightEmbedding c)) :=
  (boxShift n B c).sumCongr ((cellShift B c).prodCongr (Equiv.refl _))

theorem vtx_shift (c : Fin d → ℤ) (z : B) (a : RefinedVertex d n b N) :
    vtx (B.map (addRightEmbedding c)) (cellShift B c z) a = stateShift B c (vtx B z a) := by
  rcases a with a | i
  · exact congrArg Sum.inl (Subtype.ext (PairFields.glue_add z.1 c a))
  · rfl

theorem rate_shift (c : Fin d → ℤ) (p q : State n b N B) :
    rate (B.map (addRightEmbedding c)) L (stateShift B c p) (stateShift B c q) =
      rate B (fun z => L (z + c)) p q := by
  unfold rate
  rw [← Equiv.sum_comp (cellShift B c)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun a' _ => ?_
  refine if_congr ?_ rfl rfl
  rw [vtx_shift, vtx_shift, (stateShift B c).injective.eq_iff,
    (stateShift B c).injective.eq_iff]

theorem loose_shift (c : Fin d → ℤ) (p : State n b N B) :
    Loose (B.map (addRightEmbedding c)) L (stateShift B c p) ↔
      Loose B (fun z => L (z + c)) p := by
  rcases p with x | ⟨z, i⟩ <;> rfl

/-- The collar of the shifted box. -/
noncomputable def collarShift (c : Fin d → ℤ) (K : Finset (B × InnerNode d b N)) :
    Finset ((B.map (addRightEmbedding c) : Finset (Fin d → ℤ)) × InnerNode d b N) :=
  K.map ((cellShift B c).prodCongr (Equiv.refl _)).toEmbedding

theorem mem_collarShift (c : Fin d → ℤ) (s : B × InnerNode d b N) :
    ((cellShift B c).prodCongr (Equiv.refl _)) s ∈ collarShift c K ↔ s ∈ K := by
  rw [collarShift, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- The labels of the shifted box. -/
noncomputable def labelShift (c : Fin d → ℤ) (K : Finset (B × InnerNode d b N)) :
    Label B K ≃ Label (B.map (addRightEmbedding c)) (collarShift c K) :=
  ((((cellShift B c).prodCongr (Equiv.refl _)).subtypeEquiv
    fun s => (mem_collarShift c s).symm).sumCongr (Equiv.refl Unit)).sumCongr (Equiv.refl Bool)

/-- The problem of the shifted box, with the old names, is the problem of the shifted data. -/
theorem problem_shift (c : Fin d → ℤ) {k : State n b N B → Bool → ℝ}
    {k' : State n b N (B.map (addRightEmbedding c)) → Bool → ℝ}
    (hk : ∀ p, k' (stateShift B c p) = k p) :
    (problem (B.map (addRightEmbedding c)) L m μ (collarShift c K) k').relabel
        (stateShift B c) (labelShift c K) =
      problem B (fun z => L (z + c)) (fun x => m (shiftContact c x)) μ K k := by
  unfold ExitData.relabel problem
  rw [ExitData.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    rcases p with x | s
    · exact mem_innerContacts_shift c x.1
    · exact not_congr (mem_collarShift c s)
  · funext p q
    exact rate_shift c p q
  · funext p
    rcases p with x | ⟨z, i⟩ <;> rfl
  · funext p i
    refine ite_congr (propext (loose_shift c p)) (fun _ => ?_) fun _ => ?_
    · rcases i with i | j
      · rfl
      · exact congrFun (hk p) j
    · have h : (Sum.inl (Sum.elim (fun _ => .inr ())
            (fun s => if h : s ∈ collarShift c K then .inl ⟨s, h⟩ else .inr ())
            (stateShift B c p)) : Label (B.map (addRightEmbedding c)) (collarShift c K)) =
          labelShift c K (.inl (Sum.elim (fun _ => .inr ())
            (fun s => if h : s ∈ K then .inl ⟨s, h⟩ else .inr ()) p)) := by
        rcases p with x | s
        · rfl
        simp only [stateShift, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
        by_cases h : s ∈ K
        · rw [dite_eq_left h, dite_eq_left ((mem_collarShift c s).2 h)]
          rfl
        · rw [dite_eq_right h, dite_eq_right (mt (mem_collarShift c s).1 h)]
          rfl
      exact if_congr (by rw [h, (labelShift c K).injective.eq_iff]) rfl rfl
  · funext p i
    rcases i with i | j
    · rfl
    · exact congrFun (hk p) j
  · funext i
    refine if_congr ?_ rfl rfl
    rcases i with i | j
    · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
    · change (Sum.inr j : Label (B.map (addRightEmbedding c)) (collarShift c K)) = Sum.inr true ↔ _
      rw [Sum.inr.injEq, Sum.inr.injEq]

theorem entropy_shift (c : Fin d → ℤ) {k : State n b N B → Bool → ℝ}
    {k' : State n b N (B.map (addRightEmbedding c)) → Bool → ℝ}
    (hk : ∀ p, k' (stateShift B c p) = k p) (p : State n b N B) :
    (problem (B.map (addRightEmbedding c)) L m μ (collarShift c K) k').entropy
        (stateShift B c p) =
      (problem B (fun z => L (z + c)) (fun x => m (shiftContact c x)) μ K k).entropy p := by
  rw [← problem_shift c hk, ExitData.entropy_relabel]

/-! ## Measurability -/

theorem measurable_entropy_problem {Ω : Type*} [MeasurableSpace Ω]
    {Lω : Ω → (Fin d → ℤ) → RefinedMap d n b N} {mω : Ω → Contact d n → ℝ}
    (hL : ∀ z a a', Measurable fun ω => Lω ω z a a') (hm : ∀ x, Measurable fun ω => mω ω x)
    (k : State n b N B → Bool → ℝ) (p : State n b N B) :
    Measurable fun ω => (problem B (Lω ω) (mω ω) μ K k).entropy p := by
  have hmat : ∀ z, Measurable fun ω => Lω ω z := fun z =>
    Measurable.of_eval fun a => Measurable.of_eval fun a' => hL z a a'
  have hloose : ∀ q, MeasurableSet {ω | Loose B (Lω ω) q} := by
    rintro (x | ⟨z, i⟩)
    · exact MeasurableSet.const False
    have h : {ω | Loose B (Lω ω) (.inr (z, i))} = {ω | loose (Lω ω z.1) i = 1} := by
      ext ω
      change ¬Grounded (Lω ω z.1) (Sum.inr i) ↔ loose (Lω ω z.1) i = 1
      unfold loose
      split_ifs with h <;> simp [h]
    rw [h]
    exact (measurable_loose i).comp (hmat z.1) (measurableSet_singleton 1)
  refine ExitData.measurable_entropy (fun ω => problem B (Lω ω) (mω ω) μ K k)
    (C := {p | Sum.elim (fun x => x.1 ∈ innerContacts n (B : Set (Fin d → ℤ)))
      (fun s => s ∉ K) p}) (fun _ => rfl) (fun q r => ?_) (fun q => ?_) (fun q i => ?_)
    (fun q i => measurable_const) (fun i => measurable_const) p
  · refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun a' _ => ?_
    split_ifs
    · exact (hL _ _ _).neg.real_toNNReal
    · exact measurable_const
  · rcases q with x | ⟨z, i⟩
    · exact ((hm x.1).const_mul μ).real_toNNReal
    have h : (fun ω => (problem B (Lω ω) (mω ω) μ K k).kill (.inr (z, i))) =
        fun ω => (loose (Lω ω z.1) i).toNNReal := by
      funext ω
      change (if Grounded (Lω ω z.1) (Sum.inr i) then (0 : ℝ≥0) else 1) = _
      unfold loose
      split_ifs <;> simp
    rw [h]
    exact ((measurable_loose i).comp (hmat z.1)).real_toNNReal
  · exact Measurable.ite (hloose q) measurable_const measurable_const

/-! ## The density of a cell -/

variable (B L m μ K) in
/-- Eight times the sum of the entropy densities of the two exit problems at the terminals and nodes
of a cell. -/
noncomputable def cellDens (κ : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  8 * (cellSum (first B L m μ K).entropy z + cellSum (second B L m μ K κ).entropy z)

theorem cellDens_nonneg (hL : ∀ z, IsNetwork (L z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    {κ : Contact d n → ℝ} (hκ : ∀ x, |κ x| ≤ 1) (z : Fin d → ℤ) :
    0 ≤ cellDens B L m μ K κ z :=
  mul_nonneg (by norm_num) (add_nonneg
    (cellSum_nonneg (isRegular_first (K := K) hL hm hμ).entropy_nonneg z)
    (cellSum_nonneg (isRegular_second (K := K) hL hm hμ hκ).entropy_nonneg z))

theorem cellDens_congr {L' : (Fin d → ℤ) → RefinedMap d n b N} {m' κ κ' : Contact d n → ℝ}
    (hL : ∀ z ∈ B, L z = L' z) (hm : ∀ x ∈ boxContacts n B, m x = m' x)
    (hκ : ∀ x ∈ boxContacts n B, κ x = κ' x) (z : Fin d → ℤ) :
    cellDens B L m μ K κ z = cellDens B L' m' μ K κ' z := by
  have hk : killTwo (b := b) (N := N) B κ = killTwo B κ' := by
    funext p j
    have h : mean (b := b) (N := N) B κ p = mean B κ' p := by
      rcases p with x | s
      exacts [hκ x.1 x.2, rfl]
    simp only [killTwo, h]
  unfold cellDens first second
  rw [problem_congr hL hm, problem_congr hL hm, hk]

theorem cellDens_shift (c : Fin d → ℤ) (κ : Contact d n → ℝ) (z : Fin d → ℤ) :
    cellDens (B.map (addRightEmbedding c)) L m μ (collarShift c K) κ (z + c) =
      cellDens B (fun z => L (z + c)) (fun x => m (shiftContact c x)) μ K
        (fun x => κ (shiftContact c x)) z := by
  have hsum : ∀ (F : State n b N (B.map (addRightEmbedding c)) → ℝ) (G : State n b N B → ℝ),
      (∀ p, F (stateShift B c p) = G p) → cellSum F (z + c) = cellSum G z := by
    intro F G h
    have hz : z + c ∈ B.map (addRightEmbedding c) ↔ z ∈ B := by
      simp [Finset.mem_map, addRightEmbedding_apply]
    unfold cellSum
    by_cases hzB : z ∈ B
    · rw [dite_eq_left hzB, dite_eq_left (hz.2 hzB)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← h, ← vtx_shift]
      rfl
    · rw [dite_eq_right hzB, dite_eq_right (mt hz.1 hzB)]
  have h2 : ∀ p : State n b N B, killTwo (B.map (addRightEmbedding c)) κ (stateShift B c p) =
      killTwo B (fun x => κ (shiftContact c x)) p := fun p => by
    rcases p with x | s <;> rfl
  unfold cellDens first second
  rw [hsum _ _ (entropy_shift c (k := killOne B) (k' := killOne _) fun _ => rfl),
    hsum _ _ (entropy_shift c h2)]

theorem measurable_cellDens {Ω : Type*} [MeasurableSpace Ω]
    {Lω : Ω → (Fin d → ℤ) → RefinedMap d n b N} {mω : Ω → Contact d n → ℝ}
    (hL : ∀ z a a', Measurable fun ω => Lω ω z a a') (hm : ∀ x, Measurable fun ω => mω ω x)
    (κ : Contact d n → ℝ) (z : Fin d → ℤ) :
    Measurable fun ω => cellDens B (Lω ω) (mω ω) μ K κ z := by
  have h : ∀ k : State n b N B → Bool → ℝ,
      Measurable fun ω => cellSum (problem B (Lω ω) (mω ω) μ K k).entropy z := fun k => by
    unfold cellSum
    by_cases hz : z ∈ B
    · simp only [dite_eq_left hz]
      exact Finset.measurable_sum _ fun a _ => measurable_entropy_problem hL hm k _
    · simp only [dite_eq_right hz]
      exact measurable_const
  exact ((h _).add (h _)).const_mul 8

end HDHC.ExtF.LocalEnergyNodes
