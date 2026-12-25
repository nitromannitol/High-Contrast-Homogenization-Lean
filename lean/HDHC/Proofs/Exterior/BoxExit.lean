module

public import HDHC.Proofs.Exterior.ExitProblem
public import HDHC.Defs.Walk.Environment
public import HDHC.Defs.Exterior.ThinBox

/-!
# The exit problem of a box of cells

The two problems before Proposition E39.

The chain of the network with the killing rate `μ m`, stopped when it leaves the terminals that lie
in two cells of `B`. At an exit the final label is the exit, at a killing from `x` it is one of two
labels with the law `k x`. The exit probabilities solve `(𝖠 + μ m) p = 0` inside, depend only on the
cells of `B`, move with the box, and are measurable in the sample.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal

namespace HDHC.ExtF

variable {d n : ℕ}

/-- The terminals of the cells of `B`, as a finite set. -/
noncomputable def boxContacts (n : ℕ) (B : Finset (Fin d → ℤ)) : Finset (Contact d n) := by
  classical exact (B ×ˢ (Finset.univ : Finset (Terminal d n))).image fun p => glue p.1 p.2

theorem mem_boxContacts {B : Finset (Fin d → ℤ)} {x : Contact d n} :
    x ∈ boxContacts n B ↔ ∃ z ∈ B, ∃ a, glue z a = x := by
  classical
  simp [boxContacts]

theorem coe_boxContacts (B : Finset (Fin d → ℤ)) :
    (boxContacts n B : Set (Contact d n)) = contactsOf n (B : Set (Fin d → ℤ)) := by
  ext x
  simp [mem_boxContacts, contactsOf]

/-- A terminal that lies in two cells of `B` is a terminal of a cell of `B`. -/
theorem mem_boxContacts_of_inner {B : Finset (Fin d → ℤ)} {x : Contact d n}
    (hx : x ∈ innerContacts n (B : Set (Fin d → ℤ))) : x ∈ boxContacts n B := by
  have h : glue x.1 (⟨x.2.1, true, x.2.2⟩ : Terminal d n) = x := rfl
  exact mem_boxContacts.2 ⟨x.1, hx _ _ h, _, h⟩

open Classical in
/-- The exit problem of the box `B`. -/
noncomputable def boxData (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ)
    (B : Finset (Fin d → ℤ)) (k : Contact d n → Bool → ℝ) :
    ExitData (boxContacts n B) (boxContacts n B ⊕ Bool) where
  cont := {x | x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))}
  rate x y := ∑ z ∈ B, (globalNet A).rate z x.1 y.1
  kill x := (μ * m x.1).toNNReal
  stop x i := if i = .inl x then 1 else 0
  killLaw x i := Sum.elim (fun _ => 0) (k x.1) i
  dflt i := if i = .inr true then 1 else 0

variable {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ} {μ : ℝ}
  {B : Finset (Fin d → ℤ)}

/-- At a terminal inside the box the operator of the joined network only sees the box. -/
theorem op_globalNet_inner (v : Contact d n → ℝ) {x : Contact d n}
    (hx : x ∈ innerContacts n (B : Set (Fin d → ℤ))) :
    (globalNet A).op v x = ∑ y : boxContacts n B,
      ((∑ z ∈ B, (globalNet A).rate z x y.1 : ℝ≥0) : ℝ) * (v x - v y.1) := by
  classical
  rw [RateNetwork.op, tsum_eq_sum (s := B ×ˢ boxContacts n B)]
  · rw [Finset.sum_product, Finset.sum_comm,
      Finset.sum_coe_sort (boxContacts n B) fun y =>
        ((∑ z ∈ B, (globalNet A).rate z x y : ℝ≥0) : ℝ) * (v x - v y)]
    simp only [NNReal.coe_sum, Finset.sum_mul]
  · rintro ⟨z, y⟩ he
    refine mul_eq_zero_of_left (NNReal.coe_eq_zero.2 ?_) _
    by_contra h
    obtain ⟨a, b, hab⟩ : ∃ a b, glue z a = x ∧ glue z b = y := by
      by_contra hc
      exact h (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        ite_eq_right fun h' => hc ⟨a, b, h'.1, h'.2.1⟩)
    have hz : z ∈ B := hx z a hab.1
    exact he (Finset.mem_product.2 ⟨hz, mem_boxContacts.2 ⟨z, hz, b, hab.2⟩⟩)

/-- The equations of the exit problem, at every label, in the operator of the joined network. -/
theorem boxData_solves (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (k : Contact d n → Bool → ℝ)
    (i : boxContacts n B ⊕ Bool) (v : Contact d n → ℝ)
    (hv : ∀ y : boxContacts n B, v y.1 = (boxData A m μ B k).law y i) (x : boxContacts n B)
    (hx : x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))) :
    (globalNet A).op v x.1 + μ * m x.1 * (v x.1 - (boxData A m μ B k).killLaw x i) = 0 := by
  classical
  have hkill : ((boxData A m μ B k).kill x : ℝ) = μ * m x.1 :=
    Real.coe_toNNReal _ (mul_pos hμ (hm _)).le
  have hreach : (boxData A m μ B k).Reaches x :=
    ⟨x, .refl, .inr (Real.toNNReal_pos.2 (mul_pos hμ (hm _)))⟩
  have h := (boxData A m μ B k).isSolution_law.eqn x hx hreach i
  rw [ExitData.total, hkill, add_mul, Finset.sum_mul] at h
  rw [op_globalNet_inner v hx]
  simp only [mul_sub, Finset.sum_sub_distrib, hv]
  simp only [boxData] at h ⊢
  linear_combination h

/-- The probability that the chain started at `x` leaves the box at `i`. Outside the terminals of the
box it is one at `x = i` and zero else. -/
noncomputable def boxExit (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ)
    (B : Finset (Fin d → ℤ)) (x i : Contact d n) : ℝ := by
  classical exact
    if h : x ∈ boxContacts n B ∧ i ∈ boxContacts n B then
      (boxData A m μ B fun _ b => if b then 1 else 0).law ⟨x, h.1⟩ (.inl ⟨i, h.2⟩)
    else if x = i then 1 else 0

theorem isExitLaw_boxExit (hm : ∀ x, 0 < m x) (hμ : 0 < μ) :
    IsExitLaw A m μ (B : Set (Fin d → ℤ)) (boxExit A m μ B) := by
  classical
  intro i hi
  have hiB : i ∈ boxContacts n B := by
    have := hi.1
    rwa [← coe_boxContacts] at this
  set k : Contact d n → Bool → ℝ := fun _ b => if b then 1 else 0 with hk
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxB : x ∈ boxContacts n B
    · have h : (boxData A m μ B k).law ⟨x, hxB⟩ = (boxData A m μ B k).stop ⟨x, hxB⟩ :=
        (boxData A m μ B k).isSolution_law.stopped _ hx
      rw [boxExit, dite_eq_left ⟨hxB, hiB⟩, ← hk, h]
      simp [boxData, eq_comm]
    · rw [boxExit, dite_eq_right fun h => hxB h.1]
  · have hxB := mem_boxContacts_of_inner hx
    have h := boxData_solves (A := A) (B := B) hm hμ k (.inl ⟨i, hiB⟩)
      (fun y => boxExit A m μ B y i)
      (fun y => by rw [boxExit, dite_eq_left ⟨y.2, hiB⟩]) ⟨x, hxB⟩ hx
    have h0 : (boxData A m μ B k).killLaw ⟨x, hxB⟩ (.inl ⟨i, hiB⟩) = 0 := rfl
    rwa [h0, sub_zero] at h

/-! ## Locality -/

theorem boxData_congr {A' : (Fin d → ℤ) → CellMap d n} {m' : Contact d n → ℝ}
    {k k' : Contact d n → Bool → ℝ} (hA : ∀ z ∈ B, A z = A' z)
    (hm : ∀ x ∈ boxContacts n B, m x = m' x) (hk : ∀ x ∈ boxContacts n B, k x = k' x) :
    boxData A m μ B k = boxData A' m' μ B k' := by
  have h : ∀ x y : Contact d n, ∑ z ∈ B, (globalNet A).rate z x y =
      ∑ z ∈ B, (globalNet A').rate z x y := fun x y =>
    Finset.sum_congr rfl fun z hz => by simp only [globalNet, hA z hz]
  ext x y
  · rfl
  · simp only [boxData, h]
  · simp only [boxData, hm x.1 x.2]
  · rfl
  · cases y
    · rfl
    · exact congrArg (fun f : Bool → ℝ => f _) (hk x.1 x.2)
  · rfl

theorem boxExit_congr {A' : (Fin d → ℤ) → CellMap d n} {m' : Contact d n → ℝ}
    (hA : ∀ z ∈ B, A z = A' z) (hm : ∀ x ∈ boxContacts n B, m x = m' x) :
    boxExit A m μ B = boxExit A' m' μ B := by
  funext x i
  unfold boxExit
  rw [boxData_congr hA hm fun _ _ => rfl]

/-! ## Shifts -/

private theorem glue_add (z k : Fin d → ℤ) (a : Terminal d n) :
    glue (z + k) a = shiftContact k (glue z a) := by
  unfold glue shiftContact
  split_ifs
  · rfl
  · exact Prod.ext (add_sub_right_comm _ _ _) rfl

private theorem shiftContact_injective (k : Fin d → ℤ) :
    Function.Injective (shiftContact (n := n) k) := fun x y h => by
  simp only [shiftContact, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

theorem mem_boxContacts_shift (k : Fin d → ℤ) (x : Contact d n) :
    shiftContact k x ∈ boxContacts n (B.map (addRightEmbedding k)) ↔ x ∈ boxContacts n B := by
  simp only [mem_boxContacts, Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, a, h⟩
    rw [glue_add] at h
    exact ⟨z, hz, a, shiftContact_injective k h⟩
  · rintro ⟨z, hz, a, rfl⟩
    exact ⟨z + k, ⟨z, hz, rfl⟩, a, glue_add z k a⟩

theorem mem_innerContacts_shift (k : Fin d → ℤ) (x : Contact d n) :
    shiftContact k x ∈ innerContacts n (B.map (addRightEmbedding k) : Set (Fin d → ℤ)) ↔
      x ∈ innerContacts n (B : Set (Fin d → ℤ)) := by
  simp only [innerContacts, Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe,
    addRightEmbedding_apply]
  constructor
  · intro h z a ha
    obtain ⟨w, hw, hwz⟩ := h (z + k) a (by rw [glue_add, ha])
    rwa [← add_right_cancel hwz]
  · intro h z a ha
    refine ⟨z - k, h _ a (shiftContact_injective k ?_), sub_add_cancel z k⟩
    rw [← glue_add, sub_add_cancel, ha]

/-- The names of the terminals of the box after the shift. -/
noncomputable def boxShift (n : ℕ) (B : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    boxContacts n B ≃ boxContacts n (B.map (addRightEmbedding k)) :=
  Equiv.ofBijective (fun x => ⟨shiftContact k x.1, (mem_boxContacts_shift k x.1).2 x.2⟩) <| by
    refine ⟨fun x y h => Subtype.ext (shiftContact_injective k (congrArg Subtype.val h)),
      fun y => ?_⟩
    obtain ⟨z, hz, a, h⟩ := mem_boxContacts.1 y.2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
    refine ⟨⟨glue w a, mem_boxContacts.2 ⟨w, hw, a, rfl⟩⟩, Subtype.ext ?_⟩
    rw [← h]
    exact (glue_add w k a).symm

theorem coe_boxShift (k : Fin d → ℤ) (x : boxContacts n B) :
    (boxShift n B k x).1 = shiftContact k x.1 := rfl

/-- The problem of the shifted box, with the old names, is the problem of the shifted data. -/
theorem boxData_shift (k : Fin d → ℤ) (kl : Contact d n → Bool → ℝ) :
    (boxData A m μ (B.map (addRightEmbedding k)) kl).relabel (boxShift n B k)
        ((boxShift n B k).sumCongr (Equiv.refl Bool)) =
      boxData (fun z => A (z + k)) (fun x => m (shiftContact k x)) μ B
        (fun x => kl (shiftContact k x)) := by
  classical
  have hr : ∀ x y : Contact d n,
      ∑ z ∈ B.map (addRightEmbedding k), (globalNet A).rate z (shiftContact k x)
          (shiftContact k y) = ∑ z ∈ B, (globalNet fun z => A (z + k)).rate z x y := by
    intro x y
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [globalNet, addRightEmbedding_apply, glue_add,
      (shiftContact_injective (n := n) k).eq_iff]
  ext x y
  · exact mem_innerContacts_shift k x.1
  · exact congrArg NNReal.toReal (hr x.1 y.1)
  · rfl
  · rcases y with y | b
    · simp [ExitData.relabel, boxData, (boxShift n B k).injective.eq_iff]
    · simp [ExitData.relabel, boxData]
  · rcases y with y | b <;> rfl
  · rcases x with y | b <;> simp [ExitData.relabel, boxData]

theorem boxExit_shift (k : Fin d → ℤ) (x i : Contact d n) :
    boxExit A m μ (B.map (addRightEmbedding k)) (shiftContact k x) (shiftContact k i) =
      boxExit (fun z => A (z + k)) (fun x => m (shiftContact k x)) μ B x i := by
  classical
  unfold boxExit
  by_cases h : x ∈ boxContacts n B ∧ i ∈ boxContacts n B
  · rw [dite_eq_left h, dite_eq_left ⟨(mem_boxContacts_shift k x).2 h.1,
      (mem_boxContacts_shift k i).2 h.2⟩,
      ← boxData_shift (A := A) (m := m) (μ := μ) (B := B) k fun _ b => if b then 1 else 0,
      ExitData.law_relabel]
    rfl
  · rw [dite_eq_right h, dite_eq_right (by rwa [mem_boxContacts_shift, mem_boxContacts_shift])]
    exact if_congr (shiftContact_injective k).eq_iff rfl rfl

/-! ## Probability -/

theorem boxData_law_nonneg (k : Contact d n → Bool → ℝ) (hk : ∀ x b, 0 ≤ k x b)
    (x : boxContacts n B) (i : boxContacts n B ⊕ Bool) : 0 ≤ (boxData A m μ B k).law x i := by
  classical
  refine (boxData A m μ B k).law_nonneg (fun y j => ?_) (fun y j => ?_) (fun j => ?_) x i
  · simp only [boxData]
    split_ifs <;> norm_num
  · cases j
    · exact le_rfl
    · exact hk _ _
  · simp only [boxData]
    split_ifs <;> norm_num

theorem boxData_law_sum_one (k : Contact d n → Bool → ℝ) (hk : ∀ x, k x true + k x false = 1)
    (x : boxContacts n B) : ∑ i, (boxData A m μ B k).law x i = 1 := by
  classical
  refine (boxData A m μ B k).law_sum_one (fun y => ?_) (fun y => ?_) ?_ x
  · simp [boxData]
  · simp [boxData, hk]
  · simp [boxData]

/-! ## Measurability -/

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {Aω : Ω → (Fin d → ℤ) → CellMap d n}
  {mω : Ω → Contact d n → ℝ} {kω : Ω → Contact d n → Bool → ℝ}
  (hA : ∀ z a b, Measurable fun ω => Aω ω z a b) (hm : ∀ x, Measurable fun ω => mω ω x)

include hA hm

theorem measurable_boxData_law (hk : ∀ x b, Measurable fun ω => kω ω x b)
    (x : boxContacts n B) (i : boxContacts n B ⊕ Bool) :
    Measurable fun ω => (boxData (Aω ω) (mω ω) μ B (kω ω)).law x i := by
  classical
  refine ExitData.measurable_law (fun ω => boxData (Aω ω) (mω ω) μ B (kω ω))
    (C := {x | x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))}) (fun _ => rfl) (fun x y => ?_)
    (fun x => ?_) (fun x j => measurable_const) (fun x j => ?_) (fun j => measurable_const) x i
  · simp only [boxData, globalNet]
    refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun b _ => ?_
    split_ifs
    · exact (hA z a b).neg.real_toNNReal
    · exact measurable_const
  · exact ((hm x.1).const_mul μ).real_toNNReal
  · cases j
    · exact measurable_const
    · exact hk _ _

theorem measurable_boxExit (x i : Contact d n) :
    Measurable fun ω => boxExit (Aω ω) (mω ω) μ B x i := by
  classical
  unfold boxExit
  by_cases h : x ∈ boxContacts n B ∧ i ∈ boxContacts n B
  · simp only [dite_eq_left h]
    exact measurable_boxData_law (kω := fun _ _ b => if b then 1 else 0) hA hm
      (fun _ _ => measurable_const) _ _
  · simp only [dite_eq_right h]
    exact measurable_const

end Measurable

end HDHC.ExtF
