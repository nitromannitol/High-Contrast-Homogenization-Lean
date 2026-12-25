module

public import HDHC.Proofs.CellFour.Elimination

/-!
# The extension of a voltage to the nodes of one network

The points that are not joined to a terminal carry no rates to the others, so the extension of a
voltage can be chosen to be zero there. It is bounded by the voltage, and from a point that is
joined to a terminal a path of positive rates leads to a terminal.
-/

@[expose] public section

open Matrix

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination

variable {X Y : Type*} [Fintype X] [Fintype Y] {T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}

open Classical in
/-- `f` on the grounded points and zero on the others. -/
noncomputable def restrict (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (f : X ⊕ Y → ℝ) (p : X ⊕ Y) : ℝ :=
  if Grounded T p then f p else 0

omit [Fintype X] [Fintype Y] in
theorem restrict_inl (f : X ⊕ Y → ℝ) (x : X) : restrict T f (Sum.inl x) = f (Sum.inl x) := by
  classical exact ite_eq_left (grounded_terminal x)

open Classical in
theorem mulVec_restrict (hT : IsNetwork T) (f : X ⊕ Y → ℝ) (p : X ⊕ Y) :
    (T *ᵥ restrict T f) p = if Grounded T p then (T *ᵥ f) p else 0 := by
  split
  next hp =>
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : Grounded T q
    · rw [restrict, ite_eq_left hq]
    · dsimp only
      rw [(eq_zero_of_grounded hT hq hp).2, zero_mul, zero_mul]
  next hp =>
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : Grounded T q
    · dsimp only
      rw [(eq_zero_of_grounded hT hp hq).1, zero_mul]
    · rw [restrict, ite_eq_right hq, mul_zero]

theorem energy_restrict_le (hT : IsNetwork T) (f : X ⊕ Y → ℝ) :
    energy T (restrict T f) ≤ energy T f := by
  rw [hT.energy_eq, hT.energy_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum fun q _ => ?_) (by norm_num)
  by_cases hpq : p = q
  · simp [hpq]
  have hT0 : 0 ≤ -T p q := neg_nonneg.2 (hT.offDiag_nonpos p q hpq)
  by_cases hp : Grounded T p <;> by_cases hq : Grounded T q
  · simp only [restrict, ite_eq_left hp, ite_eq_left hq, le_refl]
  · rw [(eq_zero_of_grounded hT hq hp).2, neg_zero, zero_mul, zero_mul]
  · rw [(eq_zero_of_grounded hT hp hq).1, neg_zero, zero_mul, zero_mul]
  · simp only [restrict, ite_eq_right hp, ite_eq_right hq, sub_self, norm_zero]
    rw [zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg hT0 (sq_nonneg _)

theorem energy_add_le (hT : IsNetwork T) (f g : X ⊕ Y → ℝ) :
    energy T (f + g) ≤ 2 * energy T f + 2 * energy T g := by
  rw [hT.energy_eq, hT.energy_eq, hT.energy_eq]
  have h : ∑ p, ∑ q, -T p q * ‖(f + g) p - (f + g) q‖ ^ 2 ≤
      2 * (∑ p, ∑ q, -T p q * ‖f p - f q‖ ^ 2) + 2 * ∑ p, ∑ q, -T p q * ‖g p - g q‖ ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    by_cases hpq : p = q
    · simp [hpq]
    have hT0 : 0 ≤ -T p q := neg_nonneg.2 (hT.offDiag_nonpos p q hpq)
    simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply]
    have h2 := mul_nonneg hT0 (sq_nonneg ((f p - f q) - (g p - g q)))
    linarith only [h2]
  linarith only [h]

/-- From a grounded point a path of positive rates leads to a terminal. -/
theorem exists_path (hT : IsNetwork T) {p : X ⊕ Y} (h : Grounded T p) :
    ∃ x, Relation.ReflTransGen (fun a b => T a b < 0) p (Sum.inl x) := by
  classical
  set S : Finset (X ⊕ Y) := Finset.univ.filter fun q =>
    Relation.ReflTransGen (fun a b => T a b < 0) p q with hS
  have hmem : ∀ q, q ∈ S ↔ Relation.ReflTransGen (fun a b => T a b < 0) p q := fun q => by
    simp [hS]
  have hout : ∀ a ∈ S, ∀ b ∈ Sᶜ, T a b = 0 := by
    intro a ha b hb
    have hab : a ≠ b := fun e => (Finset.mem_compl.1 hb) (e ▸ ha)
    exact le_antisymm (hT.offDiag_nonpos a b hab) (not_lt.1 fun h' =>
      (Finset.mem_compl.1 hb) ((hmem b).2 (((hmem a).1 ha).tail h')))
  have hin : ∀ b ∈ S, ∀ a ∈ Sᶜ, T a b = 0 := by
    have hnp : ∀ b ∈ S, ∀ a ∈ Sᶜ, T a b ≤ 0 := fun b hb a ha =>
      hT.offDiag_nonpos a b fun e => (Finset.mem_compl.1 ha) (e ▸ hb)
    have hbal : ∑ b ∈ S, ∑ a ∈ Sᶜ, T a b = 0 := by
      have h1 : ∑ a ∈ S, ∑ b ∈ S, T a b + ∑ a ∈ S, ∑ b ∈ Sᶜ, T a b = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun a _ => by rw [Finset.sum_add_sum_compl, hT.row_sum]
      have h2 : ∑ b ∈ S, ∑ a ∈ S, T a b + ∑ b ∈ S, ∑ a ∈ Sᶜ, T a b = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun b _ => by rw [Finset.sum_add_sum_compl, hT.col_sum]
      have h3 : ∑ a ∈ S, ∑ b ∈ Sᶜ, T a b = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero (hout a ha)
      have h4 : ∑ a ∈ S, ∑ b ∈ S, T a b = ∑ b ∈ S, ∑ a ∈ S, T a b := Finset.sum_comm
      linarith only [h1, h2, h3, h4]
    intro b hb a ha
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun b hb =>
      Finset.sum_nonpos (hnp b hb)).1 hbal b hb
    exact (Finset.sum_eq_zero_iff_of_nonpos (hnp b hb)).1 h1 a ha
  have hstep : ∀ a b, Relation.SymmGen (fun a b => T a b < 0) a b → a ∈ S → b ∈ S := by
    intro a b hab ha
    by_contra hb
    have hb' := Finset.mem_compl.2 hb
    rcases hab with h' | h'
    · rw [hout a ha b hb'] at h'
      exact lt_irrefl _ h'
    · rw [hin a ha b hb'] at h'
      exact lt_irrefl _ h'
  have hclosed : ∀ q, Joined T p q → q ∈ S := by
    intro q hq
    induction hq with
    | refl => exact (hmem _).2 .refl
    | tail _ hbc ih => exact hstep _ _ hbc ih
  obtain ⟨x, hx⟩ := h
  exact ⟨x, (hmem _).1 (hclosed _ hx)⟩

open Classical in
/-- The extension of `f` that is zero at the points without a terminal. -/
noncomputable def extend (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (f : X → ℝ) : X ⊕ Y → ℝ :=
  restrict T (ext T *ᵥ f)

theorem isNodeExtension_extend (hT : IsNetwork T) (f : X → ℝ) :
    IsNodeExtension T f (extend T f) := by
  classical
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [extend, restrict_inl, ext_mulVec_inl]
  · change (T *ᵥ extend T f) (Sum.inr y) = 0
    rw [extend, mulVec_restrict hT, mulVec_ext_inr hT, ite_self]

theorem abs_extend_le (hT : IsNetwork T) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) (p : X ⊕ Y) :
    |extend T f p| ≤ 1 := by
  classical
  by_cases hp : Grounded T p
  swap
  · rw [extend, restrict, ite_eq_right hp, abs_zero]
    exact zero_le_one
  have : Nonempty X := hp.nonempty
  have key : ∀ g : X → ℝ, (∀ x, g x ≤ 1) → extend T g p ≤ 1 := fun g hg =>
    le_of_extension hT (isNodeExtension_extend hT g) hg (fun q hq => by
      rw [extend, restrict, ite_eq_right hq]
      exact zero_le_one) p
  have h1 := key f fun x => (abs_le.1 (hf x)).2
  have h2 := key (-f) fun x => neg_le.1 (abs_le.1 (hf x)).1
  have h3 : extend T (-f) p = -extend T f p := by
    simp only [extend, restrict, ite_eq_left hp, mulVec_neg, Pi.neg_apply]
  rw [h3] at h2
  exact abs_le.2 ⟨neg_le.1 h2, h1⟩

theorem energy_extension (hT : IsNetwork T) {f : X → ℝ} {fh : X ⊕ Y → ℝ}
    (h : IsNodeExtension T f fh) : energy (elim T) f = energy T fh := by
  rw [energy, energy, pairing_eq_dotProduct, pairing_eq_dotProduct]
  simp only [dotProduct, Fintype.sum_sum_type]
  have h0 : ∀ y, (T *ᵥ fh) (Sum.inr y) = 0 := h.eq_zero
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun x _ => by
    rw [h.eq_terminal, mulVec_inl_of_extension hT h]

end HDHC.ExtF.LocalEnergyNodes
