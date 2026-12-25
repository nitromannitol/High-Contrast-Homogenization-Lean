module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds of the form `Λ^C t^a`

Helper of `LocalMeasurement.Stmt` (node C17a). The constants of the estimate for one sample are
functions of `Λ = 2 K` and of the time `t`. The number `C` has to be chosen before `K`; the class
below records the exponent of `t` and hides `C`.
-/

@[expose] public section

namespace HDHC.K11

/-- `0 ≤ f(Λ, t) ≤ Λ^C t^a` for all `Λ ≥ 2` and `t ≥ 1`, with one number `C ≥ 0`. -/
def IsPoly (a : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ t : ℝ, 2 ≤ Λ → 1 ≤ t → 0 ≤ f Λ t ∧ f Λ t ≤ Λ ^ C * t ^ a

namespace IsPoly

variable {a b : ℝ} {f g : ℝ → ℝ → ℝ}

theorem const {x : ℝ} (hx : 0 ≤ x) : IsPoly 0 fun _ _ => x := by
  refine ⟨⌈x⌉₊, Nat.cast_nonneg _, fun Λ t hΛ _ => ⟨hx, ?_⟩⟩
  rw [Real.rpow_zero, mul_one, Real.rpow_natCast]
  refine (Nat.le_ceil x).trans ?_
  have h1 : (⌈x⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈x⌉₊ := by
    exact_mod_cast Nat.lt_two_pow_self.le
  exact h1.trans (pow_le_pow_left₀ zero_le_two hΛ _)

theorem lam {p : ℝ} (hp : 0 ≤ p) : IsPoly 0 fun Λ _ => Λ ^ p := by
  refine ⟨p, hp, fun Λ t hΛ _ => ⟨Real.rpow_nonneg (by linarith only [hΛ]) _, ?_⟩⟩
  rw [Real.rpow_zero, mul_one]

theorem tpow (a : ℝ) : IsPoly a fun _ t => t ^ a := by
  refine ⟨0, le_rfl, fun Λ t _ ht => ⟨Real.rpow_nonneg (by linarith only [ht]) _, ?_⟩⟩
  rw [Real.rpow_zero, one_mul]

theorem mono (h : IsPoly a f) (hab : a ≤ b) : IsPoly b f := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun Λ t hΛ ht => ⟨(h Λ t hΛ ht).1, (h Λ t hΛ ht).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hab)
    (Real.rpow_nonneg (by linarith only [hΛ]) _)

theorem mul (h : IsPoly a f) (h' : IsPoly b g) : IsPoly (a + b) fun Λ t => f Λ t * g Λ t := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', add_nonneg hC hC', fun Λ t hΛ ht => ?_⟩
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have ht0 : 0 < t := by linarith only [ht]
  obtain ⟨h1, h2⟩ := h Λ t hΛ ht
  obtain ⟨h3, h4⟩ := h' Λ t hΛ ht
  refine ⟨mul_nonneg h1 h3, ?_⟩
  rw [Real.rpow_add hΛ0, Real.rpow_add ht0, mul_mul_mul_comm]
  exact mul_le_mul h2 h4 h3 (h1.trans h2)

theorem add (h : IsPoly a f) (h' : IsPoly a g) : IsPoly a fun Λ t => f Λ t + g Λ t := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C' + 1, by linarith only [hC, hC'], fun Λ t hΛ ht => ?_⟩
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ]
  obtain ⟨h1, h2⟩ := h Λ t hΛ ht
  obtain ⟨h3, h4⟩ := h' Λ t hΛ ht
  refine ⟨add_nonneg h1 h3, ?_⟩
  have hta : 0 ≤ t ^ a := Real.rpow_nonneg (by linarith only [ht]) _
  have e1 : Λ ^ C ≤ Λ ^ (C + C') :=
    Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith only [hC'])
  have e2 : Λ ^ C' ≤ Λ ^ (C + C') :=
    Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith only [hC])
  have e3 : 2 * Λ ^ (C + C') ≤ Λ ^ (C + C' + 1) := by
    rw [Real.rpow_add_one hΛ0.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left hΛ (Real.rpow_nonneg hΛ0.le _)
  have h5 := h2.trans (mul_le_mul_of_nonneg_right e1 hta)
  have h6 := h4.trans (mul_le_mul_of_nonneg_right e2 hta)
  refine (add_le_add h5 h6).trans ?_
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right e3 hta

/-- A product in which the second factor does not depend on `t`. -/
theorem mul0 (h : IsPoly a f) (h' : IsPoly 0 g) : IsPoly a fun Λ t => f Λ t * g Λ t := by
  simpa only [add_zero] using h.mul h'

theorem zmul (h : IsPoly 0 f) (h' : IsPoly a g) : IsPoly a fun Λ t => f Λ t * g Λ t := by
  simpa only [zero_add] using h.mul h'

theorem add0 (h : IsPoly 0 f) (h' : IsPoly a g) (ha : 0 ≤ a) :
    IsPoly a fun Λ t => f Λ t + g Λ t :=
  (h.mono ha).add h'

theorem pow (h : IsPoly a f) (k : ℕ) : IsPoly (k * a) fun Λ t => f Λ t ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact const zero_le_one
  | succ k ih =>
    have h1 := ih.mul h
    simp only [pow_succ]
    rwa [Nat.cast_add_one, add_one_mul]

theorem rpow (h : IsPoly a f) {p : ℝ} (hp : 0 ≤ p) : IsPoly (a * p) fun Λ t => f Λ t ^ p := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C * p, mul_nonneg hC hp, fun Λ t hΛ ht => ?_⟩
  have hΛ0 : 0 ≤ Λ := by linarith only [hΛ]
  have ht0 : 0 ≤ t := by linarith only [ht]
  obtain ⟨h1, h2⟩ := h Λ t hΛ ht
  refine ⟨Real.rpow_nonneg h1 _, ?_⟩
  rw [Real.rpow_mul hΛ0, Real.rpow_mul ht0, ← Real.mul_rpow (Real.rpow_nonneg hΛ0 _)
    (Real.rpow_nonneg ht0 _)]
  exact Real.rpow_le_rpow h1 h2 hp

theorem sqrt (h : IsPoly a f) : IsPoly (a * (1 / 2)) fun Λ t => √(f Λ t) := by
  have h1 := h.rpow (p := 1 / 2) (by norm_num)
  simpa only [Real.sqrt_eq_rpow] using h1

end IsPoly

end HDHC.K11
