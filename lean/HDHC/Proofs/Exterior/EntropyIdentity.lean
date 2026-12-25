module

public import HDHC.Statements.Exterior.EntropyIdentity

/-!
# The entropy identity

Target `EntropyIdentity.Stmt`.
-/

public section

namespace HDHC.X10

section
variable {ι : Type*} [Fintype ι]

/-- `u log(u/v) ≥ (u - v) + (√u - √v)²`, the pointwise form of the Hellinger bound. -/
theorem mul_log_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : v = 0 → u = 0) :
    u - v + (√u - √v) ^ 2 ≤ u * Real.log (u / v) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [Real.sq_sqrt hv]
  have hv : 0 < v := hv.lt_of_ne fun e => hu.ne' (h e.symm)
  have hsu := Real.sqrt_pos.2 hu
  have hsv := Real.sqrt_pos.2 hv
  have hl := Real.log_le_sub_one_of_pos (div_pos hsv hsu)
  have e : Real.log (u / v) = -2 * Real.log (√v / √u) := by
    rw [Real.log_div hu.ne' hv.ne', Real.log_div hsv.ne' hsu.ne', Real.log_sqrt hv.le,
      Real.log_sqrt hu.le]; ring
  have h2 : u * (√v / √u) = √u * √v := by
    field_simp; rw [Real.sq_sqrt hu.le]
  have := mul_le_mul_of_nonneg_left hl hu.le
  rw [mul_sub, h2] at this
  rw [e]; nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]

theorem relEntropy_ge {a b : ι → ℝ} (ha : IsProbVector a) (hb : IsProbVector b)
    (h : ∀ i, b i = 0 → a i = 0) : ∑ i, (√(a i) - √(b i)) ^ 2 ≤ relEntropy a b := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_log_ge (ha.1 i) (hb.1 i) (h i)
  rwa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ha.2, hb.2, sub_self, zero_add] at this

/-- `¼ |⟨a - b, φ⟩|² ≤ D(a | b)` for `|φ| ≤ 1`. -/
theorem payoff_sq_le {a b φ : ι → ℝ} (ha : IsProbVector a) (hb : IsProbVector b)
    (h : ∀ i, b i = 0 → a i = 0) (hφ : ∀ i, |φ i| ≤ 1) :
    1 / 4 * (∑ i, a i * φ i - ∑ i, b i * φ i) ^ 2 ≤ relEntropy a b := by
  refine le_trans ?_ (relEntropy_ge ha hb h)
  have e : ∑ i, a i * φ i - ∑ i, b i * φ i =
      ∑ i, (√(a i) - √(b i)) * ((√(a i) + √(b i)) * φ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-φ i) * Real.sq_sqrt (ha.1 i) + φ i * Real.sq_sqrt (hb.1 i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(a i) - √(b i))
    fun i => (√(a i) + √(b i)) * φ i
  have h4 : ∑ i, ((√(a i) + √(b i)) * φ i) ^ 2 ≤ 4 := by
    calc _ ≤ ∑ i, 2 * (a i + b i) := Finset.sum_le_sum fun i _ => by
          have h1 : φ i ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hφ i, abs_nonneg (φ i)]
          have h2 : (√(a i) + √(b i)) ^ 2 ≤ 2 * (a i + b i) := by
            nlinarith [Real.sq_sqrt (ha.1 i), Real.sq_sqrt (hb.1 i), sq_nonneg (√(a i) - √(b i))]
          rw [mul_pow]; nlinarith [sq_nonneg (√(a i) + √(b i))]
      _ = 4 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, ha.2, hb.2]; norm_num
  rw [e]
  have h0 : 0 ≤ ∑ i, (√(a i) - √(b i)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

theorem relEntropy_change {a b q : ι → ℝ} (hq : ∀ i, 0 < q i) (h : ∀ i, b i = 0 → a i = 0) :
    relEntropy a b = relEntropy a q - ∑ i, a i * Real.log (b i / q i) := by
  rw [relEntropy, relEntropy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : a i = 0
  · simp [ha]
  have hb : b i ≠ 0 := fun e => ha (h i e)
  rw [Real.log_div ha hb, Real.log_div ha (hq i).ne', Real.log_div hb (hq i).ne']; ring
end

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `EntropyIdentity.Stmt`. -/
theorem EntropyIdentity.proof : EntropyIdentity.Stmt := by
  intro V ι _ _ j k p₀ b p hj hk hJ h0 hb hp heq I
  have hz : ∀ i, p₀ i = 0 → (∀ y, j y * p y i = 0) ∧ k * b i = 0 := by
    intro i hi
    have h := heq i
    rw [hi, mul_zero] at h
    have h1 : ∀ y ∈ Finset.univ, 0 ≤ j y * p y i := fun y _ => mul_nonneg (hj y) ((hp y).1 i)
    have h2 := Finset.sum_nonneg h1
    have h3 := mul_nonneg hk (hb.1 i)
    exact ⟨fun y => (Finset.sum_eq_zero_iff_of_nonneg h1).1 (by linarith) y (Finset.mem_univ y),
      by linarith⟩
  have hy : ∀ y, j y ≠ 0 → ∀ i, p₀ i = 0 → p y i = 0 := fun y h i hi =>
    (mul_eq_zero.1 ((hz i hi).1 y)).resolve_left h
  have hky : k ≠ 0 → ∀ i, p₀ i = 0 → b i = 0 := fun h i hi =>
    (mul_eq_zero.1 (hz i hi).2).resolve_left h
  have key : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → ∀ y,
      j y * (1 / 4 * (∑ i, p y i * a i - ∑ i, p₀ i * a i) ^ 2) ≤ j y * relEntropy (p y) p₀ := by
    intro a ha y
    by_cases h : j y = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (payoff_sq_le (hp y) h0 (hy y h) ha) (hj y)
  have hkn : 0 ≤ k * relEntropy b p₀ := by
    by_cases h : k = 0
    · simp [h]
    exact mul_nonneg hk ((Finset.sum_nonneg fun i _ => sq_nonneg _).trans
      (relEntropy_ge hb h0 (hky h)))
  refine ⟨fun y => by simpa using key 0 (by simp) y, hkn, ?_, ?_⟩
  · intro q _ hq
    have e1 : ∀ y, j y * relEntropy (p y) p₀ =
        j y * relEntropy (p y) q - ∑ i, j y * p y i * Real.log (p₀ i / q i) := by
      intro y
      by_cases h : j y = 0
      · simp [h]
      rw [relEntropy_change hq (hy y h), mul_sub, Finset.mul_sum]; simp only [mul_assoc]
    have e2 : k * relEntropy b p₀ =
        k * relEntropy b q - ∑ i, k * b i * Real.log (p₀ i / q i) := by
      by_cases h : k = 0
      · simp [h]
      rw [relEntropy_change hq (hky h), mul_sub, Finset.mul_sum]; simp only [mul_assoc]
    have e3 : ∑ y, ∑ i, j y * p y i * Real.log (p₀ i / q i) +
        ∑ i, k * b i * Real.log (p₀ i / q i) = (∑ y, j y + k) * relEntropy p₀ q := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, relEntropy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← add_mul, ← heq i, mul_assoc]
    simp only [I, e1, e2, Finset.sum_sub_distrib, mul_sub]
    rw [← Finset.sum_mul]; linarith
  · intro a ha
    have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key a ha y
    simp only [I]
    calc _ = ∑ y, j y * (1 / 4 * (∑ i, p y i * a i - ∑ i, p₀ i * a i) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := by linarith

end HDHC
