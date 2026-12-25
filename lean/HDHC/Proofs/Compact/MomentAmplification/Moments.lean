module

public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import Mathlib.Probability.Independence.Integration

/-!
# Moments of a sum of independent variables

Helper of `MomentAmplification.Stmt` (node C13a): if
the moments of independent nonnegative variables satisfy `E X^a ≤ p M^a`, the sum of `N` of them has
`k`-th norm at most `(k+1)(1 + N p) M`. Also the interpolation that gives such bounds, and the
monotonicity of the norms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.CompactK2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem pow_add_mul_pow_le (T y : ℝ≥0∞) (a : ℕ) :
    T ^ (a + 1) + y * T ^ a ≤ (T + y) ^ (a + 1) := by
  rw [pow_succ', pow_succ' (T + y), add_mul]
  exact add_le_add (mul_le_mul_right (pow_le_pow_left' le_self_add a) _)
    (mul_le_mul_right (pow_le_pow_left' le_self_add a) _)

/-- Moments of a sum of independent variables, by induction on the number of terms. -/
theorem lintegral_sum_pow_le [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {p M : ℝ≥0∞} {k : ℕ}
    (hmom : ∀ i, ∀ a : ℕ, 1 ≤ a → a ≤ k → ∫⁻ x, X i x ^ a ∂μ ≤ p * M ^ a)
    (J : Finset ι) : ∀ a ≤ k,
    ∫⁻ x, (∑ i ∈ J, X i x) ^ a ∂μ ≤ ((a + 1 : ℕ) * ((1 + J.card * p) * M)) ^ a := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro a _
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · simp [zero_pow ha.ne']
  | insert j J hj ih =>
    intro a hak
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    set Y : Ω → ℝ≥0∞ := fun x => ∑ i ∈ J, X i x with hY
    have hYm : Measurable Y := J.measurable_fun_sum fun i _ => hX i
    have hYX : IndepFun (X j) Y μ := by
      have h := (hind.indepFun_finsetSum_of_notMem hX hj).symm
      have h1 : ∑ i ∈ J, X i = Y := by
        funext x
        rw [Finset.sum_apply]
      rwa [h1] at h
    set T : ℝ≥0∞ := (1 + J.card * p) * M with hT
    have hnew : (1 + (insert j J).card * p) * M = T + p * M := by
      rw [hT, Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hMT : M ≤ T := le_mul_of_one_le_left zero_le le_self_add
    have hexp : ∫⁻ x, (∑ i ∈ insert j J, X i x) ^ a ∂μ =
        ∑ b ∈ Finset.range (a + 1),
          (∫⁻ x, X j x ^ b ∂μ) * (∫⁻ x, Y x ^ (a - b) ∂μ) * (a.choose b : ℝ≥0∞) := by
      have h1 : ∀ x, (∑ i ∈ insert j J, X i x) ^ a =
          ∑ b ∈ Finset.range (a + 1), X j x ^ b * Y x ^ (a - b) * (a.choose b : ℝ≥0∞) := by
        intro x
        rw [Finset.sum_insert hj, add_pow]
      simp only [h1]
      rw [lintegral_finsetSum _ fun b _ => (((hX j).pow_const b).fun_mul
        (hYm.pow_const (a - b))).mul_const _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [lintegral_mul_const _ (((hX j).pow_const b).fun_mul (hYm.pow_const (a - b)))]
      congr 1
      exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun ((hX j).pow_const b)
        (hYm.pow_const (a - b))
        (hYX.comp (measurable_id.pow_const b) (measurable_id.pow_const (a - b)))
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
    set c : ℝ≥0∞ := ((a' + 1 + 1 : ℕ) : ℝ≥0∞) with hc
    set e : ℝ≥0∞ := ((a' + 1 : ℕ) : ℝ≥0∞) with he
    have hzero : ∫⁻ x, Y x ^ (a' + 1) ∂μ ≤ c ^ (a' + 1) * T ^ (a' + 1) := by
      rw [← mul_pow]
      exact ih (a' + 1) hak
    have hterm : ∀ b ∈ Finset.range (a' + 1),
        (∫⁻ x, X j x ^ (b + 1) ∂μ) * (∫⁻ x, Y x ^ (a' + 1 - (b + 1)) ∂μ) *
          ((a' + 1).choose (b + 1) : ℝ≥0∞) ≤
        p * M * T ^ a' * (e ^ (a' - b) * ((a' + 1).choose (b + 1) : ℝ≥0∞)) := by
      intro b hb
      have hb' : b ≤ a' := by
        have := Finset.mem_range.1 hb
        omega
      have h1 : a' + 1 - (b + 1) = a' - b := by omega
      have h2 := hmom j (b + 1) (by omega) (by omega)
      have h3 : ∫⁻ x, Y x ^ (a' - b) ∂μ ≤ e ^ (a' - b) * T ^ (a' - b) := by
        refine (ih (a' - b) (by omega)).trans ?_
        rw [mul_pow]
        refine mul_le_mul_left (pow_le_pow_left' ?_ _) _
        rw [he]
        exact_mod_cast (by omega : a' - b + 1 ≤ a' + 1)
      have h4 : M ^ (b + 1) * T ^ (a' - b) ≤ M * T ^ a' := by
        rw [pow_succ', mul_assoc]
        refine mul_le_mul_right ?_ M
        refine (mul_le_mul_left (pow_le_pow_left' hMT b) _).trans (le_of_eq ?_)
        rw [← pow_add, Nat.add_sub_cancel' hb']
      rw [h1]
      refine (mul_le_mul_left (mul_le_mul' h2 h3) _).trans ?_
      have h5 : p * M ^ (b + 1) * (e ^ (a' - b) * T ^ (a' - b)) =
          p * (M ^ (b + 1) * T ^ (a' - b)) * e ^ (a' - b) := by ring
      have h6 : p * M * T ^ a' * (e ^ (a' - b) * ((a' + 1).choose (b + 1) : ℝ≥0∞)) =
          p * (M * T ^ a') * e ^ (a' - b) * ((a' + 1).choose (b + 1) : ℝ≥0∞) := by ring
      rw [h5, h6]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right h4 p) _) _
    have hbin : ∑ b ∈ Finset.range (a' + 1),
        e ^ (a' - b) * ((a' + 1).choose (b + 1) : ℝ≥0∞) ≤ c ^ (a' + 1) := by
      have h1 : c = 1 + e := by
        rw [hc, he]
        push_cast
        ring
      rw [h1, add_pow, Finset.sum_range_succ' _ (a' + 1)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) le_self_add
      rw [one_pow, one_mul, Nat.add_sub_add_right]
    rw [hnew, hexp, Finset.sum_range_succ', mul_pow]
    simp only [pow_zero, lintegral_const, measure_univ, mul_one, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one]
    refine (add_le_add (Finset.sum_le_sum hterm) hzero).trans ?_
    rw [← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_right hbin _) le_rfl).trans ?_
    have h1 : p * M * T ^ a' * c ^ (a' + 1) + c ^ (a' + 1) * T ^ (a' + 1) =
        c ^ (a' + 1) * (T ^ (a' + 1) + p * M * T ^ a') := by ring
    rw [h1]
    exact mul_le_mul_right (pow_add_mul_pow_le T (p * M) a') _

/-- The norm form of `lintegral_sum_pow_le`, for the sum of all variables. -/
theorem lqNorm_sum_indep_le [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ≥0∞} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {p M : ℝ≥0∞}
    {k : ℕ} (hk : 1 ≤ k)
    (hmom : ∀ i, ∀ a : ℕ, 1 ≤ a → a ≤ k → ∫⁻ x, X i x ^ a ∂μ ≤ p * M ^ a) :
    lqNorm k (fun x => ∑ i, X i x) μ ≤ (k + 1 : ℕ) * ((1 + Fintype.card ι * p) * M) := by
  have h := lintegral_sum_pow_le hX hind hmom Finset.univ k le_rfl
  have hk0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  unfold lqNorm
  simp only [ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hk0, ENNReal.rpow_one,
    Finset.card_univ]

/-- On a probability space the norms increase with the exponent. -/
theorem lqNorm_le_of_le [IsProbabilityMeasure μ] {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) : lqNorm q X μ ≤ lqNorm r X μ := by
  have hr : 0 < r := hq.trans_le hqr
  have h1 : q / r ≤ 1 := (div_le_one hr).2 hqr
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun x => X x ^ r)
    (g := fun _ => (1 : ℝ≥0∞)) (hX.pow_const r) aemeasurable_const (p := q / r) (q := 1 - q / r)
    (by positivity) (by linarith) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at h2
  have h3 : ∀ x, (X x ^ r) ^ (q / r) = X x ^ q := fun x => by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ q hr.ne']
  simp only [h3] at h2
  unfold lqNorm
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul]
  congr 1
  field_simp

/-- Interpolation between the first moment and a high norm. -/
theorem lintegral_rpow_le_interpolate {a q : ℝ} (ha : 1 ≤ a) (haq : a ≤ q) (hq : 1 < q)
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {A B : ℝ≥0∞} (h1 : ∫⁻ x, X x ∂μ ≤ A)
    (h2 : lqNorm q X μ ≤ B) :
    ∫⁻ x, X x ^ a ∂μ ≤ A ^ ((q - a) / (q - 1)) * B ^ (q * ((a - 1) / (q - 1))) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  set s : ℝ := (q - a) / (q - 1) with hs
  set t : ℝ := (a - 1) / (q - 1) with ht
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hq1.le
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hq1.le
  have hst : s + t = 1 := by
    rw [hs, ht, ← add_div, div_eq_one_iff_eq hq1.ne']
    ring
  have hsum : s + q * t = a := by
    rw [hs, ht]
    field_simp
    ring
  have h3 := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := X) (g := fun x => X x ^ q) hX
    (hX.pow_const q) hs0 ht0 hst
  have h4 : ∀ x, X x ^ s * (X x ^ q) ^ t = X x ^ a := fun x => by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hs0 (mul_nonneg hq0.le ht0), hsum]
  simp only [h4] at h3
  have h5 : ∫⁻ x, X x ^ q ∂μ ≤ B ^ q := by
    have h := ENNReal.rpow_le_rpow h2 hq0.le
    unfold lqNorm at h
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h
  refine h3.trans (mul_le_mul' (ENNReal.rpow_le_rpow h1 hs0) ?_)
  rw [ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow h5 ht0

end HDHC.CompactK2
