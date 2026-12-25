module

public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Compact.LowerLevelLoads.Moments
import HDHC.Proofs.Compact.RandomIntegral
import HDHC.Proofs.Walk.WalkProjection.Loss
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Exterior.ThinProposition

/-!
# The logarithm of the exit norm costs a loss only

The exit norm is at most a power of `U h`, where `h` bounds the weights, so its logarithm is at most
`U^δ h` up to a constant. The product with the price of a plate is estimated with Hölder's
inequality and `LossMoments`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

/-- The logarithm of a power of `U h` is at most `U^δ h`, up to a constant. -/
theorem log_exitNorm_le {C δ U h N : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hU : 1 ≤ U)
    (hh : 1 ≤ h) (hN0 : 0 ≤ N) (hN : N ≤ C * (U * h) ^ C) :
    Real.log (8 + 4 * N ^ 2) ≤ (8 + 4 * C ^ 2 + 2 * C / δ) * (U ^ δ * h) := by
  have hU0 : 0 < U := one_pos.trans_le hU
  have hh0 : 0 < h := one_pos.trans_le hh
  set t := U * h with ht
  have ht1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le hU hh
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hp : 1 ≤ t ^ (2 * C) := Real.one_le_rpow ht1 (by positivity)
  have hsq : (t ^ C) ^ 2 = t ^ (2 * C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, mul_comm]
    norm_num
  have h1 : 8 + 4 * N ^ 2 ≤ (8 + 4 * C ^ 2) * t ^ (2 * C) := by
    have h2 : N ^ 2 ≤ (C * t ^ C) ^ 2 := pow_le_pow_left₀ hN0 hN 2
    rw [mul_pow, hsq] at h2
    linarith only [h2, hp]
  have h3 : Real.log t ≤ t ^ δ / δ := Real.log_le_rpow_div ht0.le hδ
  have h4 : 1 ≤ t ^ δ := Real.one_le_rpow ht1 hδ.le
  have h5 : t ^ δ ≤ U ^ δ * h := by
    rw [ht, Real.mul_rpow hU0.le hh0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hU0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le hh hδ1).trans_eq (Real.rpow_one h)
  have h6 : Real.log (8 + 4 * C ^ 2) ≤ 8 + 4 * C ^ 2 := by
    have := Real.log_le_sub_one_of_pos (x := 8 + 4 * C ^ 2) (by positivity)
    linarith only [this]
  calc Real.log (8 + 4 * N ^ 2)
      ≤ Real.log ((8 + 4 * C ^ 2) * t ^ (2 * C)) := Real.log_le_log (by positivity) h1
    _ = Real.log (8 + 4 * C ^ 2) + 2 * C * Real.log t := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow ht0]
    _ ≤ (8 + 4 * C ^ 2) * t ^ δ + 2 * C * (t ^ δ / δ) :=
        add_le_add (h6.trans (le_mul_of_one_le_right (by positivity) h4))
          (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = (8 + 4 * C ^ 2 + 2 * C / δ) * t ^ δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The maximum of the weights over a finite set of cells. -/
noncomputable def maxOver {S : Type} [MeasurableSpace S] {n : ℕ} (E : WalkEnv 4 n S)
    (A : Finset (Fin 4 → ℤ)) (x : Sample 4 S) : ℝ≥0∞ :=
  A.sup fun z => ENNReal.ofReal (E.weights x z) ^ (1 : ℝ)

/-- The maximum of the weights is finite and bounds each of them. -/
theorem maxOver_facts {S : Type} [MeasurableSpace S] {n : ℕ} (E : WalkEnv 4 n S)
    (A : Finset (Fin 4 → ℤ)) (x : Sample 4 S) :
    maxOver E A x + 1 ≠ ∞ ∧ 1 ≤ (maxOver E A x + 1).toReal ∧
      ∀ z ∈ A, E.weights x z ≤ (maxOver E A x + 1).toReal := by
  have h : maxOver E A x + 1 ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun z _ => ?_).ne,
      ENNReal.one_ne_top⟩
    rw [ENNReal.rpow_one]
    exact ENNReal.ofReal_lt_top
  refine ⟨h, ?_, fun z hz => ?_⟩
  · rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono h le_add_self
  · refine (ENNReal.ofReal_le_iff_le_toReal h).1 (le_trans ?_ le_self_add)
    have := Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ (1 : ℝ)) hz
    rwa [ENNReal.rpow_one] at this

/-- A number is at most `U^(9/20)` at a large level. -/
theorem le_rpow_of_large {R K U : ℝ} (hR : 0 ≤ R) (hK : 1 < K)
    (h : (2 * K) ^ (2 * R * (20 / 9)) ≤ U) : R ≤ U ^ (9 / 20 : ℝ) := by
  have h0 : 0 ≤ 2 * K := by linarith only [hK]
  refine (const_le_power hK hR).trans ?_
  have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h (show (0 : ℝ) ≤ 9 / 20 by norm_num)
  rwa [← Real.rpow_mul h0, mul_assoc, show (20 / 9 * (9 / 20) : ℝ) = 1 by norm_num,
    mul_one] at this

/-- A variable that is at most the product of tame variables, the maximum of the weights and
`U^δ`, for every small `δ`, is tame. -/
theorem exists_profile_of_product (s : WalkConst) (prof : ℝ → ℝ → ℝ) (c₀ : ℝ → ℝ)
    (hc₀ : ∀ δ, 0 < δ → 0 ≤ c₀ δ) {b e : ℝ} (hb : 1 ≤ b) (he : 0 ≤ e) :
    ∃ prof' : ℝ → ℝ → ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (E : WalkEnv 4 n S) (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ A : Finset (Fin 4 → ℤ), (A.card : ℝ) ≤ (2 * K * U) ^ b →
      ∀ X Y₁ Y₂ : Sample 4 S → ℝ≥0∞, Measurable Y₁ → Measurable Y₂ →
      HasLossProfile prof K U Y₁ (ENNReal.ofReal (U ^ e)) E.law →
      HasLossProfile prof K U Y₂ (ENNReal.ofReal (U ^ e)) E.law →
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ᵐ x ∂E.law, X x ≤ ENNReal.ofReal (c₀ δ * U ^ δ) *
        ((Y₁ x + Y₂ x + 1) * (maxOver E A x + ENNReal.ofReal 1))) →
      HasLossProfile prof' K U X (ENNReal.ofReal (U ^ e)) E.law := by
  have key : ∀ r δ : ℝ, 1 ≤ r → 0 < δ → ∃ c : ℝ,
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (E : WalkEnv 4 n S) (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ A : Finset (Fin 4 → ℤ), (A.card : ℝ) ≤ (2 * K * U) ^ b →
      ∀ X Y₁ Y₂ : Sample 4 S → ℝ≥0∞, Measurable Y₁ → Measurable Y₂ →
      HasLossProfile prof K U Y₁ (ENNReal.ofReal (U ^ e)) E.law →
      HasLossProfile prof K U Y₂ (ENNReal.ofReal (U ^ e)) E.law →
      (∀ δ, 0 < δ → δ ≤ 1 → ∀ᵐ x ∂E.law, X x ≤ ENNReal.ofReal (c₀ δ * U ^ δ) *
        ((Y₁ x + Y₂ x + 1) * (maxOver E A x + ENNReal.ofReal 1))) →
      lqNorm r X E.law ≤ lossFactor K U c δ * ENNReal.ofReal (U ^ e) := by
    intro r δ hr hδ
    set δ₁ := min (δ / 3) 1 with hδ₁
    have hδ₁0 : 0 < δ₁ := lt_min (by positivity) one_pos
    have h3δ : 3 * δ₁ ≤ δ := by linarith only [min_le_left (δ / 3) 1, hδ₁]
    have h2r : 1 ≤ 2 * r := by linarith only [hr]
    obtain ⟨c, q', h⟩ := LossMoments.proof 4 s 1 b 2 (2 * r) δ₁ (by norm_num) le_rfl hb
      (by norm_num) h2r hδ₁0
    set P := |prof (2 * r) δ₁| with hP
    set M : ℕ := ⌈6 * c₀ δ₁⌉₊ with hM
    refine ⟨M + P + |c|, ?_⟩
    intro n S _ _ E K U hK hU hE A hA X Y₁ Y₂ hm₁ hm₂ h₁ h₂ hX
    have hprob := hE.isProbabilityMeasure
    have hU0 : 0 < U := one_pos.trans_le hU
    have h2K : 1 ≤ 2 * K := by linarith only [hK]
    have h2K0 : 0 < 2 * K := one_pos.trans_le h2K
    have hY := (h n S E K U hK hU hE U A hU hA).1
    have hYm : Measurable (maxOver E A) := X10.measurable_sup_weight_rpow A hE.measurable_weight
    set a := (2 * K) ^ P * U ^ δ₁ * U ^ e with ha
    set g := (2 * K) ^ |c| * U ^ δ₁ with hg
    have hUδ : 1 ≤ U ^ δ₁ := Real.one_le_rpow hU hδ₁0.le
    have ha1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h2K (abs_nonneg _)) hUδ) (Real.one_le_rpow hU he)
    have hg1 : 1 ≤ g := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K (abs_nonneg _)) hUδ
    have ha0 : 0 ≤ a := zero_le_one.trans ha1
    have hprofile : ∀ Z : Sample 4 S → ℝ≥0∞,
        HasLossProfile prof K U Z (ENNReal.ofReal (U ^ e)) E.law →
        lqNorm (2 * r) Z E.law ≤ ENNReal.ofReal a := fun Z hZ => by
      refine (hZ (2 * r) δ₁ h2r hδ₁0).trans ?_
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self (prof (2 * r) δ₁))
      rw [ha, hP]
      gcongr
    have hsum : lqNorm (2 * r) (fun x => Y₁ x + Y₂ x + 1) E.law ≤ ENNReal.ofReal (3 * a) := by
      refine (lqNorm_add_le h2r (hm₁.add hm₂).aemeasurable aemeasurable_const).trans ?_
      rw [lqNorm_const (by linarith only [hr]), show 3 * a = a + a + a by ring,
        ENNReal.ofReal_add (add_nonneg ha0 ha0) ha0, ENNReal.ofReal_add ha0 ha0]
      refine add_le_add ((lqNorm_add_le h2r hm₁.aemeasurable hm₂.aemeasurable).trans
        (add_le_add (hprofile _ h₁) (hprofile _ h₂))) ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ha1
    have hmax : lqNorm (2 * r) (maxOver E A) E.law ≤ ENNReal.ofReal g := by
      refine hY.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self c))
        (Real.rpow_nonneg hU0.le _)
    have hc := hc₀ δ₁ hδ₁0
    refine (LoadK6.lqNorm_le_of_product hr ((hm₁.add hm₂).add_const 1) hYm (by positivity)
      (by positivity) (by positivity) zero_le_one (hX δ₁ hδ₁0 (min_le_right _ _)) hsum
      hmax).trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM1 : 6 * c₀ δ₁ ≤ (2 * K) ^ (M : ℝ) :=
      (Nat.le_ceil _).trans (W8.natCast_le_two_mul_pow hK M)
    have hU3 : U ^ δ₁ * U ^ δ₁ * U ^ δ₁ ≤ U ^ δ := by
      rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith only [h3δ])
    calc c₀ δ₁ * U ^ δ₁ * (3 * a) * (g + 1)
        ≤ c₀ δ₁ * U ^ δ₁ * (3 * a) * (2 * g) :=
          mul_le_mul_of_nonneg_left (by linarith only [hg1]) (by positivity)
      _ = 6 * c₀ δ₁ * ((2 * K) ^ P * (2 * K) ^ |c|) * (U ^ δ₁ * U ^ δ₁ * U ^ δ₁) * U ^ e := by
          rw [ha, hg]; ring
      _ ≤ (2 * K) ^ (M : ℝ) * ((2 * K) ^ P * (2 * K) ^ |c|) * U ^ δ * U ^ e := by gcongr
      _ = _ := by rw [Real.rpow_add h2K0, Real.rpow_add h2K0]; ring
  choose! prof' hprof' using key
  exact ⟨prof', fun n S _ _ E K U hK hU hE A hA X Y₁ Y₂ hm₁ hm₂ h₁ h₂ hX r δ hr hδ =>
    hprof' r δ hr hδ n S E K U hK hU hE A hA X Y₁ Y₂ hm₁ hm₂ h₁ h₂ hX⟩

end HDHC.ExtF
