module

public import HDHC.Proofs.Walk.FluxVariance.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Cauchy-Schwarz for the pairing with the mark

Helpers for node AC18d(2). The pairing `Σ_y ∫ m_y Z_y f_y C_y` is split so that the first factor is
the second moment of the mark and the second one contains the projections `C_y` only where the mark
is not zero. The last two lemmas bound integrals over unlikely events.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.H5

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy-Schwarz for a sum of integrals. -/
theorem sq_tsum_lintegral_le (u v : ι → Ω → ℝ≥0∞) (hu : ∀ y, AEMeasurable (u y) μ)
    (hv : ∀ y, AEMeasurable (v y) μ) :
    (∑' y, ∫⁻ q, u y q * v y q ∂μ) ^ 2 ≤
      (∑' y, ∫⁻ q, u y q ^ 2 ∂μ) * ∑' y, ∫⁻ q, v y q ^ 2 ∂μ := by
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set A : ι → ℝ≥0∞ := fun y => (∫⁻ q, u y q ^ 2 ∂μ) ^ (1 / 2 : ℝ) with hA
  set B : ι → ℝ≥0∞ := fun y => (∫⁻ q, v y q ^ 2 ∂μ) ^ (1 / 2 : ℝ) with hB
  have h1 : ∀ y, ∫⁻ q, u y q * v y q ∂μ ≤ A y * B y := fun y => by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, hA, hB]
    simp only [hsq]
    exact W8.lintegral_mul_sq_le (hu y) (hv y)
  refine (pow_le_pow_left₀ zero_le (ENNReal.tsum_le_tsum h1) 2).trans ?_
  refine (W8.tsum_mul_sq_le' A B).trans (le_of_eq ?_)
  simp only [hA, hB, hsq]

/-- The square of a pairing `t⁻¹ Σ_y ∫ m_y Z_y g_y` by the second moment of `Z` and the second
moment of `g` where `Z` is not zero. -/
theorem sq_enorm_pairing_le [Countable ι] (t V : ℝ) (ht : 0 ≤ t) (mz m Z g : ι → Ω → ℝ)
    (hm : ∀ y, AEMeasurable (m y) μ) (hZ : ∀ y, AEMeasurable (Z y) μ)
    (hg : ∀ y, AEMeasurable (g y) μ) (hm0 : ∀ y, ∀ᵐ q ∂μ, 0 ≤ m y q)
    (hmz : ∀ y, ∀ᵐ q ∂μ, mz y q = m y q * Z y q)
    (hV : V = t⁻¹ * ∑' y, ∫ q, mz y q * g y q ∂μ) :
    ‖V‖ₑ ^ 2 ≤ ENNReal.ofReal t⁻¹ ^ 2 *
      ((∑' y, ∫⁻ q, ENNReal.ofReal (m y q * Z y q ^ 2) ∂μ) *
        ∑' y, ∫⁻ q, (if Z y q = 0 then 0 else ENNReal.ofReal (m y q * g y q ^ 2)) ∂μ) := by
  set u : ι → Ω → ℝ≥0∞ := fun y q => ENNReal.ofReal (√(m y q) * |Z y q|) with hu
  set v : ι → Ω → ℝ≥0∞ := fun y q =>
    if Z y q = 0 then 0 else ENNReal.ofReal (√(m y q) * |g y q|) with hv
  have hum : ∀ y, AEMeasurable (u y) μ := fun y =>
    ((hm y).sqrt.mul ((hZ y).norm)).ennreal_ofReal
  have hvm : ∀ y, AEMeasurable (v y) μ := fun y => by
    refine AEMeasurable.congr (f := fun q => (({0}ᶜ : Set ℝ).indicator 1 ((hZ y).mk _ q) : ℝ≥0∞) *
      ENNReal.ofReal (√(m y q) * |g y q|)) ?_ ?_
    · exact ((measurable_const.indicator (measurableSet_singleton 0).compl).comp_aemeasurable
        (hZ y).measurable_mk.aemeasurable).mul ((hm y).sqrt.mul (hg y).norm).ennreal_ofReal
    · filter_upwards [(hZ y).ae_eq_mk] with q hq
      rw [hv]
      by_cases h : Z y q = 0
      · simp [← hq, h]
      · simp [← hq, h]
  have h1 : ‖V‖ₑ ≤ ENNReal.ofReal t⁻¹ * ∑' y, ∫⁻ q, u y q * v y q ∂μ := by
    rw [hV, enorm_mul, Real.enorm_of_nonneg (inv_nonneg.2 ht)]
    refine mul_le_mul_right (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun y => ?_)) _
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hm0 y, hmz y] with q h0 h
    rw [hu, hv]
    by_cases hz : Z y q = 0
    · simp [h, hz]
    · simp only [ite_eq_right hz]
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, h, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg h0]
      refine le_of_eq (congrArg _ ?_)
      conv_lhs => rw [← Real.mul_self_sqrt h0]
      ring
  refine (pow_le_pow_left₀ zero_le h1 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ((sq_tsum_lintegral_le u v hum hvm).trans (le_of_eq ?_)) _
  congr 1
  · refine tsum_congr fun y => lintegral_congr_ae ?_
    filter_upwards [hm0 y] with q h0
    rw [hu]
    simp only
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt h0, sq_abs]
  · refine tsum_congr fun y => lintegral_congr_ae ?_
    filter_upwards [hm0 y] with q h0
    rw [hv]
    by_cases hz : Z y q = 0
    · simp [hz]
    · simp only [ite_eq_right hz]
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt h0, sq_abs]

/-- The sum over finitely many places of `∫ m C²` over an event, by the mass of the events and the
fourth moments. -/
theorem sum_lintegral_event_le {α : Type*} (I : Finset α) (E : α → Set Ω)
    (hE : ∀ a, MeasurableSet (E a)) (m C : α → Ω → ℝ) (hm : ∀ a, AEMeasurable (m a) μ)
    (hC : ∀ a, AEMeasurable (C a) μ) (hm0 : ∀ a, ∀ᵐ q ∂μ, 0 ≤ m a q) :
    (∑ a ∈ I, ∫⁻ q, (E a).indicator (fun q => ENNReal.ofReal (m a q * C a q ^ 2)) q ∂μ) ^ 2 ≤
      (∑ a ∈ I, ∫⁻ q, (E a).indicator (fun q => ENNReal.ofReal (m a q)) q ∂μ) *
        ∑ a ∈ I, ∫⁻ q, ENNReal.ofReal (m a q) * ‖C a q‖ₑ ^ 4 ∂μ := by
  classical
  set u : α → Ω → ℝ≥0∞ := fun a q => ENNReal.ofReal √(m a q) with hu
  have hum : ∀ a, AEMeasurable (u a) μ := fun a => (hm a).sqrt.ennreal_ofReal
  have hsqu : ∀ a q, 0 ≤ m a q → u a q ^ 2 = ENNReal.ofReal (m a q) := fun a q h => by
    rw [hu]
    simp only
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h]
  set f : α → Ω → ℝ≥0∞ := fun a q => (E a).indicator (u a) q with hf
  set g : α → Ω → ℝ≥0∞ := fun a q => u a q * ‖C a q‖ₑ ^ 2 with hg
  have hfm : ∀ a, AEMeasurable (f a) μ := fun a => (hum a).indicator (hE a)
  have hgm : ∀ a, AEMeasurable (g a) μ := fun a => (hum a).mul ((hC a).enorm.pow_const _)
  have h1 : ∀ a, ∫⁻ q, (E a).indicator (fun q => ENNReal.ofReal (m a q * C a q ^ 2)) q ∂μ =
      ∫⁻ q, f a q * g a q ∂μ := fun a => by
    refine lintegral_congr_ae ?_
    filter_upwards [hm0 a] with q h
    rw [hf, hg]
    simp only
    by_cases hq : q ∈ E a
    swap
    · simp [hq]
    rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, ← mul_assoc, ← sq, hsqu a q h,
      ENNReal.ofReal_mul h, ← ofReal_norm, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h2 := sq_tsum_lintegral_le (μ := μ) (ι := I) (fun a => f a) (fun a => g a)
    (fun a => hfm a) fun a => hgm a
  rw [tsum_fintype, tsum_fintype, tsum_fintype, Finset.sum_coe_sort I
    (fun a => ∫⁻ q, f a q * g a q ∂μ), Finset.sum_coe_sort I (fun a => ∫⁻ q, f a q ^ 2 ∂μ),
    Finset.sum_coe_sort I (fun a => ∫⁻ q, g a q ^ 2 ∂μ)] at h2
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  refine h2.trans (le_of_eq ?_)
  congr 1
  · refine Finset.sum_congr rfl fun a _ => lintegral_congr_ae ?_
    filter_upwards [hm0 a] with q h
    rw [hf]
    simp only
    by_cases hq : q ∈ E a
    swap
    · simp [hq]
    rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hsqu a q h]
  · refine Finset.sum_congr rfl fun a _ => lintegral_congr_ae ?_
    filter_upwards [hm0 a] with q h
    rw [hg]
    simp only
    rw [mul_pow, hsqu a q h, ← pow_mul]

/-- A conditional expectation does not increase the fourth moment with a weight that is measurable
for the smaller σ-algebra. -/
theorem lintegral_weight_condExp_le {Ω : Type*} {M mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hM : M ≤ mΩ) (G w : Ω → ℝ) (hG1 : Integrable G μ)
    (hG4 : Integrable (fun q => G q ^ 4) μ) (hw : Measurable[M] w) :
    ∫⁻ q, ENNReal.ofReal (w q) * ‖(μ[G | M]) q‖ₑ ^ 4 ∂μ ≤
      ∫⁻ q, ENNReal.ofReal (w q) * ‖G q‖ₑ ^ 4 ∂μ := by
  have he : ∀ x : ℝ, ‖x‖ₑ ^ 4 = ENNReal.ofReal (x ^ 4) := fun x => by
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      Even.pow_abs ⟨2, rfl⟩]
  have hj : ∀ᵐ q ∂μ, (μ[G | M]) q ^ 4 ≤ (μ[fun q => G q ^ 4 | M]) q := by
    have hcv : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 4 := (by decide : Even 4).convexOn_pow
    exact hcv.map_condExp_le_univ hM (continuous_pow 4).lowerSemicontinuous hG1 hG4
  set v : ℕ → Ω → ℝ := fun N q => min (max (w q) 0) N with hv
  have hvM : ∀ N, Measurable[M] (v N) := fun N =>
    (hw.max measurable_const).min measurable_const
  have hv0 : ∀ N q, 0 ≤ v N q := fun N q => le_min (le_max_right _ _) (Nat.cast_nonneg N)
  have hsup : ∀ (q : Ω) (a : ℝ≥0∞), ENNReal.ofReal (w q) * a =
      ⨆ N : ℕ, ENNReal.ofReal (v N q) * a := fun q a => by
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun N => ?_)
    · refine le_iSup_of_le ⌈w q⌉₊ (ENNReal.ofReal_le_ofReal ?_)
      exact le_min (le_max_left _ _) (Nat.le_ceil _)
    · refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (le_of_eq ?_)
      rcases le_total (w q) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]
  have hN : ∀ N : ℕ, ∫⁻ q, ENNReal.ofReal (v N q) * ‖(μ[G | M]) q‖ₑ ^ 4 ∂μ ≤
      ∫⁻ q, ENNReal.ofReal (v N q) * ‖G q‖ₑ ^ 4 ∂μ := fun N => by
    have hvb : ∀ᵐ q ∂μ, ‖v N q‖ ≤ N := ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hv0 N q)]
      exact min_le_right _ _
    have hvs : AEStronglyMeasurable (v N) μ :=
      ((hvM N).mono hM le_rfl).aestronglyMeasurable
    have hi1 : Integrable (fun q => v N q * (μ[fun q => G q ^ 4 | M]) q) μ :=
      integrable_condExp.bdd_mul hvs hvb
    have hi2 : Integrable (fun q => v N q * G q ^ 4) μ := hG4.bdd_mul hvs hvb
    have heq : ∫ q, v N q * (μ[fun q => G q ^ 4 | M]) q ∂μ = ∫ q, v N q * G q ^ 4 ∂μ := by
      have h1 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := M)
        (f := v N) (g := fun q => G q ^ 4) (hvM N).stronglyMeasurable hi2 hG4
      rw [← integral_condExp hM (f := fun q => v N q * G q ^ 4)]
      exact integral_congr_ae h1.symm
    have h0 : ∀ᵐ q ∂μ, 0 ≤ v N q * (μ[fun q => G q ^ 4 | M]) q := by
      filter_upwards [hj] with q hq
      exact mul_nonneg (hv0 N q) (le_trans (Even.pow_nonneg ⟨2, rfl⟩ _) hq)
    have h0' : ∀ q, 0 ≤ v N q * G q ^ 4 := fun q =>
      mul_nonneg (hv0 N q) (Even.pow_nonneg ⟨2, rfl⟩ _)
    have h2 : ∫⁻ q, ENNReal.ofReal (v N q) * ‖G q‖ₑ ^ 4 ∂μ =
        ENNReal.ofReal (∫ q, v N q * G q ^ 4 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ h0')]
      exact lintegral_congr fun q => by rw [he, ← ENNReal.ofReal_mul (hv0 N q)]
    rw [h2, ← heq, ofReal_integral_eq_lintegral_ofReal hi1 h0]
    refine lintegral_mono_ae ?_
    filter_upwards [hj] with q hq
    rw [he, ← ENNReal.ofReal_mul (hv0 N q)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq (hv0 N q))
  have hmono : Monotone fun N q => ENNReal.ofReal (v N q) * ‖(μ[G | M]) q‖ₑ ^ 4 := by
    intro a b hab q
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact min_le_min le_rfl (Nat.cast_le.2 hab)
  have hmeas : ∀ N : ℕ, AEMeasurable
      (fun q => ENNReal.ofReal (v N q) * ‖(μ[G | M]) q‖ₑ ^ 4) μ := fun N =>
    ((hvM N).mono hM le_rfl).ennreal_ofReal.aemeasurable.mul
      ((stronglyMeasurable_condExp.mono hM).measurable.enorm.pow_const _).aemeasurable
  rw [lintegral_congr fun q => hsup q _, lintegral_iSup' hmeas
    (ae_of_all _ fun q a b hab => hmono hab q)]
  refine iSup_le fun N => (hN N).trans (lintegral_mono fun q => mul_le_mul_left ?_ _)
  refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
  rcases le_total (w q) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero]
    exact zero_le
  · rw [max_eq_left h]

end HDHC.H5
