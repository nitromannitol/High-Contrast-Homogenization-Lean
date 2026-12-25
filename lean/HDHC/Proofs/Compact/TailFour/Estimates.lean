module

public import HDHC.Defs.Compact.Fields
public import HDHC.Proofs.Compact.TailFour.Fields
public import HDHC.Proofs.Compact.FirstAverages.Sum
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The numerical steps of the tail of kernel means

Used for `TailFour.Stmt`, node C8: the bounds of the sampling error and of the variances by `Π
l^(-7/4)`, and the insertion of the weight by Hölder's inequality.
-/

public section

open MeasureTheory Matrix
open scoped ContDiff ENNReal

namespace HDHC.K7

variable {d : ℕ}

theorem measurable_kernelMean_sample {S : Type*} [MeasurableSpace S] {χ : Vec d → ℝ}
    (hχ : Continuous χ) (L : Mat d) (x : Vec d) {g : S → Vec d → Vec d}
    (hg : Measurable fun q : S × Vec d => g q.1 q.2) :
    Measurable fun s => kernelMean χ L (g s) x := by
  have hkm : StronglyMeasurable fun y : Vec d => L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y)) := by
    refine Continuous.stronglyMeasurable (continuous_const.mul (hχ.comp ?_))
    exact Continuous.matrix_mulVec continuous_const (continuous_const.sub continuous_id)
  have h1 : StronglyMeasurable (Function.uncurry fun (s : S) (y : Vec d) =>
      (L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y))) • g s y) :=
    (hkm.comp_measurable measurable_snd).smul hg.stronglyMeasurable
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right (ν := volume) h1).measurable

/-- `∫ Y ≤ ‖Y‖_p` on a probability space. -/
theorem lintegral_le_lqNorm {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y Q) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, Y x ∂Q ≤ lqNorm p Y Q := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q (Real.HolderConjugate.conjExponent hp) hY
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa [lqNorm] using h

/-- `∫ H Y ≤ (∫ Y)^(6/7) (∫ H^7 Y)^(1/7)`. -/
theorem lintegral_mul_le_seventh {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {H Y : Ω → ℝ≥0∞} (hH : AEMeasurable H Q) (hY : AEMeasurable Y Q) :
    ∫⁻ x, H x * Y x ∂Q ≤
      (∫⁻ x, Y x ∂Q) ^ (6 / 7 : ℝ) * (∫⁻ x, H x ^ (7 : ℝ) * Y x ∂Q) ^ (1 / 7 : ℝ) := by
  have hc : Real.HolderConjugate (7 / 6 : ℝ) 7 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hc (f := fun x => Y x ^ (6 / 7 : ℝ))
    (g := fun x => H x * Y x ^ (1 / 7 : ℝ)) (hY.pow_const _) (hH.mul (hY.pow_const _))
  have h1 : ∀ x, ((fun x => Y x ^ (6 / 7 : ℝ)) * fun x => H x * Y x ^ (1 / 7 : ℝ)) x =
      H x * Y x := by
    intro x
    rw [Pi.mul_apply, mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show (6 / 7 : ℝ) + 1 / 7 = 1 by norm_num, ENNReal.rpow_one]
  have h2 : ∀ x, (Y x ^ (6 / 7 : ℝ)) ^ (7 / 6 : ℝ) = Y x := fun x => by
    rw [← ENNReal.rpow_mul, show (6 / 7 : ℝ) * (7 / 6) = 1 by norm_num, ENNReal.rpow_one]
  have h3 : ∀ x, (H x * Y x ^ (1 / 7 : ℝ)) ^ (7 : ℝ) = H x ^ (7 : ℝ) * Y x := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 7 : ℝ) * 7 = 1 by norm_num, ENNReal.rpow_one]
  simp only [h1, h2, h3] at h
  rwa [show (1 : ℝ) / (7 / 6) = 6 / 7 by norm_num] at h

/-- The error of the samples at the shortest radius `l / P`, with `P = D^M₁` and `D = 2 K U`. -/
theorem tail_error_le {K U l Cs M₁ D P : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hl : 1 ≤ l)
    (hCs : 0 ≤ Cs) (hD : D = 2 * K * U) (hP : P = D ^ M₁) :
    lossFactor K U Cs 1 * ENNReal.ofReal (U / (l / P) ^ 2) ≤
      ENNReal.ofReal (D ^ (Cs + 2 + 2 * M₁) * l ^ (-(7 / 4) : ℝ)) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hl0 : 0 < l := by linarith
  have h2KD : 2 * K ≤ D := hD ▸ le_mul_of_one_le_right h2K0.le hU
  have hD0 : 0 < D := lt_of_lt_of_le h2K0 h2KD
  have hUD : U ≤ D := hD ▸ le_mul_of_one_le_left hU0.le (by linarith)
  have hP0 : 0 < P := hP ▸ Real.rpow_pos_of_pos hD0 _
  have hDp : ∀ e : ℝ, 0 ≤ D ^ e := fun e => Real.rpow_nonneg hD0.le _
  rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg hU0.le _)), Real.rpow_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (l ^ 2)⁻¹ = l ^ (-2 : ℝ) := by rw [Real.rpow_neg hl0.le, Real.rpow_two]
  have h1 : U / (l / P) ^ 2 = U * P ^ 2 * l ^ (-2 : ℝ) := by
    rw [← hsq]; field_simp
  have h2 : P ^ 2 = D ^ (2 * M₁) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_comm]
    norm_num
  have h3 : (2 * K) ^ Cs * U * (U * P ^ 2) ≤ D ^ (Cs + 2 + 2 * M₁) := by
    have h4 : (2 * K) ^ Cs ≤ D ^ Cs := Real.rpow_le_rpow h2K0.le h2KD hCs
    have h5 : D ^ (Cs + 2 + 2 * M₁) = D ^ Cs * D * D * D ^ (2 * M₁) := by
      rw [Real.rpow_add hD0, Real.rpow_add hD0, Real.rpow_two]; ring
    rw [h5, h2, ← mul_assoc ((2 * K) ^ Cs * U)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h4 hUD hU0.le (hDp _)) hUD hU0.le
      (mul_nonneg (hDp _) hD0.le)) (hDp _)
  rw [h1, ← mul_assoc]
  exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    (Real.rpow_nonneg hl0.le _) (hDp _)

/-- The variance term of C7g with `q = P^d Θ / l^d`, `a = 15/16` and `t ≤ Tp l²`. -/
theorem tail_variance_le {K U l t T₀ Cv M₁ D P Tp eT Θ ψmax : ℝ} {d : ℕ} (hd : (4 : ℝ) ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hl : 1 ≤ l) (hCv : 0 ≤ Cv) (hM₁ : 0 ≤ M₁) (hD : D = 2 * K * U)
    (hP : P = D ^ M₁) (heT : 0 ≤ eT) (hT₀ : 0 ≤ T₀) (ht : 0 < t) (htTp : t ≤ Tp * l ^ 2)
    (hlt : l ^ 2 * T₀ ≤ t) (hTp1 : 1 ≤ Tp) (hTpD : Tp ≤ D ^ eT) (hΘ0 : 0 ≤ Θ)
    (hΘD : Θ ≤ D ^ Θ) (hψ : ψmax = P ^ d / l ^ d) :
    lossFactor K t Cv (1 / 32) * ENNReal.ofReal (U * (U * t * (ψmax * Θ) +
        Θ ^ 2 * (T₀ / t) ^ (15 / 16 : ℝ))) ≤
      ENNReal.ofReal (D ^ (Cv + 2 * eT + 3 + M₁ * d + 2 * Θ) * l ^ (-(7 / 4) : ℝ)) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hl0 : 0 < l := by linarith
  have h2KD : 2 * K ≤ D := hD ▸ le_mul_of_one_le_right h2K0.le hU
  have hD2 : 2 ≤ D := le_trans (by linarith) h2KD
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hUD : U ≤ D := hD ▸ le_mul_of_one_le_left hU0.le (by linarith)
  have hP0 : 0 < P := hP ▸ Real.rpow_pos_of_pos hD0 _
  have hDp : ∀ e : ℝ, 0 ≤ D ^ e := fun e => Real.rpow_nonneg hD0.le _
  have hDa : ∀ e e' : ℝ, D ^ e * D ^ e' = D ^ (e + e') := fun e e' =>
    (Real.rpow_add hD0 e e').symm
  have hDm : ∀ e e' : ℝ, e ≤ e' → D ^ e ≤ D ^ e' := fun e e' h =>
    Real.rpow_le_rpow_of_exponent_le hD1 h
  have hsq : (l ^ 2)⁻¹ = l ^ (-2 : ℝ) := by rw [Real.rpow_neg hl0.le, Real.rpow_two]
  have hψ0 : 0 ≤ ψmax := hψ ▸ div_nonneg (pow_nonneg hP0.le _) (pow_nonneg hl0.le _)
  have hM₁d : 0 ≤ M₁ * d := mul_nonneg hM₁ (Nat.cast_nonneg _)
  rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg ht.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  set l158 : ℝ := l ^ (-(15 / 8) : ℝ) with hl158
  have hl1580 : 0 ≤ l158 := Real.rpow_nonneg hl0.le _
  -- the loss
  have hloss : t ^ (1 / 32 : ℝ) ≤ D ^ eT * l ^ (1 / 16 : ℝ) := by
    refine (Real.rpow_le_rpow ht.le htTp (by norm_num)).trans ?_
    rw [Real.mul_rpow (by linarith) (sq_nonneg _), ← Real.rpow_natCast l 2,
      ← Real.rpow_mul hl0.le, show ((2 : ℕ) : ℝ) * (1 / 32) = 1 / 16 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl0.le _)
    have h1 := Real.rpow_le_rpow_of_exponent_le hTp1 (show (1 / 32 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    exact h1.trans hTpD
  set e2 : ℝ := eT + M₁ * d + Θ + Θ + 1 with he2
  have hDone : D ^ (1 : ℝ) = D := Real.rpow_one D
  -- the first term
  have hfirst : U * t * (ψmax * Θ) ≤ D ^ e2 * l158 := by
    have h1 : P ^ d = D ^ (M₁ * d) := by
      rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
    have h2 : l ^ 2 / l ^ d ≤ l158 := by
      rw [← Real.rpow_natCast l 2, ← Real.rpow_natCast l d, ← Real.rpow_sub hl0]
      refine Real.rpow_le_rpow_of_exponent_le hl ?_
      push_cast
      linarith
    have h3 : U * t * (ψmax * Θ) ≤ U * (Tp * l ^ 2) * (ψmax * Θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htTp hU0.le) (mul_nonneg hψ0 hΘ0)
    have h4 : U * (Tp * l ^ 2) * (ψmax * Θ) = U * Tp * P ^ d * Θ * (l ^ 2 / l ^ d) := by
      rw [hψ]; ring
    have h5 : U * Tp * P ^ d * Θ ≤ D ^ e2 := by
      have h6 : U * Tp * P ^ d * Θ ≤ D ^ (1 : ℝ) * D ^ eT * D ^ (M₁ * d) * D ^ Θ := by
        rw [h1, hDone]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hUD hTpD (by linarith) hD0.le)
          (hDp _)) hΘD hΘ0 (mul_nonneg (mul_nonneg hD0.le (hDp _)) (hDp _))
      refine h6.trans ?_
      rw [hDa, hDa, hDa]
      exact hDm _ _ (by rw [he2]; linarith)
    exact h3.trans (h4.le.trans
      (mul_le_mul h5 h2 (div_nonneg (sq_nonneg _) (pow_nonneg hl0.le _)) (hDp _)))
  -- the second term
  have hsecond : Θ ^ 2 * (T₀ / t) ^ (15 / 16 : ℝ) ≤ D ^ e2 * l158 := by
    have h1 : Θ ^ 2 ≤ D ^ e2 := by
      have h2 : Θ ^ 2 ≤ D ^ Θ * D ^ Θ := by
        rw [sq]; exact mul_le_mul hΘD hΘD hΘ0 (hDp _)
      refine h2.trans ?_
      rw [hDa]
      exact hDm _ _ (by rw [he2]; linarith)
    have h2 : T₀ / t ≤ l ^ (-2 : ℝ) := by
      rw [← hsq, div_le_iff₀ ht, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hl0 2), mul_comm]
      exact hlt
    have h3 := Real.rpow_le_rpow (div_nonneg hT₀ ht.le) h2 (by norm_num : (0 : ℝ) ≤ 15 / 16)
    rw [← Real.rpow_mul hl0.le, show (-2 : ℝ) * (15 / 16) = -(15 / 8) by norm_num] at h3
    exact mul_le_mul h1 h3 (Real.rpow_nonneg (div_nonneg hT₀ ht.le) _) (hDp _)
  have hb0 : 0 ≤ U * (U * t * (ψmax * Θ) + Θ ^ 2 * (T₀ / t) ^ (15 / 16 : ℝ)) :=
    mul_nonneg hU0.le (add_nonneg (mul_nonneg (mul_nonneg hU0.le ht.le) (mul_nonneg hψ0 hΘ0))
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg hT₀ ht.le) _)))
  have hbr : U * (U * t * (ψmax * Θ) + Θ ^ 2 * (T₀ / t) ^ (15 / 16 : ℝ)) ≤
      D ^ (e2 + 2) * l158 := by
    have h1 : U * (U * t * (ψmax * Θ) + Θ ^ 2 * (T₀ / t) ^ (15 / 16 : ℝ)) ≤
        D * (D * (D ^ e2 * l158)) := by
      refine mul_le_mul hUD ((add_le_add hfirst hsecond).trans ?_)
        (add_nonneg (mul_nonneg (mul_nonneg hU0.le ht.le) (mul_nonneg hψ0 hΘ0))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg hT₀ ht.le) _))) hD0.le
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hD2 (mul_nonneg (hDp _) hl1580)
    refine h1.trans_eq ?_
    rw [Real.rpow_add hD0 e2 2, Real.rpow_two]
    ring
  have h6 : (2 * K) ^ Cv * t ^ (1 / 32 : ℝ) ≤ D ^ Cv * D ^ eT * l ^ (1 / 16 : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow h2K0.le h2KD hCv) hloss (Real.rpow_nonneg ht.le _)
      (hDp _)
  refine (mul_le_mul h6 hbr hb0 (mul_nonneg (mul_nonneg (hDp _) (hDp _))
    (Real.rpow_nonneg hl0.le _))).trans ?_
  have h7 : l ^ (1 / 16 : ℝ) * l158 ≤ l ^ (-(7 / 4) : ℝ) := by
    rw [hl158, ← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h8 : D ^ Cv * D ^ eT * l ^ (1 / 16 : ℝ) * (D ^ (e2 + 2) * l158) =
      D ^ Cv * D ^ eT * D ^ (e2 + 2) * (l ^ (1 / 16 : ℝ) * l158) := by ring
  rw [h8]
  refine mul_le_mul ?_ h7 (mul_nonneg (Real.rpow_nonneg hl0.le _) hl1580) (hDp _)
  rw [hDa, hDa]
  exact hDm _ _ (by rw [he2]; linarith)

/-- The weight of any cell is inserted by Hölder's inequality. -/
theorem tail_weight_le {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {𝔟 : CompactBase}
    {K D a p q l e1 e2 : ℝ} (hV : IsCellEnv 𝔟 K V) (hK : 1 ≤ K) (hKD : 2 * K ≤ D)
    (hpq : p.HolderConjugate q) (z₀ : Fin d → ℤ) (PF PJ : Sample d S → Vec d)
    (hPF : Measurable PF) (hPJ : Measurable PJ) (hl : 0 < l)
    (h1st : ∫⁻ s, ENNReal.ofReal (vecNormSq (PF s)) + ENNReal.ofReal (vecNormSq (PJ s)) ∂V.law ≤
      ENNReal.ofReal (D ^ e1 * l ^ (-(7 / 4) : ℝ)))
    (hpth : lqNorm p (fun s => ENNReal.ofReal (vecNormSq (PF s)) +
      ENNReal.ofReal (vecNormSq (PJ s))) V.law ≤ ENNReal.ofReal (D ^ e2)) :
    ∫⁻ s, ENNReal.ofReal (V.weight (s z₀) ^ a * (vecNormSq (PF s) + vecNormSq (PJ s))) ∂V.law ≤
      ENNReal.ofReal (D ^ (6 / 7 * e1 + 1 / 7 * (max 0 (𝔟.moment (max 1 (7 * a * q))) + e2)) *
        l ^ (-1 - 1 / 2 : ℝ)) := by
  have := hV.isProbabilityMeasure
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le h2K0 hKD
  have hD1 : 1 ≤ D := le_trans h2K1 hKD
  have hDp : ∀ e : ℝ, 0 ≤ D ^ e := fun e => Real.rpow_nonneg hD0.le _
  set bm : ℝ := max 1 (7 * a * q) with hbm
  set mb : ℝ := max 0 (𝔟.moment bm) with hmb
  have hmb0 : 0 ≤ mb := le_max_left _ _
  set Y : Sample d S → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (vecNormSq (PF s)) + ENNReal.ofReal (vecNormSq (PJ s)) with hY
  have hYm : Measurable Y :=
    (continuous_vecNormSq.measurable.comp hPF).ennreal_ofReal.add
      (continuous_vecNormSq.measurable.comp hPJ).ennreal_ofReal
  set W : Sample d S → ℝ≥0∞ := fun s => ENNReal.ofReal (V.weight (s z₀)) ^ a with hW
  have hWm : Measurable W :=
    ((hV.measurable_weight.comp (measurable_pi_apply z₀)).ennreal_ofReal).pow_const _
  have hint : ∫⁻ s, ENNReal.ofReal (V.weight (s z₀) ^ a *
      (vecNormSq (PF s) + vecNormSq (PJ s))) ∂V.law = ∫⁻ s, W s * Y s ∂V.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [hV.one_le_weight] with s hs
    have h1 : 1 ≤ V.weight (s z₀) := hs z₀
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
      ← ENNReal.ofReal_rpow_of_pos (by linarith : 0 < V.weight (s z₀)),
      ENNReal.ofReal_add (vecNormSq_nonneg' _) (vecNormSq_nonneg' _)]
  rw [hint]
  have hmom : ∫⁻ s, (W s ^ (7 : ℝ)) ^ q ∂V.law ≤ ENNReal.ofReal (D ^ mb) := by
    have h1 : ∫⁻ s, (W s ^ (7 : ℝ)) ^ q ∂V.law ≤
        ∫⁻ s, ENNReal.ofReal (V.weight (s z₀)) ^ bm ∂V.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hV.one_le_weight] with s hs
      rw [hW]
      simp only
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 (hs z₀))
        (le_trans (le_of_eq (by ring)) (le_max_right _ _))
    have h2 : ∫⁻ s, ENNReal.ofReal (V.weight (s z₀)) ^ bm ∂V.law =
        ∫⁻ s, ENNReal.ofReal (V.weight (s 0)) ^ bm ∂V.law := by
      have h3 : Measurable fun s : Sample d S => ENNReal.ofReal (V.weight (s 0)) ^ bm :=
        ((hV.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal).pow_const _
      have h4 : Measurable (shiftSample (S := S) z₀) :=
        Measurable.of_eval fun z => measurable_pi_apply _
      conv_rhs => rw [← hV.stationary z₀]
      rw [lintegral_map h3 h4]
      simp [shiftSample]
    refine h1.trans (h2.le.trans ((hV.moment bm (le_max_left _ _)).trans
      (ENNReal.ofReal_le_ofReal ?_)))
    exact (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _)).trans
      (Real.rpow_le_rpow h2K0.le hKD hmb0)
  have hHY : ∫⁻ s, W s ^ (7 : ℝ) * Y s ∂V.law ≤ ENNReal.ofReal (D ^ (mb + e2)) := by
    have hq1 : 1 ≤ q := hpq.symm.lt.le
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq V.law hpq.symm
      (f := fun s => W s ^ (7 : ℝ)) (g := Y) (hWm.pow_const _).aemeasurable hYm.aemeasurable
    have h2 : (∫⁻ s, (W s ^ (7 : ℝ)) ^ q ∂V.law) ^ (1 / q) ≤ ENNReal.ofReal (D ^ mb) := by
      refine (ENNReal.rpow_le_rpow hmom (one_div_nonneg.2 (by linarith))).trans ?_
      have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (D ^ mb) :=
        ENNReal.one_le_ofReal.2 (Real.one_le_rpow hD1 hmb0)
      refine (ENNReal.rpow_le_rpow_of_exponent_le h3 ?_).trans_eq (ENNReal.rpow_one _)
      rw [div_le_one (by linarith)]; exact hq1
    refine h1.trans ((mul_le_mul' h2 hpth).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (hDp _), ← Real.rpow_add hD0]
  have hlpow : 0 ≤ l ^ (-(7 / 4) : ℝ) := Real.rpow_nonneg hl.le _
  refine (lintegral_mul_le_seventh hWm.aemeasurable hYm.aemeasurable).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h1st (by norm_num))
    (ENNReal.rpow_le_rpow hHY (by norm_num))).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hDp _) hlpow) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (hDp _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hDp _) hlpow) _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.mul_rpow (hDp _) hlpow, ← Real.rpow_mul hD0.le, ← Real.rpow_mul hD0.le,
    ← Real.rpow_mul hl.le, show (-(7 / 4) : ℝ) * (6 / 7) = -1 - 1 / 2 by norm_num,
    mul_right_comm, ← Real.rpow_add hD0]
  congr 2; ring

end HDHC.K7
