module

public import HDHC.Statements.Compact.FlatFour
public import HDHC.Statements.Compact.LevelDecay
public import HDHC.Statements.Compact.KernelDerivative
public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Proofs.Compact.FirstAverages

/-!
# FLAT(13/8) for `d ≥ 4`

`FlatFour.Stmt`, node C7 (ii). `FirstAverages` at `l = U^(13/8)`, `a = 9/10`, `T₀ = (2K)^k U^3` from
`LevelDecay`, and `t` the first `2^j T₀ ≥ T₀ U^(5/4)`. The powers of `U` are at most `-1/4`, `-1/8`
and `-9/4`.

Inputs: `FluxVariance.Stmt`, `CellSamples.Stmt`, `LevelDecay.Stmt`, `KernelDerivative.Stmt` and
`FieldRegularity.Stmt` (only for the local integrability of the two fields).
-/

public section

open MeasureTheory Matrix
open scoped ContDiff ENNReal

namespace HDHC.K7

variable {d : ℕ}

theorem hasCompactSupport_of_tsupport_ellipsoid {χ : Vec d → ℝ}
    (hχ : tsupport χ ⊆ ellipsoid 0 1) : HasCompactSupport χ := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
    ((Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun x hx => ?_)
  obtain ⟨w, hw, rfl⟩ := hχ hx
  rw [zero_add, one_mulVec, mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h1 := Finset.single_le_sum (f := fun k => w k * w k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  have h2 : w i * w i < 1 := h1.trans_lt hw
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (w i), abs_nonneg (w i)]

theorem kernelMean_const_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d → ℝ) (c : ℝ) (L : Mat d) (g : Vec d → V) (x : Vec d) :
    kernelMean (fun y => c * χ y) L g x = c • kernelMean χ L g x := by
  unfold kernelMean
  rw [← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun y => by
    change (L.det⁻¹ * (c * χ (L⁻¹ *ᵥ (x - y)))) • g y =
      c • (L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y))) • g y
    rw [smul_smul]
    congr 1; ring)

theorem meanNormSq_const_smul {S : Type*} [MeasurableSpace S] (V : CellEnv d S) (c : ℝ)
    (X : Sample d S → Vec d) :
    meanNormSq V (fun s => c • X s) = ENNReal.ofReal (c ^ 2) * meanNormSq V X := by
  unfold meanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun s => by rw [vecNormSq_smul', ENNReal.ofReal_mul (sq_nonneg _)]

/-- The three terms of `FirstAverages` at `l = U^(13/8)` and `a = 9/10`. -/
theorem flat_powers {U T₀ t B : ℝ} {d : ℕ} (hd : 4 ≤ d) (hU : 1 ≤ U) (hB : 1 ≤ B)
    (hT₀ : T₀ = B * U ^ (3 : ℝ)) (ht1 : T₀ * U ^ (5 / 4 : ℝ) ≤ t)
    (ht2 : t ≤ 2 * (T₀ * U ^ (5 / 4 : ℝ))) :
    U * (U * t * (U ^ (13 / 8 : ℝ)) ^ (-(d : ℝ)) + (T₀ / t) ^ (9 / 10 : ℝ) +
      ((U ^ (13 / 8 : ℝ)) ^ 2)⁻¹) ≤ 4 * B := by
  have hU0 : 0 < U := by linarith
  have hpow : ∀ a b : ℝ, U ^ a * U ^ b = U ^ (a + b) := fun a b => (Real.rpow_add hU0 a b).symm
  have hone : ∀ a : ℝ, a ≤ 0 → U ^ a ≤ 1 := fun a ha =>
    Real.rpow_le_one_of_one_le_of_nonpos hU ha
  have hT0 : 0 < T₀ := by
    rw [hT₀]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hU0 _)
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hT0 (Real.rpow_pos_of_pos hU0 _)) ht1
  -- the first term
  have h1 : U * (U * t * (U ^ (13 / 8 : ℝ)) ^ (-(d : ℝ))) ≤ 2 * B := by
    have h2 : (U ^ (13 / 8 : ℝ)) ^ (-(d : ℝ)) ≤ U ^ (-(13 / 2) : ℝ) := by
      rw [← Real.rpow_mul hU0.le]
      refine Real.rpow_le_rpow_of_exponent_le hU ?_
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h3 : U * (U * t * (U ^ (13 / 8 : ℝ)) ^ (-(d : ℝ))) ≤
        U * (U * (2 * (T₀ * U ^ (5 / 4 : ℝ))) * U ^ (-(13 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left ht2 hU0.le) h2
        (Real.rpow_nonneg (Real.rpow_nonneg hU0.le _) _)
        (mul_nonneg hU0.le (mul_nonneg zero_le_two
          (mul_nonneg hT0.le (Real.rpow_nonneg hU0.le _))))) hU0.le
    have h4 : U * (U * (2 * (T₀ * U ^ (5 / 4 : ℝ))) * U ^ (-(13 / 2) : ℝ)) =
        2 * B * U ^ (-(1 / 4) : ℝ) := by
      have h5 : U ^ (1 : ℝ) * (U ^ (1 : ℝ) * (U ^ (3 : ℝ) * U ^ (5 / 4 : ℝ)) *
          U ^ (-(13 / 2) : ℝ)) = U ^ (-(1 / 4) : ℝ) := by
        rw [hpow, hpow, hpow, hpow]
        norm_num
      rw [Real.rpow_one] at h5
      rw [hT₀, ← h5]
      ring
    refine h3.trans (h4.le.trans ?_)
    exact mul_le_of_le_one_right (by linarith) (hone _ (by norm_num))
  -- the second term
  have h6 : U * (T₀ / t) ^ (9 / 10 : ℝ) ≤ 1 := by
    have h7 : T₀ / t ≤ U ^ (-(5 / 4) : ℝ) := by
      rw [Real.rpow_neg hU0.le, div_le_iff₀ ht0, ← div_eq_inv_mul,
        le_div_iff₀ (Real.rpow_pos_of_pos hU0 _)]
      exact ht1
    have h8 := Real.rpow_le_rpow (div_nonneg hT0.le ht0.le) h7 (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [← Real.rpow_mul hU0.le] at h8
    refine (mul_le_mul_of_nonneg_left h8 hU0.le).trans ?_
    have h9 : U ^ (1 : ℝ) * U ^ (-(5 / 4) * (9 / 10) : ℝ) ≤ 1 := by
      rw [hpow]; exact hone _ (by norm_num)
    rwa [Real.rpow_one] at h9
  -- the third term
  have h10 : U * ((U ^ (13 / 8 : ℝ)) ^ 2)⁻¹ ≤ 1 := by
    rw [← Real.rpow_natCast (U ^ (13 / 8 : ℝ)) 2, ← Real.rpow_mul hU0.le,
      ← Real.rpow_neg hU0.le]
    have h11 : U ^ (1 : ℝ) * U ^ (-(13 / 8 * ((2 : ℕ) : ℝ))) ≤ 1 := by
      rw [hpow]; exact hone _ (by norm_num)
    rwa [Real.rpow_one] at h11
  rw [mul_add, mul_add]
  linarith

end HDHC.K7

namespace HDHC

open K7

/-- C7 (ii), from (6.6), (7.7), N4 with N8, D9 and the regularity of the fields. -/
theorem FlatFour.proof_of (hFlux : FluxVariance.Stmt) (hSam : CellSamples.Stmt)
    (hLD : LevelDecay.Stmt) (hKD : KernelDerivative.Stmt) (hReg : FieldRegularity.Stmt) :
    FlatFour.Stmt := by
  intro d 𝔟 c hd hc χ₀ ρ hχ₀ hρ δ hδ
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, hlevel⟩ :=
    hLD d 𝔟 c (9 / 10) 3 hd3 hc (by norm_num)
      (lt_min (by norm_num) (by linarith))
      (by
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < d - 2)]
        linarith)
  set δ' : ℝ := δ / 5 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set M : ℝ := max k 3 with hM
  obtain ⟨CF, hCF, hFA⟩ := FirstAverages.proof_of hFlux hSam d 𝔟 s c (9 / 10) C₀ δ₁ M cw hd3 hc
    (by norm_num) hδ₁ ρ hρ δ' hδ'0
  obtain ⟨hcom, hker⟩ := hKD d χ₀ hd1 hχ₀.contDiff
    (hasCompactSupport_of_tsupport_ellipsoid hχ₀.support) hχ₀.support
  obtain ⟨Λ, hΛ, hΛker⟩ := hker (d + 2) 2
  have hΛ0 : 0 < Λ := by linarith
  set E : ℝ := CF + (1 + k) * δ' + k + 4 + Λ ^ 2 with hE
  refine ⟨E, by
    have : 0 ≤ (1 + k) * δ' := mul_nonneg (by linarith) hδ'0.le
    have := sq_nonneg Λ
    linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hform hmin m' hm' j x L
  have := hV.isProbabilityMeasure
  obtain ⟨m, κ₀, hML, hdec⟩ := hlevel n S V K hn hK hV F hF
  have hK1 : 1 ≤ K := hK.le
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have : IsProbabilityMeasure (F.walkEnv V m κ₀).law := hML.environment.isProbabilityMeasure
  have hU : 1 ≤ F.U := by
    obtain ⟨y, hy⟩ := hML.environment.isNetworkField.exists
    exact hy.one_le_U
  have hU0 : 0 < F.U := by linarith
  -- the parameters
  set B : ℝ := (2 * K) ^ k with hB
  have hB1 : 1 ≤ B := Real.one_le_rpow h2K1 hk
  have hrpow3 : F.U ^ (3 : ℝ) = F.U ^ (3 : ℕ) := Real.rpow_natCast F.U 3
  set T₀ : ℝ := (2 * K) ^ k * F.U ^ (3 : ℝ) with hT₀
  have hU3 : F.U ≤ F.U ^ (3 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hU (show (1 : ℝ) ≤ 3 by norm_num)
    rwa [Real.rpow_one] at h
  have hUT : F.U ≤ T₀ := hU3.trans (le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _) hB1)
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have hTM : T₀ ≤ (2 * K * F.U) ^ M := by
    rw [Real.mul_rpow h2K0.le hU0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hU (le_max_right _ _)) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg h2K0.le _)
  set l : ℝ := F.U ^ (13 / 8 : ℝ) with hl
  have hl1 : 1 ≤ l := Real.one_le_rpow hU (by norm_num)
  have hl0 : 0 < l := by linarith
  have hU54 : (1 : ℝ) ≤ F.U ^ (5 / 4 : ℝ) := Real.one_le_rpow hU (by norm_num)
  obtain ⟨i, hi1, hi2⟩ := exists_two_pow_between hU54
  set t : ℝ := dyadicTime T₀ i with ht
  have htT : t = 2 ^ i * T₀ := rfl
  have ht1 : T₀ * F.U ^ (5 / 4 : ℝ) ≤ t := by
    rw [htT, mul_comm]
    exact mul_le_mul_of_nonneg_right hi1 (by linarith)
  have ht2 : t ≤ 2 * (T₀ * F.U ^ (5 / 4 : ℝ)) := by
    rw [htT, show 2 * (T₀ * F.U ^ (5 / 4 : ℝ)) = 2 * F.U ^ (5 / 4 : ℝ) * T₀ by ring]
    exact mul_le_mul_of_nonneg_right hi2 (by linarith)
  have hTt : T₀ ≤ t := (le_mul_of_one_le_right (by linarith) hU54).trans ht1
  have hUt : F.U ≤ t := hUT.trans hTt
  have hlt : l ^ 2 ≤ t := by
    refine le_trans ?_ ht1
    have h1 : l ^ 2 = F.U ^ (13 / 4 : ℝ) := by
      rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
      norm_num
    have h2 : F.U ^ (3 : ℝ) * F.U ^ (5 / 4 : ℝ) = F.U ^ (17 / 4 : ℝ) := by
      rw [← Real.rpow_add hU0]; norm_num
    rw [h1, hT₀, mul_assoc, h2]
    exact (Real.rpow_le_rpow_of_exponent_le hU (by norm_num)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _) hB1)
  -- the kernel `∂^j χ₀ / Λ`
  set χ : Vec d → ℝ := fun y => Λ⁻¹ * coordDeriv 1 j χ₀ y with hχ
  have hχK : IsKernel 2 χ := hΛker m' hm' j
  have h := hFA n S V K hn hK F m κ₀ T₀ hML hT1 hTM hdec b u₁ u₂ hform hmin l χ x i hl1 hχK
    hUt hlt
  -- the derivatives of the means
  have hL : L = l • 1 := rfl
  have hPD : L.PosDef := hL ▸ posDef_smul_one hl0
  have hderiv : ∀ g : Vec d → Vec d, LocallyIntegrable g →
      coordDeriv L j (kernelMean χ₀ L g) x = Λ • kernelMean χ (l • 1) g x := by
    intro g hg
    rw [hcom L g hPD hg m' j x, ← hL]
    have h1 : coordDeriv 1 j χ₀ = fun y => Λ * χ y := by
      funext y
      rw [hχ]
      change _ = Λ * (Λ⁻¹ * coordDeriv 1 j χ₀ y)
      rw [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul]
    rw [h1, kernelMean_const_mul]
  obtain ⟨hreg1, hreg2⟩ := hReg d n ρ hd1 hρ
  have hgrad : (fun s' => coordDeriv L j (kernelMean χ₀ L (minGrad b u₁ u₂ s')) x) =
      fun s' => Λ • kernelMean χ (l • 1) (minGrad b u₁ u₂ s') x := by
    funext s'
    exact hderiv _ (hreg1 _ _).2
  have hflux : (fun s' => coordDeriv L j (kernelMean χ₀ L (minFlux F ρ b u₁ u₂ s')) x) =
      fun s' => Λ • kernelMean χ (l • 1) (minFlux F ρ b u₁ u₂ s') x := by
    funext s'
    exact hderiv _ (hreg2 _ _).1.continuous.locallyIntegrable
  rw [hgrad, hflux, meanNormSq_const_smul, meanNormSq_const_smul, ← mul_add]
  refine (mul_le_mul' le_rfl h).trans ?_
  have ht0 : 0 < t := by linarith
  have hpow := flat_powers hd hU hB1 hT₀ ht1 ht2
  have hY0 : 0 ≤ F.U * (F.U * t * l ^ (-(d : ℝ)) + (T₀ / t) ^ (9 / 10 : ℝ) + (l ^ 2)⁻¹) :=
    mul_nonneg hU0.le (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hU0.le ht0.le) (Real.rpow_nonneg hl0.le _))
      (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _)) (inv_nonneg.2 (sq_nonneg _)))
  rw [lossFactor, lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg ht0.le _)), ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the loss in `t` is a loss in `U`
  have htδ : t ^ δ' ≤ (2 * K) ^ ((1 + k) * δ') * F.U ^ δ := by
    have h1 : t ≤ (2 * K) ^ (1 + k) * F.U ^ (17 / 4 : ℝ) := by
      refine ht2.trans ?_
      have h2 : F.U ^ (3 : ℝ) * F.U ^ (5 / 4 : ℝ) = F.U ^ (17 / 4 : ℝ) := by
        rw [← Real.rpow_add hU0]; norm_num
      rw [hT₀, mul_assoc, h2, ← mul_assoc, Real.rpow_add h2K0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg h2K0.le _)) (Real.rpow_nonneg hU0.le _)
    refine (Real.rpow_le_rpow ht0.le h1 hδ'0.le).trans ?_
    rw [Real.mul_rpow (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _),
      ← Real.rpow_mul h2K0.le, ← Real.rpow_mul hU0.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU ?_)
      (Real.rpow_nonneg h2K0.le _)
    rw [hδ']; linarith
  have h4B : 4 * B ≤ (2 * K) ^ (k + 4) := by
    rw [Real.rpow_add h2K0, mul_comm ((2 * K) ^ k)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h2K0.le _)
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (2 * K) ^ (4 : ℝ) :=
      Real.rpow_le_rpow zero_le_two (by linarith) (by norm_num)
    refine le_trans ?_ h1
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hΛ2 : Λ ^ 2 ≤ (2 * K) ^ (Λ ^ 2) := const_le_rpow (sq_nonneg _) hK1
  have h5 : (2 * K) ^ E = (2 * K) ^ (Λ ^ 2) * ((2 * K) ^ CF * (2 * K) ^ ((1 + k) * δ') *
      (2 * K) ^ (k + 4)) := by
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0, hE]
    congr 1; ring
  rw [h5]
  have hP : 0 ≤ (2 * K) ^ CF := Real.rpow_nonneg h2K0.le _
  have h6 := mul_le_mul (mul_le_mul_of_nonneg_left htδ hP) (hpow.trans h4B) hY0
    (mul_nonneg hP (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)))
  have h7 := mul_le_mul hΛ2 h6
    (mul_nonneg (mul_nonneg hP (Real.rpow_nonneg ht0.le _)) hY0) (Real.rpow_nonneg h2K0.le _)
  refine h7.trans_eq ?_
  ring

end HDHC
