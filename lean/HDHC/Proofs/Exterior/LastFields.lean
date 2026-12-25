module

public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.LowerLevelFields
public import HDHC.Statements.Exterior.LastFields
import HDHC.Proofs.Closing.Means
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.Closing
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Compact.MassLevel
import HDHC.Proofs.Exterior.LastFields.Means
import HDHC.Proofs.Exterior.LastFields.Numbers

/-!
# The mean fields at the last lengths, all spectra

Target `LastFields.Stmt`: Hypotheses: `EarlierDecay.Stmt` (C16b) and `LowerLevelFields.Stmt`
(C18.2c).

`t` is the first dyadic multiple of `T₀` with `t ≥ U max(S_U², l²)`, and the exponent of C16b is
`a = 1 - η₉ / (2 M')`, `M' = max M 1`. Then `l² R ≲ S_U² U^{2η₉}`, and C18.3 gives the three bounds.
The argument is uniform in `U`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem LastFields.proof_of (hdec : EarlierDecay.Stmt) (hfields : LowerLevelFields.Stmt) :
    LastFields.Stmt := by
  intro d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hC ρ hρ c E M δ hc hE hδ
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hE0 : 0 ≤ E := (hE₀.nonneg _ _).trans hE
  have hκ1 : 1 ≤ 𝔟.compare := le_trans (by norm_num) h𝔟
  obtain ⟨M', hM'⟩ : ∃ M', M' = max M 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := hM' ▸ le_max_right _ _
  have hMM' : M ≤ M' := hM' ▸ le_max_left _ _
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - Exterior.eta / (2 * M') := ⟨_, rfl⟩
  have hη : 0 < Exterior.eta := by norm_num [Exterior.eta]
  have hηM : Exterior.eta / (2 * M') < 1 := by
    rw [div_lt_one (by linarith)]
    exact lt_of_lt_of_le (b := (2 : ℝ)) (by norm_num [Exterior.eta]) (by linarith)
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1 := by
    have : 0 < Exterior.eta / (2 * M') := div_pos hη (by linarith)
    rw [ha]; linarith
  -- the constants
  obtain ⟨s, hmass⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c hd1 hc
  obtain ⟨C₀, δ₁, cw, hδ₁, -, hD⟩ := hdec d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd h𝔟 hE₀ hsh
    (by norm_num [Exterior.bet, Exterior.eps]) hm₀ hC c E hc hE s a ha0 ha1
  obtain ⟨C2, hC2, htwo⟩ := hE₀.two_levels (1 / 4) c 1 le_rfl (by norm_num) hc
  obtain ⟨κ, hκ0, hκ⟩ := K13.exists_level_form_bounds LimitVoltage.proof d 𝔟 c hd3 hc
  obtain ⟨MT, hMT⟩ : ∃ MT, MT = 2 * (E + κ + 1 + M') + 2 := ⟨_, rfl⟩
  have hMT0 : 0 ≤ MT := by rw [hMT]; linarith
  obtain ⟨Cf, hCf, hf⟩ := hfields d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hsh hm₀ hC c E hc hE
    s 1 0 MT (δ / 2) le_rfl hMT0 (by linarith) a C₀ δ₁ cw ha0 hδ₁
  obtain ⟨Cm, hCm, hm⟩ := LowerLevelMeans.proof d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hsh hm₀ hC
    c E hc hE ρ hρ 1 MT (δ / 2) hMT0 (by linarith)
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 2 * C2 + κ * ((d - 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by
    rw [hc1]
    exact add_nonneg (by linarith) (div_nonneg (mul_nonneg hκ0 (Nat.cast_nonneg _)) zero_le_two)
  refine ⟨Cm + Cf + c1 + Cm + 4 + 2 * 𝔟.compare, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred hWU b u₁ u₂ hb hu l χ y hχ hl hlU D f j
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hchain : IsChainBelow V 𝔟.compare c 1 F W := ⟨W, hW, hred, rfl⟩
  obtain ⟨m, κ₀, hML⟩ := hmass n S V K hn hK hV F hF
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  obtain ⟨SW, hSW⟩ : ∃ SW, SW = W.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  have hDdef : D = SF * F.U ^ (2 * Exterior.eta) := by rw [hSF]
  have hHD := hD n S V K hn hK F m κ₀ hML
  have htw := htwo Exterior.bet E hsh hE n S V K hn hK hV F W hF hchain
  obtain ⟨hSFlow, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV F hF
  obtain ⟨hSWlow, -, hSW2⟩ :=
    hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV W hW
  have hbet : (1 : ℝ) / 2 ≤ Exterior.bet := by norm_num [Exterior.bet, Exterior.eps]
  have hbet1 : Exterior.bet + 1 / 4 ≤ 1 := by norm_num [Exterior.bet, Exterior.eps]
  rw [← hSF] at hSFlow htw
  rw [← hSW] at hSWlow hSW2 htw hl
  have hSF1 : 1 ≤ SF := (Real.one_le_rpow hU1 (by linarith)).trans hSFlow
  have hSFU : F.U ^ Exterior.bet ≤ SF := hSFlow
  have hSW1 : 1 ≤ SW := (Real.one_le_rpow hW.one_le (by linarith)).trans hSWlow
  have hSF0 : 0 < SF := by linarith
  have hSW0 : 0 < SW := by linarith
  have hl1 : 1 ≤ l := hSW1.trans hl
  have hl0 : 0 < l := by linarith
  -- the matrices
  have hMF : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)
  have hMW : W.M.PosDef := hW.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hW0)
  have hFbnd := hκ n S V K hn hK hV F hF
  have hWbnd := hκ n S V K hn hK hV W hW
  have hdetA : 0 < W.A.det := by
    have h1 : IsUnit W.A.det := CompactK1.isUnit_det_psdSqrt hMW
    exact lt_of_le_of_ne (psdSqrt_posSemidef W.M).det_nonneg h1.ne_zero.symm
  have hdet : 0 < (l • W.A).det := by
    rw [det_smul]
    exact mul_pos (pow_pos hl0 _) hdetA
  -- the upper bound of `S_U`
  have hnormF : (2 * K) ^ (-κ) ≤ opNorm F.M := by
    obtain ⟨w, hw⟩ : ∃ w : Vec d, w = Pi.single ⟨0, hd1⟩ 1 := ⟨_, rfl⟩
    have hne : vecNormSq w = 1 := by
      rw [CompactK1.vecNormSq_eq_dotProduct', hw, single_one_dotProduct, Pi.single_eq_same]
    have h1 := (opNorm_le_iff hMF.posSemidef (opNorm_nonneg _)).1 le_rfl w
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h1
    have h2 := (hFbnd w).1
    rw [hne, mul_one] at h2
    exact h2.trans h1
  have hSFup : SF ≤ (2 * K * F.U) ^ (E + κ + 1) := by
    rw [hSF]
    exact X1.radius_le h2K1 hU1 hE0 hκ0 hnormF
  -- the time
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = F.U * SF ^ 2 *
      F.U ^ (-(min (1 / 40) ((2 * Exterior.bet - 1) / 20) / 3)) := ⟨_, rfl⟩
  have hHD' : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw := by
    rw [hT₀, hSF]
    exact hHD
  have hexp : min (1 / 40) ((2 * Exterior.bet - 1) / 20) / 3 = Exterior.eps / 30 := by
    have : (2 * Exterior.bet - 1) / 20 = Exterior.eps / 10 := by
      unfold Exterior.bet; ring
    rw [this, min_eq_right (by norm_num [Exterior.eps])]
    ring
  rw [hexp] at hT₀
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max SF l := ⟨_, rfl⟩
  have hSQ : SF ≤ Q := hQ ▸ le_max_left _ _
  have hlQ : l ≤ Q := hQ ▸ le_max_right _ _
  have hQ1 : 1 ≤ Q := hSF1.trans hSQ
  have hT1 : 1 ≤ T₀ := by
    have h1 : 1 ≤ F.U * F.U ^ (-(Exterior.eps / 30)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one F.U]
      rw [← Real.rpow_add hU0]
      exact Real.one_le_rpow hU1 (by norm_num [Exterior.eps])
    rw [hT₀, mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hSF1)
  have hTle : T₀ ≤ F.U * SF ^ 2 := by
    rw [hT₀]
    refine mul_le_of_le_one_right (mul_nonneg hU0.le (sq_nonneg _)) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos hU1 (by norm_num [Exterior.eps])
  have hTτ : T₀ ≤ F.U * Q ^ 2 :=
    hTle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSF0.le hSQ 2) hU0.le)
  obtain ⟨i, hi1, hi2⟩ := X1.exists_dyadicTime (by linarith) hTτ
  obtain ⟨t, ht⟩ : ∃ t, t = dyadicTime T₀ i := ⟨_, rfl⟩
  rw [← ht] at hi1 hi2
  have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hU0 (pow_pos (by linarith) 2)) hi1
  have hUt : F.U ≤ t :=
    (le_mul_of_one_le_right hU0.le (one_le_pow₀ hQ1)).trans hi1
  have h2KU1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K1 hU1
  have h2KU0 : 0 < 2 * K * F.U := by linarith
  have hlMT : l ≤ (2 * K * F.U) ^ M' := by
    refine hlU.trans ((Real.rpow_le_rpow_of_exponent_le hU1 hMM').trans ?_)
    exact Real.rpow_le_rpow hU0.le (le_mul_of_one_le_left hU0.le h2K1) (by linarith)
  have hMTl : l ≤ (2 * K * F.U) ^ MT :=
    hlMT.trans (Real.rpow_le_rpow_of_exponent_le h2KU1 (by rw [hMT]; linarith))
  have htMT : t ≤ (2 * K * F.U) ^ MT := by
    have h1 : Q ≤ (2 * K * F.U) ^ (E + κ + 1 + M') := by
      rw [hQ]
      exact max_le (hSFup.trans (Real.rpow_le_rpow_of_exponent_le h2KU1 (by linarith)))
        (hlMT.trans (Real.rpow_le_rpow_of_exponent_le h2KU1 (by linarith)))
    rw [hMT]
    exact X1.time_le h2K hU1 (zero_le_one.trans hQ1) h1 hi2.le
  -- C18.2c
  have hR := ((hf n S V K hn hK F W m κ₀ hML hW hchain l χ y (hSW ▸ hl) hMTl hχ).2 T₀ hT1
    hHD').2 b u₁ u₂ hb hu i (by
      refine ⟨ht ▸ hUt, ht ▸ htMT, ?_⟩
      rw [neg_zero, Real.rpow_zero, one_mul, ← hSF, ← hQ, ← ht]
      exact hi1)
  rw [← ht] at hR
  -- the two errors
  have hratio : Q ^ 2 / l ^ 2 ≤ (2 * K) ^ (2 * C2) * (SF ^ 2 / SW ^ 2) := by
    rw [hQ]
    refine X1.max_sq_div_le h2K1 hC2 hSW0 hl ?_
    have h2 := htw.2.1
    rw [div_le_iff₀ hSF0] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (Real.rpow_nonneg h2K0.le _) ?_) hSF0.le)
    exact Real.rpow_le_one (div_nonneg hW0.le hU0.le) ((div_le_one hU0).2 hred.le)
      (by linarith)
  have hvolW : (2 * K) ^ (-(κ * ((d - 1 : ℕ) : ℝ) / 2)) * F.U ^ ((1 - Exterior.eta) *
      (2 * Exterior.bet + 1 / 2)) ≤ SW ^ 2 * W.A.det := by
    have h1 := K13.opNorm_mul_pow_le_det hMW.posSemidef hd1
      (Real.rpow_nonneg h2K0.le (-κ)) fun a => (hWbnd a).1
    have h2 : √(opNorm W.M * ((2 * K) ^ (-κ)) ^ (d - 1)) ≤ W.A.det := by
      change _ ≤ (psdSqrt W.M).det
      rw [K13.det_psdSqrt hMW.posSemidef]
      exact Real.sqrt_le_sqrt h1
    have h3 : √(((2 * K) ^ (-κ)) ^ (d - 1)) =
        (2 * K) ^ (-(κ * ((d - 1 : ℕ) : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * K) ^ (-κ)), ← Real.rpow_mul h2K0.le,
        ← Real.rpow_mul h2K0.le]
      congr 1
      ring
    rw [Real.sqrt_mul (opNorm_nonneg _), h3] at h2
    have h4 : F.U ^ ((1 - Exterior.eta) * (2 * Exterior.bet + 1 / 2)) =
        W.U ^ (2 * Exterior.bet + 1 / 2) := by rw [hWU, ← Real.rpow_mul hU0.le]
    rw [h4, mul_comm]
    refine (mul_le_mul_of_nonneg_right hSW2 (Real.rpow_nonneg h2K0.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hV1 := X1.sq_mul_error_le (d := d) hd h2K1 hU1 hSF1 hSW0 hl1 (Q := Q)
    hdetA hi1 hi2.le hratio hvolW
  have hc1' : 2 * C2 + κ * ((d - 1 : ℕ) : ℝ) / 2 = c1 := hc1.symm
  rw [hc1'] at hV1
  have hV2 := X1.sq_mul_rpow_le (t := t) (T := T₀) (M' := M') (a := a) hU1 hSF1 hl0
    (by linarith) ha hM'1 (hlU.trans (Real.rpow_le_rpow_of_exponent_le hU1 hMM')) hTle
    (by rw [← hQ]; exact hi1)
  -- C18.3
  have h18 := (hm n S V K hn hK hV F W hF hW hchain b u₁ u₂ hb hu l χ y (hSW ▸ hl) hMTl hχ).2
  have hlin : ∀ x, kernelMean χ (l • W.A)
      (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y =
        j x - W.Km *ᵥ f x := fun x =>
    X1.kernelMean_flux_sub hd1 hρ hχ.contDiff.continuous hχ.hasCompactSupport hdet F W.Km b
      u₁ u₂ x y
  simp only [hlin] at h18
  -- the bound of the left side of C18.3
  have hWS : W.U ≤ SF ^ 2 := by
    have h1 : F.U ≤ SF ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) hSFU 2
      refine le_trans ?_ h2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
      conv_lhs => rw [← Real.rpow_one F.U]
      refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
      push_cast
      linarith
    exact hred.le.trans h1
  obtain ⟨X, hX⟩ : ∃ X, X = (2 * K) ^ (Cm + Cf + c1 + Cm + 4) * F.U ^ δ *
      (SF ^ 2 * F.U ^ (2 * Exterior.eta) / l ^ 2) := ⟨_, rfl⟩
  have hbound : Cm * ((2 * K) ^ Cf * F.U ^ (δ / 2) *
        (√F.U * t / (l • W.A).det + (T₀ / t) ^ a)) +
      (2 * K) ^ Cm * F.U ^ (δ / 2) * (W.U / l ^ 2) ≤ X := by
    have hdl : (l • W.A).det = l ^ d * W.A.det := by
      rw [det_smul, Fintype.card_fin]
    rw [hX, hdl]
    exact X1.fields_number h2K hU1 hδ hη.le hCm hCf hc10 hl0 hWS
      (by rw [mul_add]; exact add_le_add hV1 hV2)
  have h19 : ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ f x) +
      ENNReal.ofReal (W.U / F.U) *
        meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤ ENNReal.ofReal X := by
    refine h18.trans ((add_le_add (mul_le_mul_right hR _) le_rfl).trans ?_)
    have h0 : 0 ≤ (2 * K) ^ Cf * F.U ^ (δ / 2) :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    have h1 : 0 ≤ (2 * K) ^ Cm * F.U ^ (δ / 2) :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    have h2 : 0 ≤ √F.U * t / (l • W.A).det + (T₀ / t) ^ a :=
      add_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht0.le) hdet.le)
        (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _)
    rw [lossFactor, lossFactor, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul hCm,
      ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_add (mul_nonneg hCm (mul_nonneg h0 h2))
        (mul_nonneg h1 (div_nonneg hW0.le (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal hbound
  have hfm : Measurable fun x => vecNormSq (W.A *ᵥ f x) :=
    X1.measurable_sq_mean_grad W.A hχ.contDiff.continuous (l • W.A) y b.1
      (u := fun x => u₁ x + u₂ x)
      fun z => (hu.forward.measurable_volt z).add (hu.adjoint.measurable_volt z)
  have hform := (X1.level_comparison d 𝔟 c hd3 hc hκ1 n S V K hn hK hV F W hF hW hred).1
  obtain ⟨h1, h2, h3⟩ := X1.split_bounds hF hW (by linarith) hform f j hfm h19
  have hUW : F.U / W.U = F.U ^ Exterior.eta := by
    rw [hWU, div_eq_iff (Real.rpow_pos_of_pos hU0 _).ne', ← Real.rpow_add hU0,
      add_sub_cancel, Real.rpow_one]
  obtain ⟨e1, e2, e3⟩ := X1.fields_final (CF := Cm + Cf + c1 + Cm + 4) (κ := 𝔟.compare)
    (δ := δ) h2K hU1 hη.le hκ1 hX hDdef hUW
  have hL : 0 ≤ (2 * K) ^ (Cm + Cf + c1 + Cm + 4 + 2 * 𝔟.compare) * F.U ^ δ :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
  have hUW0 : 0 ≤ F.U / W.U := div_nonneg hU0.le hW0.le
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · rw [lossFactor, ← ENNReal.ofReal_mul hU0.le, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal e1
  · rw [lossFactor, ← ENNReal.ofReal_mul hUW0, ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal e2
  · rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hUW0),
      ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal e3

end HDHC
