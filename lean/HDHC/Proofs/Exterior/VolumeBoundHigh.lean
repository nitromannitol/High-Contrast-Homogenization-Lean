module

public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.LowerLevelFields
public import HDHC.Statements.Exterior.VolumeBoundHigh
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Exterior.VolumeBoundHigh.Common

/-!
# The bound (9.3) for d ≥ 5

Target `VolumeBoundHigh.Stmt`: Hypotheses: `EarlierDecay.Stmt` (C16b) and `LowerLevelFields.Stmt`
(C18.2c).

The volume: `l^d ≥ U^{5(1-η₉)/2}` and `det A_W ≥ (2K)^{-C} U^{-η₉/2} ‖M_U‖^{1/2}`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem VolumeBoundHigh.proof_of (hdec : EarlierDecay.Stmt) (hfields : LowerLevelFields.Stmt) :
    VolumeBoundHigh.Stmt := by
  intro d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hC
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  refine X1.variance_of_volume hdec hfields d 𝔟 E₀ m₀ (by omega) h𝔟 hE₀ hm₀ hC
    (LevelClass.all d) fun c E hc hE => ?_
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨C2, hC2, htwo⟩ := hE₀.two_levels (1 / 4) c 1 le_rfl (by norm_num) hc
  obtain ⟨κ, hκ0, hκ⟩ := K13.exists_level_form_bounds LimitVoltage.proof d 𝔟 c hd3 hc
  obtain ⟨Cv, hCv⟩ : ∃ Cv, Cv = C2 + κ * ((d - 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hCv0 : 0 ≤ Cv := by
    rw [hCv]
    exact add_nonneg hC2 (div_nonneg (mul_nonneg hκ0 (Nat.cast_nonneg _)) zero_le_two)
  refine ⟨Cv, hCv0, fun n S _ _ V K hn hK hV F W hF hW hred hWU _ hM l hl => ?_⟩
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hMF : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)
  have hMW : W.M.PosDef := hW.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hW0)
  have hτ := (htwo Exterior.bet E hsh hE n S V K hn hK hV F W hF
    ⟨W, hW, hred, rfl⟩).2.2.2.2.1
  rw [hWU] at hτ
  have hdet : (2 * K) ^ (-Cv) * F.U ^ (-(Exterior.eta / 2)) * √(opNorm F.M) ≤ W.A.det := by
    rw [hCv]
    exact K13.det_psdSqrt_lower hd1 hMF hMW hK.le hU0 (fun a => (hκ n S V K hn hK hV W hW a).1)
      hτ
  have hnorm : F.U ^ ((1 - Exterior.the) / 2) ≤ √(opNorm F.M) := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hM.le)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le, mul_one_div]
  -- the length
  obtain ⟨hSW, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV W hW
  have hl2 : F.U ^ ((1 - Exterior.eta) / 2) ≤ l := by
    refine le_trans ?_ (hSW.trans hl)
    rw [hWU, ← Real.rpow_mul hU0.le]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    norm_num [Exterior.eta, Exterior.bet, Exterior.eps]
  have hl1 : 1 ≤ l :=
    (Real.one_le_rpow hU1 (by norm_num [Exterior.eta])).trans hl2
  have hld : F.U ^ (5 * (1 - Exterior.eta) / 2) ≤ l ^ d := by
    refine le_trans ?_ (pow_le_pow_right₀ hl1 hd)
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) hl2 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    congr 1
    push_cast
    ring
  -- the product
  have hdet' : (2 * K) ^ (-Cv) * F.U ^ (-(Exterior.eta / 2)) * F.U ^ ((1 - Exterior.the) / 2) ≤
      W.A.det :=
    le_trans (mul_le_mul_of_nonneg_left hnorm
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))) hdet
  have hprod := mul_le_mul hld hdet' (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hU0.le _)) (pow_nonneg (by linarith) d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)))
  have e : (2 * K) ^ Cv * F.U ^ (-(5 * Exterior.sig)) * (F.U ^ (5 * (1 - Exterior.eta) / 2) *
      ((2 * K) ^ (-Cv) * F.U ^ (-(Exterior.eta / 2)) * F.U ^ ((1 - Exterior.the) / 2))) =
      F.U ^ (-(5 * Exterior.sig) + 5 * (1 - Exterior.eta) / 2 + -(Exterior.eta / 2) +
        (1 - Exterior.the) / 2) := by
    have h1 : (2 * K) ^ Cv * (2 * K) ^ (-Cv) = 1 := by
      rw [← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero]
    rw [Real.rpow_add hU0, Real.rpow_add hU0, Real.rpow_add hU0]
    linear_combination (F.U ^ (-(5 * Exterior.sig)) * F.U ^ (5 * (1 - Exterior.eta) / 2) *
      F.U ^ (-(Exterior.eta / 2)) * F.U ^ ((1 - Exterior.the) / 2)) * h1
  have hsqrt : √F.U * F.U ^ (2 + Exterior.alp) = F.U ^ (1 / 2 + (2 + Exterior.alp)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0]
  rw [e, hsqrt]
  refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
  norm_num [Exterior.alp, Exterior.sig, Exterior.eta, Exterior.the]

end HDHC
