module

public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.LowerLevelFields
public import HDHC.Statements.Exterior.VolumeBoundFour
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Exterior.LastFields.Means
import HDHC.Proofs.Exterior.LastFields.Numbers
import HDHC.Proofs.Exterior.VolumeBoundFour.Det
import HDHC.Proofs.Exterior.VolumeBoundHigh.Common

/-!
# The bound (9.3) for d = 4 and two large eigenvalues

Target `VolumeBoundFour.Stmt`: Hypotheses: `EarlierDecay.Stmt` (C16b) and `LowerLevelFields.Stmt`
(C18.2c).

The volume: `l⁴ ≥ U^{2(1-η₉)}` and `det A_W ≥ (2K)^{-C} U^{(1-θ₀+κ)/2 - η₉}`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem VolumeBoundFour.proof_of (hdec : EarlierDecay.Stmt) (hfields : LowerLevelFields.Stmt) :
    VolumeBoundFour.Stmt := by
  intro 𝔟 E₀ m₀ h𝔟 hE₀ hm₀ hC
  refine X1.variance_of_volume hdec hfields 4 𝔟 E₀ m₀ le_rfl h𝔟 hE₀ hm₀ hC
    (LevelClass.wide 4) fun c E hc hE => ?_
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hκ1 : 1 ≤ 𝔟.compare := le_trans (by norm_num) h𝔟
  have hκ0 : 0 < 𝔟.compare := by linarith
  obtain ⟨κ, hκ, hbnd⟩ :=
    K13.exists_level_form_bounds LimitVoltage.proof 4 𝔟 c (by norm_num) hc
  refine ⟨κ + 𝔟.compare, by linarith,
    fun n S _ _ V K hn hK hV F W hF hW hred hWU h𝒩 hM l hl => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hMF : F.M.PosDef := hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hU0)
  have hMW : W.M.PosDef := hW.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hW0)
  have hcomp := (X1.level_comparison 4 𝔟 c (by norm_num) hc hκ1 n S V K hn hK hV F W hF hW hred).2
  have hUW : F.U / W.U = F.U ^ Exterior.eta := by
    rw [hWU, div_eq_iff (Real.rpow_pos_of_pos hU0 _).ne', ← Real.rpow_add hU0,
      add_sub_cancel, Real.rpow_one]
  rw [hUW] at hcomp
  set Q : ℝ := 𝔟.compare * F.U ^ Exterior.eta with hQ
  have hQ0 : 0 < Q := mul_pos hκ0 (Real.rpow_pos_of_pos hU0 _)
  -- the two large eigenvalues of `M_W`
  have htop : F.U ^ (1 - Exterior.the) / Q ≤ opNorm W.M := by
    have h1 : opNorm F.M ≤ Q * opNorm W.M := by
      refine (opNorm_le_iff hMF.posSemidef (mul_nonneg hQ0.le (opNorm_nonneg _))).2 fun a => ?_
      have h2 := (opNorm_le_iff hMW.posSemidef (opNorm_nonneg _)).1 le_rfl a
      rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec] at h2 ⊢
      refine (hcomp a).trans ?_
      exact (mul_le_mul_of_nonneg_left h2 hQ0.le).trans_eq (mul_assoc _ _ _).symm
    rw [div_le_iff₀ hQ0, mul_comm]
    exact hM.le.trans h1
  obtain ⟨v, w, hv, hw, hvw, hplane⟩ := h𝒩
  have hplane' : ∀ s t : ℝ, F.U ^ Exterior.kap / Q * (s ^ 2 + t ^ 2) ≤
      vecDot (s • v + t • w) (W.M *ᵥ (s • v + t • w)) := by
    intro s t
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ0, mul_comm (vecDot _ _)]
    exact (hplane s t).trans (hcomp _)
  have hdet := X1.det_ge_of_plane hMW.posSemidef (d := 4) (by norm_num)
    (Real.rpow_nonneg h2K0.le (-κ))
    (div_nonneg (Real.rpow_nonneg hU0.le _) hQ0.le)
    (fun a => (hbnd n S V K hn hK hV W hW a).1) hv hw hvw hplane'
  have hdet1 : F.U ^ (1 - Exterior.the) / Q * (F.U ^ Exterior.kap / Q) *
      ((2 * K) ^ (-κ)) ^ 2 ≤ W.M.det := by
    refine le_trans ?_ hdet
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htop
      (div_nonneg (Real.rpow_nonneg hU0.le _) hQ0.le)) (sq_nonneg _)
  set p : ℝ := (1 - Exterior.the + Exterior.kap - 2 * Exterior.eta) / 2 with hp
  have hdetA : (2 * K) ^ (-(κ + 𝔟.compare)) * F.U ^ p ≤ W.A.det := by
    have h1 : (2 * K) ^ (-(κ + 𝔟.compare)) ≤ (2 * K) ^ (-κ) / 𝔟.compare := by
      rw [neg_add, Real.rpow_add h2K0, Real.rpow_neg h2K0.le 𝔟.compare, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg h2K0.le _) hκ0
        (X1.le_base_rpow hκ0.le h2K)
    have h2 : ((2 * K) ^ (-κ) / 𝔟.compare * F.U ^ p) ^ 2 ≤ W.M.det := by
      refine le_trans (le_of_eq ?_) hdet1
      have h3 : (F.U ^ p) ^ 2 * (F.U ^ Exterior.eta) ^ 2 =
          F.U ^ (1 - Exterior.the) * F.U ^ Exterior.kap := by
        rw [← mul_pow, ← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_natCast,
          ← Real.rpow_mul hU0.le]
        congr 1
        rw [hp]
        push_cast
        ring
      have hη0 : F.U ^ Exterior.eta ≠ 0 := (Real.rpow_pos_of_pos hU0 _).ne'
      rw [hQ]
      field_simp
      linear_combination h3
    have h4 : (2 * K) ^ (-κ) / 𝔟.compare * F.U ^ p ≤ W.A.det := by
      change _ ≤ (psdSqrt W.M).det
      rw [K13.det_psdSqrt hMW.posSemidef]
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt h2)
      rw [Real.sqrt_sq (mul_nonneg (div_nonneg (Real.rpow_nonneg h2K0.le _) hκ0.le)
        (Real.rpow_nonneg hU0.le _))]
    exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hU0.le _)) h4
  -- the length
  obtain ⟨hSW, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV W hW
  have hl2 : F.U ^ ((1 - Exterior.eta) / 2) ≤ l := by
    refine le_trans ?_ (hSW.trans hl)
    rw [hWU, ← Real.rpow_mul hU0.le]
    refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
    norm_num [Exterior.eta, Exterior.bet, Exterior.eps]
  have hld : F.U ^ (2 * (1 - Exterior.eta)) ≤ l ^ 4 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) hl2 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    congr 1
    push_cast
    ring
  -- the product
  have hprod := mul_le_mul hld hdetA (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg hU0.le _)) ((Real.rpow_nonneg hU0.le _).trans hld)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)))
  have e : (2 * K) ^ (κ + 𝔟.compare) * F.U ^ (-(5 * Exterior.sig)) *
      (F.U ^ (2 * (1 - Exterior.eta)) * ((2 * K) ^ (-(κ + 𝔟.compare)) * F.U ^ p)) =
      F.U ^ (-(5 * Exterior.sig) + 2 * (1 - Exterior.eta) + p) := by
    have h1 : (2 * K) ^ (κ + 𝔟.compare) * (2 * K) ^ (-(κ + 𝔟.compare)) = 1 := by
      rw [← Real.rpow_add h2K0, add_neg_cancel, Real.rpow_zero]
    rw [Real.rpow_add hU0, Real.rpow_add hU0]
    linear_combination (F.U ^ (-(5 * Exterior.sig)) * F.U ^ (2 * (1 - Exterior.eta)) *
      F.U ^ p) * h1
  have hsqrt : √F.U * F.U ^ (2 + Exterior.alp) = F.U ^ (1 / 2 + (2 + Exterior.alp)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0]
  rw [e, hsqrt]
  refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
  rw [hp]
  norm_num [Exterior.alp, Exterior.sig, Exterior.eta, Exterior.the, Exterior.kap]

end HDHC
