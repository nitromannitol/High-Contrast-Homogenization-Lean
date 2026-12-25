module

public import HDHC.Defs.Exterior.Class
public import HDHC.Statements.Compact.EarlierDecay
public import HDHC.Statements.Compact.LowerLevelFields
import HDHC.Proofs.Closing.Means
import HDHC.Proofs.Compact.Closing
import HDHC.Proofs.Compact.MassLevel
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Exterior.LastFields.Means
import HDHC.Proofs.Exterior.LastTime
import HDHC.Proofs.ThreeStart.CubeMeans

/-!
# The bound (9.3) from a lower bound of the volume

Helper of the targets `VolumeBoundHigh.Stmt` and `VolumeBoundFour.Stmt`: the bound (9.3) holds for a
class of levels if the volume `l^d det A_W` of the ellipsoid is large enough in C18.2c. For `U ≤
(2K)^C` it is C18.1. Otherwise C18.2c at the first dyadic multiple `t` of `T₀` with `t ≥ U^{2+α}`,
with the exponent `a = 1/2` in C16b.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X1

theorem variance_of_volume (hdec : EarlierDecay.Stmt) (hfields : LowerLevelFields.Stmt)
    (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ)
    (hd : 4 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hm₀ : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) (𝒩 : LevelClass d)
    (hvol : ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E → ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) → 𝒩 n S V K F →
      F.U ^ (1 - Exterior.the) < opNorm F.M →
      ∀ l : ℝ, W.radius Exterior.bet (1 / 4) E K ≤ l →
        √F.U * F.U ^ (2 + Exterior.alp) ≤
          (2 * K) ^ Cv * F.U ^ (-(5 * Exterior.sig)) * (l ^ d * W.A.det)) :
    HasVarianceBound d 𝔟 E₀ 𝒩 (m₀ + d + 2) := by
  intro c E hc hE
  have hd1 : 1 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hsig : 0 < Exterior.sig := by norm_num [Exterior.sig]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Vec d → ℝ, IsBump ρ := exists_isBump d
  obtain ⟨s, hmass⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c hd1 hc
  obtain ⟨C₀, δ₁, cw, hδ₁, -, hD⟩ := hdec d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd h𝔟 hE₀ hsh
    (by norm_num [Exterior.bet, Exterior.eps]) hm₀ hC c E hc hE s (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨CT, hCT, htime⟩ := LastTime.proof d 𝔟 E₀ hd3 hE₀ c E hc hE
  obtain ⟨Cv, hCv, hv⟩ := hvol c E hc hE
  obtain ⟨Cf, hCf, hf⟩ := hfields d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hsh hm₀ hC c E
    hc hE s 1 0 3 Exterior.sig le_rfl (by norm_num) hsig (1 / 2) C₀ δ₁ cw (by norm_num) hδ₁
  obtain ⟨Cm, hCm, hm⟩ := LowerLevelMeans.proof d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hsh hm₀ hC
    c E hc hE ρ hρ 1 1 Exterior.sig zero_le_one hsig
  refine ⟨max (Cm + 5 * Exterior.sig * CT) (Cf + Cv + 2),
    le_trans (by linarith) (le_max_right _ _), ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred hWU h𝒩 hM b u₁ u₂ hb hu l χ y hχ hl hl2
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hmono : ∀ {x y : ℝ}, x ≤ y → F.U ^ x ≤ F.U ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hchain : IsChainBelow V 𝔟.compare c 1 F W := ⟨W, hW, hred, rfl⟩
  have hlM : l ≤ (2 * K * F.U) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have h1 : F.U ^ (1 / 2 + Exterior.sig) ≤ F.U := by
      conv_rhs => rw [← Real.rpow_one F.U]
      exact hmono (by norm_num [Exterior.sig])
    exact hl2.trans (mul_le_mul h2K h1 (Real.rpow_nonneg hU0.le _) h2K0.le)
  by_cases hbig : (2 * K) ^ CT ≤ F.U
  swap
  · -- bounded `U`: C18.1
    have hR := (hm n S V K hn hK hV F W hF hW hchain b u₁ u₂ hb hu l χ y hl hlM hχ).1
    refine hR.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : F.U ^ (5 * Exterior.sig) ≤ (2 * K) ^ (5 * Exterior.sig * CT) := by
      rw [mul_comm (5 * Exterior.sig) CT, Real.rpow_mul h2K0.le]
      exact Real.rpow_le_rpow hU0.le (not_le.1 hbig).le (by linarith)
    have h2 : F.U ^ Exterior.sig =
        F.U ^ (5 * Exterior.sig) * F.U ^ (-(4 * Exterior.sig)) := by
      rw [← Real.rpow_add hU0]
      congr 1
      ring
    rw [h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _)
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _)).trans ?_
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)
  -- large `U`: C18.2c
  obtain ⟨m, κ₀, hML⟩ := hmass n S V K hn hK hV F hF
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  have hHD := hD n S V K hn hK F m κ₀ hML
  obtain ⟨hSFlow, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV F hF
  obtain ⟨hSWlow, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV W hW
  have hbet : 0 ≤ Exterior.bet := by norm_num [Exterior.bet, Exterior.eps]
  have hSF1 : 1 ≤ SF := hSF ▸ (Real.one_le_rpow hU1 hbet).trans hSFlow
  have hl1 : 1 ≤ l := ((Real.one_le_rpow hW.one_le hbet).trans hSWlow).trans hl
  have hl0 : 0 < l := by linarith
  have hdetA : 0 < W.A.det := by
    have hMW : W.M.PosDef := hW.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hW0)
    have h1 : IsUnit W.A.det := CompactK1.isUnit_det_psdSqrt hMW
    exact lt_of_le_of_ne (psdSqrt_posSemidef W.M).det_nonneg h1.ne_zero.symm
  have hvolpos : 0 < l ^ d * W.A.det := mul_pos (pow_pos hl0 _) hdetA
  have hdl : (l • W.A).det = l ^ d * W.A.det := by
    rw [det_smul, Fintype.card_fin]
  have ht := htime n S V K hn hK hV F hF hbig hM
  dsimp only at ht
  rw [← hSF] at ht
  obtain ⟨-, hTτ, hSτ, hlτ, hsq⟩ := ht
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = F.U * SF ^ 2 * F.U ^ (-(Exterior.eps / 30)) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = F.U ^ (2 + Exterior.alp) := ⟨_, rfl⟩
  rw [← hT₀, ← hτ] at hTτ hsq
  rw [← hτ] at hSτ hlτ
  have hHD' : HasDecay (F.walkEnv V m κ₀) K F.U T₀ (1 / 2) C₀ δ₁ cw := by
    have hexp : min (1 / 40) ((2 * Exterior.bet - 1) / 20) / 3 = Exterior.eps / 30 := by
      have : (2 * Exterior.bet - 1) / 20 = Exterior.eps / 10 := by
        unfold Exterior.bet; ring
      rw [this, min_eq_right (by norm_num [Exterior.eps])]
      ring
    rw [hT₀, hSF, ← hexp]
    exact hHD
  have hT1 : 1 ≤ T₀ := by
    have h1 : 1 ≤ F.U * F.U ^ (-(Exterior.eps / 30)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one F.U]
      rw [← Real.rpow_add hU0]
      exact Real.one_le_rpow hU1 (by norm_num [Exterior.eps])
    rw [hT₀, mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hSF1)
  obtain ⟨i, hi1, hi2⟩ := exists_dyadicTime (by linarith) hTτ
  obtain ⟨t, htd⟩ : ∃ t, t = dyadicTime T₀ i := ⟨_, rfl⟩
  rw [← htd] at hi1 hi2
  have hUτ : F.U ≤ τ := by
    rw [hτ]
    conv_lhs => rw [← Real.rpow_one F.U]
    exact hmono (by norm_num [Exterior.alp])
  have ht0 : 0 < t := by linarith
  have h2KU1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K1 hU1
  have ht3 : t ≤ (2 * K * F.U) ^ (3 : ℝ) := by
    have h1 : τ ≤ F.U ^ (3 : ℝ) := hτ ▸ hmono (by norm_num [Exterior.alp])
    have h2 : 2 ≤ (2 * K) ^ (3 : ℝ) := by
      refine h2K.trans ?_
      conv_lhs => rw [← Real.rpow_one (2 * K)]
      exact Real.rpow_le_rpow_of_exponent_le h2K1 (by norm_num)
    rw [Real.mul_rpow h2K0.le hU0.le]
    exact hi2.le.trans (mul_le_mul h2 h1 (hτ ▸ Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg h2K0.le _))
  have hlate : F.U * max SF l ^ 2 ≤ t := by
    refine le_trans ?_ hi1
    rcases le_total SF l with h | h
    · rw [max_eq_right h]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hl2 2) hU0.le).trans hlτ
    · rw [max_eq_left h]
      exact hSτ
  have hR := ((hf n S V K hn hK F W m κ₀ hML hW hchain l χ y hl
    (hlM.trans (Real.rpow_le_rpow_of_exponent_le h2KU1 (by norm_num))) hχ).2 T₀ hT1
    hHD').2 b u₁ u₂ hb hu i (by
      refine ⟨htd ▸ hUτ.trans hi1, htd ▸ ht3, ?_⟩
      rw [neg_zero, Real.rpow_zero, one_mul, ← hSF, ← htd]
      exact hlate)
  rw [← htd, hdl] at hR
  -- the two errors
  have h1 : √F.U * t / (l ^ d * W.A.det) ≤
      2 * (2 * K) ^ Cv * F.U ^ (-(5 * Exterior.sig)) := by
    rw [div_le_iff₀ hvolpos]
    have h3 := hv n S V K hn hK hV F W hF hW hred hWU h𝒩 hM l hl
    rw [← hτ] at h3
    calc √F.U * t ≤ √F.U * (2 * τ) := mul_le_mul_of_nonneg_left hi2.le (Real.sqrt_nonneg _)
      _ = 2 * (√F.U * τ) := by ring
      _ ≤ 2 * ((2 * K) ^ Cv * F.U ^ (-(5 * Exterior.sig)) * (l ^ d * W.A.det)) :=
          mul_le_mul_of_nonneg_left h3 zero_le_two
      _ = _ := by ring
  have h2 : (T₀ / t) ^ (1 / 2 : ℝ) ≤ F.U ^ (-(5 * Exterior.sig)) := by
    have hT0 : 0 ≤ T₀ := by linarith
    have hτ0 : 0 < τ := lt_of_lt_of_le hU0 hUτ
    rw [← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hT0 hτ0 hi1)).trans (hsq.trans ?_)
    exact hmono (by norm_num [Exterior.alp, Exterior.sig])
  refine hR.trans ?_
  rw [lossFactor, ← ENNReal.ofReal_mul
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (2 * K) ^ Cf * (2 * (2 * K) ^ Cv + 1) ≤ (2 * K) ^ (Cf + Cv + 2) := by
    have h5 : 1 ≤ (2 * K) ^ Cv := Real.one_le_rpow h2K1 hCv
    have h6 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have h7 : 2 * (2 * K) ^ Cv + 1 ≤ (2 * K) ^ (Cv + 2) := by
      rw [Real.rpow_add h2K0]
      have := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg h2K0.le Cv)
      linarith
    rw [add_assoc, Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg h2K0.le _)
  have h8 : F.U ^ Exterior.sig * F.U ^ (-(5 * Exterior.sig)) =
      F.U ^ (-(4 * Exterior.sig)) := by
    rw [← Real.rpow_add hU0]
    congr 1
    ring
  calc (2 * K) ^ Cf * F.U ^ Exterior.sig *
        (√F.U * t / (l ^ d * W.A.det) + (T₀ / t) ^ (1 / 2 : ℝ))
      ≤ (2 * K) ^ Cf * F.U ^ Exterior.sig *
        (2 * (2 * K) ^ Cv * F.U ^ (-(5 * Exterior.sig)) + F.U ^ (-(5 * Exterior.sig))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))
    _ = (2 * K) ^ Cf * (2 * (2 * K) ^ Cv + 1) *
        (F.U ^ Exterior.sig * F.U ^ (-(5 * Exterior.sig))) := by ring
    _ ≤ (2 * K) ^ max (Cm + 5 * Exterior.sig * CT) (Cf + Cv + 2) *
        F.U ^ (-(4 * Exterior.sig)) := by
        rw [h8]
        exact mul_le_mul_of_nonneg_right (h4.trans
          (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _))) (Real.rpow_nonneg hU0.le _)

end HDHC.X1
