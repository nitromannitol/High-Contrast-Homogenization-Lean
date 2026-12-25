module

public import HDHC.Statements.Exterior.LastFieldsShort
import HDHC.Proofs.Closing.Means
import HDHC.Proofs.Exterior.LastFields.Means
import HDHC.Proofs.Exterior.LastTime

/-!
# The mean fields at the last lengths, large first eigenvalue

Target `LastFieldsShort.Stmt`:

By `LastTime` all lengths are at most `2 U^{1/2+s₀}`, so (9.3) applies, and `l² ≤ 4 U^{1+2s₀}`
gives `l² R ≤ 4 (2K)^C U^{1-2s₀} ≤ 4 (2K)^C W`. Then C18.3 (`LowerLevelMeans.proof`).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem LastFieldsShort.proof : LastFieldsShort.Stmt := by
  intro d 𝔟 E₀ m₀ m 𝒩 hd h𝔟 hE₀ hm₀ hC hvar ρ hρ c E δ hc hE hδ
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨C1, hC1, htime⟩ := LastTime.proof d 𝔟 E₀ (by omega) hE₀ c E hc hE
  obtain ⟨Cv, hCv, hv⟩ := hvar c E hc hE
  obtain ⟨Cm, hCm, hm⟩ := LowerLevelMeans.proof d 𝔟 E₀ Exterior.bet (1 / 4) m₀ (by omega) h𝔟 hE₀
    hsh hm₀ hC c E hc hE ρ hρ 1 1 δ zero_le_one hδ
  refine ⟨max C1 (Cm + Cv + 3), hC1.trans (le_max_left _ _), ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred hWU h𝒩 hU hM b u₁ u₂ hb hu l χ y hχ hl hl2 f j
  have hd1 : 1 ≤ d := by omega
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hW0 : 0 < W.U := zero_lt_one.trans_le hW.one_le
  have hUC1 : (2 * K) ^ C1 ≤ F.U :=
    (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)).trans hU
  have hsF : F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) ≤
      F.U ^ (1 / 2 + Exterior.sig) := (htime n S V K hn hK hV F hF hUC1 hM).1
  have hl2' : l ≤ 2 * F.U ^ (1 / 2 + Exterior.sig) := hl2.trans (by linarith)
  -- the length is positive
  obtain ⟨hrW, -, -⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hsh hc hE n S V K hn hK hV W hW
  have hl1 : 1 ≤ l :=
    ((Real.one_le_rpow hW.one_le (by norm_num [Exterior.bet, Exterior.eps])).trans hrW).trans hl
  have hl0 : 0 < l := by linarith
  have hdetA : 0 < W.A.det := by
    have hM0 : W.M.PosDef :=
      hW.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 hW0)
    have h1 : IsUnit W.A.det := CompactK1.isUnit_det_psdSqrt hM0
    exact lt_of_le_of_ne (psdSqrt_posSemidef W.M).det_nonneg h1.ne_zero.symm
  have hdet : 0 < (l • W.A).det := by
    rw [det_smul]
    exact mul_pos (pow_pos hl0 _) hdetA
  have hlM : l ≤ (2 * K * F.U) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have h1 : F.U ^ (1 / 2 + Exterior.sig) ≤ F.U := by
      conv_rhs => rw [← Real.rpow_one F.U]
      exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.sig])
    refine hl2'.trans (mul_le_mul h2K h1 (Real.rpow_nonneg hU0.le _) h2K0.le)
  -- (9.3) and C18.3
  have hR : sampleVariance V F W b u₁ u₂ l χ y ≤
      ENNReal.ofReal ((2 * K) ^ Cv * F.U ^ (-(4 * Exterior.sig))) :=
    hv n S V K hn hK hV F W hF hW hred hWU h𝒩 hM b u₁ u₂ hb hu l χ y
      (X1.isKernel_mono (le_max_left _ _) hχ) hl hl2'
  have h18 := (hm n S V K hn hK hV F W hF hW ⟨W, hW, hred, rfl⟩ b u₁ u₂ hb hu l χ y hl hlM
    (X1.isKernel_mono (le_max_right _ _) hχ)).2
  have hlin : ∀ x, kernelMean χ (l • W.A)
      (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y =
        j x - W.Km *ᵥ f x := fun x =>
    X1.kernelMean_flux_sub hd1 hρ hχ.contDiff.continuous hχ.hasCompactSupport hdet F W.Km b
      u₁ u₂ x y
  simp only [hlin] at h18
  -- the numbers
  set X : ℝ := (2 * K) ^ max C1 (Cm + Cv + 3) * F.U ^ δ * (W.U / l ^ 2) with hX
  have hbound : Cm * ((2 * K) ^ Cv * F.U ^ (-(4 * Exterior.sig))) +
      (2 * K) ^ Cm * F.U ^ δ * (W.U / l ^ 2) ≤ X := by
    have hUs : F.U ^ (-(4 * Exterior.sig)) ≤ 4 * (W.U / l ^ 2) := by
      have h1 : l ^ 2 ≤ 4 * F.U ^ (1 + 2 * Exterior.sig) := by
        have h2 : (F.U ^ (1 / 2 + Exterior.sig)) ^ 2 = F.U ^ (1 + 2 * Exterior.sig) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
          congr 1
          push_cast
          ring
        calc l ^ 2 ≤ (2 * F.U ^ (1 / 2 + Exterior.sig)) ^ 2 := pow_le_pow_left₀ hl0.le hl2' 2
          _ = 4 * F.U ^ (1 + 2 * Exterior.sig) := by rw [mul_pow, h2]; norm_num
      have h3 : F.U ^ (-(4 * Exterior.sig)) * F.U ^ (1 + 2 * Exterior.sig) ≤ W.U := by
        rw [hWU, ← Real.rpow_add hU0]
        exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.sig, Exterior.eta])
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hl0 2)]
      calc F.U ^ (-(4 * Exterior.sig)) * l ^ 2
          ≤ F.U ^ (-(4 * Exterior.sig)) * (4 * F.U ^ (1 + 2 * Exterior.sig)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hU0.le _)
        _ = 4 * (F.U ^ (-(4 * Exterior.sig)) * F.U ^ (1 + 2 * Exterior.sig)) := by ring
        _ ≤ 4 * W.U := by linarith
    have hUδ : 1 ≤ F.U ^ δ := Real.one_le_rpow hU1 hδ.le
    have hw : 0 ≤ W.U / l ^ 2 := div_nonneg hW0.le (sq_nonneg _)
    have hCm2 : Cm ≤ (2 * K) ^ Cm := by
      have h1 : Cm ≤ (2 : ℝ) ^ Cm := by
        have h2 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := max Cm 1)
          (le_max_right _ _)
        rcases le_total 1 Cm with h | h
        · rw [max_eq_left h] at h2
          norm_num at h2
          linarith
        · exact h.trans (Real.one_le_rpow one_le_two hCm)
      exact h1.trans (Real.rpow_le_rpow zero_le_two h2K hCm)
    have h4 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have hpow : Cm * (2 * K) ^ Cv * 4 + (2 * K) ^ Cm ≤ (2 * K) ^ (Cm + Cv + 3) := by
      have h1 : Cm * (2 * K) ^ Cv * 4 ≤ (2 * K) ^ (Cm + Cv + 2) := by
        rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCm2 (Real.rpow_nonneg h2K0.le _)) h4
          (by norm_num) (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
      have h2 : (2 * K) ^ Cm ≤ (2 * K) ^ (Cm + Cv + 2) :=
        Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
      have h3 : (2 * K) ^ (Cm + Cv + 3) = (2 * K) ^ (Cm + Cv + 2) * (2 * K) := by
        rw [show Cm + Cv + 3 = Cm + Cv + 2 + 1 by ring, Real.rpow_add h2K0 _ 1, Real.rpow_one]
      rw [h3]
      nlinarith [Real.rpow_nonneg h2K0.le (Cm + Cv + 2)]
    have h5 : Cm * ((2 * K) ^ Cv * F.U ^ (-(4 * Exterior.sig))) ≤
        Cm * (2 * K) ^ Cv * 4 * (F.U ^ δ * (W.U / l ^ 2)) := by
      have h6 : F.U ^ (-(4 * Exterior.sig)) ≤ 4 * (F.U ^ δ * (W.U / l ^ 2)) :=
        hUs.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw hUδ) (by norm_num))
      have h7 := mul_le_mul_of_nonneg_left h6
        (mul_nonneg hCm (Real.rpow_nonneg h2K0.le Cv))
      rw [← mul_assoc]
      refine h7.trans_eq ?_
      ring
    calc _ ≤ Cm * (2 * K) ^ Cv * 4 * (F.U ^ δ * (W.U / l ^ 2)) +
          (2 * K) ^ Cm * (F.U ^ δ * (W.U / l ^ 2)) := by
          rw [mul_assoc ((2 * K) ^ Cm)]
          exact add_le_add h5 le_rfl
      _ = (Cm * (2 * K) ^ Cv * 4 + (2 * K) ^ Cm) * (F.U ^ δ * (W.U / l ^ 2)) := by ring
      _ ≤ (2 * K) ^ (Cm + Cv + 3) * (F.U ^ δ * (W.U / l ^ 2)) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.rpow_nonneg hU0.le _) hw)
      _ ≤ X := by
          rw [hX, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _))
            (Real.rpow_nonneg hU0.le _)) hw
  have h19 : ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ f x) +
      ENNReal.ofReal (W.U / F.U) *
        meanNormSq V (fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ f x)) ≤ ENNReal.ofReal X := by
    refine h18.trans ((add_le_add (mul_le_mul_right hR _) le_rfl).trans ?_)
    have h0 : 0 ≤ (2 * K) ^ Cv * F.U ^ (-(4 * Exterior.sig)) :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    have h1 : 0 ≤ (2 * K) ^ Cm * F.U ^ δ :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
    rw [lossFactor, ← ENNReal.ofReal_mul hCm, ← ENNReal.ofReal_mul h1,
      ← ENNReal.ofReal_add (mul_nonneg hCm h0)
        (mul_nonneg h1 (div_nonneg hW0.le (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal hbound
  have hfm : Measurable fun x => vecNormSq (W.A *ᵥ f x) :=
    X1.measurable_sq_mean_grad W.A hχ.contDiff.continuous (l • W.A) y b.1
      (u := fun x => u₁ x + u₂ x)
      fun z => (hu.forward.measurable_volt z).add (hu.adjoint.measurable_volt z)
  have hform := (X1.level_comparison d 𝔟 c (by omega) hc (le_trans (by norm_num) h𝔟) n S V K hn
    hK hV F W hF hW hred).1
  obtain ⟨h1, h2, -⟩ := X1.split_bounds hF hW (le_trans (by norm_num) h𝔟) hform f j hfm h19
  have hL : 0 ≤ (2 * K) ^ max C1 (Cm + Cv + 3) * F.U ^ δ :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
  refine ⟨h1.trans_eq ?_, h2.trans_eq ?_⟩
  · rw [lossFactor, ← ENNReal.ofReal_mul hU0.le, ← ENNReal.ofReal_mul hL, hX]
    congr 1
    ring
  · rw [lossFactor, ← ENNReal.ofReal_mul (div_nonneg hU0.le hW0.le), ← ENNReal.ofReal_mul hL, hX]
    congr 1
    field_simp

end HDHC
