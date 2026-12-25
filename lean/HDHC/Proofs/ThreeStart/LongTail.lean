module

public import HDHC.Statements.ThreeStart.LongTail
public import HDHC.Statements.ThreeStart.SeparateMoments
public import HDHC.Proofs.ThreeStart.LongTail.Weights
public import HDHC.Proofs.Compact.CellSamples.AdmissibleMass
public import HDHC.Proofs.Closing.Walk

/-!
# The long-distance tail, d = 3

Target `LongTail.Stmt`; used.

The means of the fields are the sums of the cell samples up to an error with the second moment
`U 𝒢 ‖(l A)⁻¹‖²` (C5, (7.7)). The kernel over `l A B(0,1)`, divided by a power of `2 K U`, is a
regular weight at side `(2 K U)^{M₁} l`, so the second part of `SeparateMoments` applies to the
samples of both solutions.

The statement `SeparateMoments` is a hypothesis.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open T5 in
/-- **T3.10**: `𝔼 (|P F|² + |P J|²) ≤ (2 K U)^c l^{-26/25} 𝒢_U(b)`. -/
theorem LongTail.proof_of (hsep : SeparateMoments.Stmt) : LongTail.Stmt := by
  intro s ρ M₁ a hρ hM₁ ha
  obtain ⟨C₁, -, h₁⟩ := WalkEnv.cellSamples_of_limitVoltage LimitVoltage.proof 3 le_rfl s ρ hρ a 1
    ha one_pos
  obtain ⟨-, h₂⟩ := hsep s 576 (by norm_num)
  obtain ⟨C₂, h₂⟩ := h₂ a 0 ha
  set M : ℝ := max (max C₁ C₂) 0 with hM
  refine ⟨M + 16 * M₁ + 6, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hMM b u₁ u₂ hu A l χ hA hop hl hr hχ y z₀
  have hl0 : 0 < l := by linarith
  have hU0 : 0 < U := by linarith
  set β : ℝ := 2 * K * U with hβ
  have hβ2 : 2 ≤ β := (show (2 : ℝ) ≤ 2 * K by linarith).trans
    (le_mul_of_one_le_right (by linarith) hU)
  have hβ1 : 1 ≤ β := one_le_two.trans hβ2
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have h2Kβ : 2 * K ≤ β := le_mul_of_one_le_right (by linarith) hU
  have hUβ : U ≤ β := le_mul_of_one_le_left hU0.le (by linarith)
  set P : ℝ := β ^ M₁ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hβ1 hM₁
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hAn : opNorm A ≤ P :=
    le_trans (le_add_of_nonneg_right (LocalMin.opNorm_nonneg' _)) hop
  have hAi : opNorm A⁻¹ ≤ P :=
    le_trans (le_add_of_nonneg_left (LocalMin.opNorm_nonneg' _)) hop
  have hL : (l • A).PosDef := hA.smul hl0
  set G : ℝ := meanForm T Km b.1 b.2 / √U with hG
  have hG0 : 0 ≤ G := div_nonneg (meanForm_nonneg hMM.posDef _ _) (Real.sqrt_nonneg _)
  set t : ℝ := l ^ (-(26 / 25) : ℝ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hl0.le _
  set Y : ℝ := β ^ (M + 2 + 16 * M₁) * t * G with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ0.le _) ht0) hG0
  -- the powers of `β`
  have hPpow : ∀ k : ℕ, P ^ k = β ^ (M₁ * k) := fun k => by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
  have hC₁M : C₁ ≤ M := le_trans (le_max_left C₁ C₂) (le_max_left _ 0)
  have hC₂M : C₂ ≤ M := le_trans (le_max_right C₁ C₂) (le_max_left _ 0)
  -- the error of the cell samples
  have herr : ∫⁻ x, ENNReal.ofReal (E.weight (x z₀) ^ a) *
      sampleError E U ρ b u₁ u₂ χ (l • A) y x ∂E.law ≤ ENNReal.ofReal Y := by
    set l' : ℝ := max 1 (l / P) with hl'
    have hl'1 : 1 ≤ l' := le_max_left _ _
    have hl'0 : 0 < l' := zero_lt_one.trans_le hl'1
    have hrad' : HasRadiusGE (l • A) l' := by
      rcases max_cases (1 : ℝ) (l / P) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hl', h]
        exact hr
      · rw [hl', h]
        exact K7.hasRadiusGE_smul hA hP0 hAi
    have h := h₁ n S E K U hK hU hE hm T Km hMM b u₁ u₂ hu (l • A) l' χ y hL hl'1 hrad' hχ z₀
    refine h.trans ?_
    unfold lossFactor
    rw [Real.rpow_one, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      hU0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * K) ^ C₁ * U ≤ β ^ (M + 1) := by
      rw [Real.rpow_add hβ0, Real.rpow_one]
      refine mul_le_mul ?_ hUβ hU0.le (Real.rpow_nonneg hβ0.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hC₁M).trans
        (Real.rpow_le_rpow (by linarith) h2Kβ (le_max_right _ _))
    have h2 : U * G / l' ^ 2 ≤ β ^ (1 + 2 * M₁) * t * G := by
      have h3 : (l' ^ 2)⁻¹ ≤ P ^ 2 * t := by
        have h4 : l / P ≤ l' := le_max_right _ _
        have h5 : (l' ^ 2)⁻¹ ≤ ((l / P) ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos (div_pos hl0 hP0) 2)
            (pow_le_pow_left₀ (div_nonneg hl0.le hP0.le) h4 2)
        have h6 : (l ^ 2)⁻¹ ≤ t := by
          rw [ht, show (l ^ 2)⁻¹ = l ^ (-2 : ℝ) by
            rw [Real.rpow_neg hl0.le, Real.rpow_two]]
          exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
        refine h5.trans ?_
        rw [div_pow, inv_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left h6 (pow_nonneg hP0.le _)
      have h7 : β ^ (1 + 2 * M₁) = β * P ^ 2 := by
        rw [hPpow, Real.rpow_add hβ0, Real.rpow_one]
        congr 2
        push_cast
        ring
      rw [h7, div_eq_mul_inv]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hUβ hG0) h3
        (inv_nonneg.2 (sq_nonneg _)) (mul_nonneg hβ0.le hG0)).trans_eq ?_
      ring
    refine (mul_le_mul h1 h2 (div_nonneg (mul_nonneg hU0.le hG0) (sq_nonneg _))
      (Real.rpow_nonneg hβ0.le _)).trans ?_
    have e : β ^ (M + 1) * β ^ (1 + 2 * M₁) ≤ β ^ (M + 2 + 16 * M₁) := by
      rw [← Real.rpow_add hβ0]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    rw [hY, show β ^ (M + 1) * (β ^ (1 + 2 * M₁) * t * G) =
      β ^ (M + 1) * β ^ (1 + 2 * M₁) * t * G by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ht0) hG0
  -- the samples of one solution
  have hθ := isRegularWeight_long hχ hA hP1 hl hAn hAi hr y z₀
  have hPl : 1 ≤ P * l := one_le_mul_of_one_le_of_one_le hP1 hl
  have hone : ∀ (E' : WalkEnv 3 n S), E'.IsEnvironment s K U → E'.HasAdmissibleMass s U →
      ∀ Km', E'.IsMeanMatrix U T Km' → ∀ p u, E'.IsSolution U p u →
      E'.meanEnergy u ≤ ENNReal.ofReal G →
      ∫⁻ x, E'.nearWeight 0 x ^ a * ENNReal.ofReal (E'.momentError U (T + Km') p u
        (fun w => cellKernel χ (l • A) y (w + z₀)) x) ∂E'.law ≤ ENNReal.ofReal Y := by
    intro E' hE' hm' Km' hM' p u hsol hen
    set θ : (Fin 3 → ℤ) → ℝ := fun w => (P ^ 8)⁻¹ * cellKernel χ (l • A) y (w + z₀) with hθdef
    have hsc : (fun w => cellKernel χ (l • A) y (w + z₀)) = fun w => P ^ 8 * θ w := by
      funext w
      rw [hθdef]
      exact (mul_inv_cancel_left₀ (pow_ne_zero 8 hP0.ne') _).symm
    have hP16 : 0 ≤ (P ^ 8) ^ 2 := sq_nonneg _
    have e : ∀ x, E'.nearWeight 0 x ^ a * ENNReal.ofReal (E'.momentError U (T + Km') p u
          (fun w => cellKernel χ (l • A) y (w + z₀)) x) =
        ENNReal.ofReal ((P ^ 8) ^ 2) *
          (E'.nearWeight 0 x ^ a * ENNReal.ofReal (E'.momentError U (T + Km') p u θ x)) := by
      intro x
      rw [hsc, momentError_const_mul, ENNReal.ofReal_mul hP16]
      ring
    have h := h₂ n S E' K U hK hU hE' hm' T Km' hM' p u hsol (P * l) θ hPl hθ
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h.trans (mul_le_mul_right hen _)) _).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hβ0.le _)
      (Real.rpow_nonneg (mul_nonneg hP0.le hl0.le) _)), ← ENNReal.ofReal_mul hP16]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (P * l) ^ (-(26 / 25) : ℝ) ≤ t :=
      Real.rpow_le_rpow_of_nonpos hl0 (le_mul_of_one_le_left hl0.le hP1) (by norm_num)
    have h2 : β ^ C₂ ≤ β ^ M := Real.rpow_le_rpow_of_exponent_le hβ1 hC₂M
    have h3 : (P ^ 8) ^ 2 * β ^ M ≤ β ^ (M + 2 + 16 * M₁) := by
      have h4 : (P ^ 8) ^ 2 = β ^ (16 * M₁) := by
        rw [← pow_mul, hPpow]
        congr 1
        push_cast
        ring
      rw [h4, ← Real.rpow_add hβ0]
      exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul h2 h1 (Real.rpow_nonneg (mul_nonneg hP0.le hl0.le) _)
        (Real.rpow_nonneg hβ0.le _)) hG0) hP16).trans ?_
    rw [hY, show (P ^ 8) ^ 2 * (β ^ M * t * G) = (P ^ 8) ^ 2 * β ^ M * t * G by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 ht0) hG0
  obtain ⟨hen₁, hen₂⟩ := meanEnergy_le hU hMM hu
  obtain ⟨hEt, hmt⟩ := EnvironmentTranspose.proof 3 n s S E K U hE
  have hs₁ := hone E hE hm Km hMM _ u₁ hu.forward hen₁
  have hs₂ := hone E.transpose hEt (hmt hm) (-Km) (isMeanMatrix_transpose hMM) _ u₂ hu.adjoint
    hen₂
  have hfin := exists_finset_cellKernel hχ hL hr y
  refine (fieldMean_le hE hMM hu ρ χ (l • A) y hfin z₀ ha).trans ?_
  refine (add_le_add (mul_le_mul_right herr 2)
    (mul_le_mul_right (add_le_add hs₁ hs₂) 4)).trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_add hY0 hY0,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two hY0)
      (mul_nonneg (by norm_num) (add_nonneg hY0 hY0))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h16 : (10 : ℝ) ≤ β ^ (4 : ℝ) := by
    have h : (2 : ℝ) ^ (4 : ℕ) ≤ β ^ (4 : ℕ) := pow_le_pow_left₀ zero_le_two hβ2 4
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by norm_num) h
  have e : β ^ (M + 16 * M₁ + 6) * t * G = β ^ (4 : ℝ) * Y := by
    have e1 : β ^ (M + 16 * M₁ + 6) = β ^ (4 : ℝ) * β ^ (M + 2 + 16 * M₁) := by
      rw [← Real.rpow_add hβ0]
      congr 1
      ring
    rw [e1, hY]
    ring
  rw [e]
  calc 2 * Y + 4 * (Y + Y) = 10 * Y := by ring
    _ ≤ β ^ (4 : ℝ) * Y := mul_le_mul_of_nonneg_right h16 hY0

end HDHC
