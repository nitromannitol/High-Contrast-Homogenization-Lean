module

public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Exterior.BandPrice.Random
public import HDHC.Proofs.Three.WideBandPrice.Fields

/-!
# Moments of the field of the bands for an arbitrary load

Helper of `WideBandPrice.Stmt`. The derivatives of the two means of `Z` in the coordinates of `l
A_U` have the mean square `S_U / l` per unit energy (AC18f) and a moment of order larger than two
that is a power of `2KU` (C21). The same holds, with any weight of a cell, for the size of the band.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H14

open X8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The norms of the matrices of a band. -/
theorem band_norms {S : Type} {F : Level d n S} {K Cm M l : ℝ} (hK : 1 < K) (hU : 1 ≤ F.U)
    (hCm : 0 ≤ Cm) (hMF : MatBounds Cm K F) (hl : 1 ≤ l) (hlM : l ≤ (2 * K * F.U) ^ M) :
    opNorm (l • F.A) ≤ (2 * K * F.U) ^ (|M| + Cm + 3) ∧
    ∀ i : Fin 2, opNorm (bandMat F.A l i) + opNorm (bandMat F.A l i)⁻¹ ≤
      (2 * K * F.U) ^ (|M| + Cm + 3) := by
  have hU0 : 0 < F.U := by linarith
  have hl0 : 0 < l := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set Z : ℝ := 2 * K * F.U with hZ
  have hZ2 : 2 ≤ Z := by rw [hZ]; nlinarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have h2KZ : 2 * K ≤ Z := le_mul_of_one_le_right h2K0.le hU
  have hUZ : F.U ≤ Z := le_mul_of_one_le_left hU0.le h2K
  have hZpow : ∀ a b : ℝ, a ≤ b → Z ^ a ≤ Z ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hZ1 h
  have hAW : opNorm F.A ≤ Z ^ (Cm + 1) := by
    refine hMF.A_le.trans ?_
    rw [Real.rpow_add hZ0 Cm 1, Real.rpow_one]
    refine mul_le_mul (Real.rpow_le_rpow h2K0.le h2KZ hCm) ?_ (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hZ0.le _)
    refine le_trans ?_ hUZ
    refine Real.sqrt_le_iff.2 ⟨hU0.le, ?_⟩
    nlinarith
  have hAWi : opNorm F.A⁻¹ ≤ Z ^ Cm := hMF.inv_le.trans (Real.rpow_le_rpow h2K0.le h2KZ hCm)
  have hlZ : l ≤ Z ^ |M| := hlM.trans (Real.rpow_le_rpow_of_exponent_le hZ1 (le_abs_self M))
  have hM0 := abs_nonneg M
  refine ⟨?_, ?_⟩
  · rw [CompactK1.opNorm_smul_of_nonneg hl0.le]
    refine (mul_le_mul hlZ hAW (norm_nonneg _) (Real.rpow_nonneg hZ0.le _)).trans ?_
    rw [← Real.rpow_add hZ0]
    exact hZpow _ _ (by linarith)
  have key : ∀ s : ℝ, 1 ≤ s → s ≤ 2 →
      opNorm ((s * l) • F.A) + opNorm ((s * l) • F.A)⁻¹ ≤ Z ^ (|M| + Cm + 3) := by
    intro s hs1 hs2
    have hsl : 0 < s * l := mul_pos (by linarith) hl0
    have hsl1 : 1 ≤ s * l := one_le_mul_of_one_le_of_one_le hs1 hl
    have hinv : ((s * l) • F.A)⁻¹ = (s * l)⁻¹ • F.A⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsl.ne', one_smul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMF.posDef.det_pos.ne')]
    have h1 : opNorm ((s * l) • F.A) ≤ Z ^ (|M| + Cm + 2) := by
      rw [CompactK1.opNorm_smul_of_nonneg hsl.le]
      have h2 : s * l ≤ Z ^ (|M| + 1) := by
        rw [Real.rpow_add hZ0 |M| 1, Real.rpow_one, mul_comm (Z ^ |M|)]
        exact mul_le_mul (hs2.trans hZ2) hlZ hl0.le hZ0.le
      refine (mul_le_mul h2 hAW (norm_nonneg _) (Real.rpow_nonneg hZ0.le _)).trans ?_
      rw [← Real.rpow_add hZ0]
      exact hZpow _ _ (by linarith)
    have h3 : opNorm ((s * l) • F.A)⁻¹ ≤ Z ^ (|M| + Cm + 2) := by
      rw [hinv, CompactK1.opNorm_smul_of_nonneg (inv_nonneg.2 hsl.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hsl1)).trans
        (hAWi.trans (hZpow _ _ (by linarith)))
    have h4 : Z ^ (|M| + Cm + 2) * 2 ≤ Z ^ (|M| + Cm + 3) := by
      have e : |M| + Cm + 3 = (|M| + Cm + 2) + 1 := by ring
      rw [e, Real.rpow_add hZ0 (|M| + Cm + 2) 1, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hZ2 (Real.rpow_nonneg hZ0.le _)
    linarith
  intro i
  fin_cases i
  · have h := key 1 le_rfl one_le_two
    rw [one_mul] at h
    exact h
  · exact key 2 one_le_two le_rfl

/-- **The derivatives at points**, for any load. -/
theorem exists_pointMoments (hlw : LongWaves.Stmt) {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β : ℝ}
    {m₀ : ℕ} (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hsh : IsShape β (1 / 2)) (hm₀ : 2 ≤ m₀) (hC : CompactBound d 𝔟 E₀ β (1 / 2) m₀)
    {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) {c E : ℝ} (hc : 1 ≤ c)
    (hE : E₀ (1 / 2) c ≤ E) (H : ℕ) (M δ Cm : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ) (hCm : 0 ≤ Cm) :
    ∃ C₂ p Ch : ℝ, 0 ≤ C₂ ∧ 1 < p ∧ 0 ≤ Ch ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → MatBounds Cm K F →
    ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (l : ℝ),
      F.radius β (1 / 2) E K ≤ l → 1 ≤ l → l ≤ (2 * K * F.U) ^ M →
      ∀ i : Fin 2, ∀ k ≤ H, ∀ (j : Fin k → Fin d) (y : Vec d),
        ∫⁻ o, ‖coordDeriv (l • F.A) j (kernelMean χ (bandMat F.A l i) (pairField F ρ b u₁ u₂ o)) y‖ₑ
            ^ 2 ∂V.law ≤
          lossFactor K F.U C₂ δ * ENNReal.ofReal
            (F.radius β (1 / 2) E K / l * F.form b) ∧
        ∫⁻ o, (‖coordDeriv (l • F.A) j (kernelMean χ (bandMat F.A l i)
              (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2) ^ p ∂V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ Ch) * ENNReal.ofReal (F.form b) ^ p := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₂, hC₂, hsec⟩ := exists_fieldSecond hlw hd h𝔟 hE₀ hsh hm₀ hC hρ hχ hc hE H
    M δ hM hδ
  set M₁ : ℝ := |M| + Cm + 3 with hM₁
  have hM₁0 : 0 ≤ M₁ := by positivity
  obtain ⟨p, Ch, hp, hCh, hhigh⟩ :=
    exists_fieldHigh (𝔟 := 𝔟) hd hρ hχ hc H M₁ Cm hM₁0 hCm
  refine ⟨C₂, p, Ch, hC₂, hp, hCh, ?_⟩
  intro n S _ _ V K hn hK hV F hF hMF b u₁ u₂ hu l hSl hl hlM i k hk j y
  have := hV.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hl0 : 0 < l := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hMi : (bandMat F.A l i).PosDef := posDef_bandMat hMF.posDef hl0 i
  have hf0 : 0 ≤ F.form b :=
    div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  set t : ℝ := √(F.form b) with ht
  have ht2 : t ^ 2 = F.form b := Real.sq_sqrt hf0
  rcases hf0.eq_or_lt with h0 | h0
  · -- no energy: the field vanishes
    have hb := eq_zero_of_form_eq_zero hd hc hn hK hV hF h0.symm
    subst hb
    have hz : ∀ᵐ o ∂V.law, ‖coordDeriv (l • F.A) j
        (kernelMean χ (bandMat F.A l i) (pairField F ρ 0 u₁ u₂ o)) y‖ₑ ^ 2 = 0 := by
      filter_upwards [pairField_zero hd hc hn hK hV hF hu ρ] with o ho
      have e2 : kernelMean χ (bandMat F.A l i) (pairField F ρ 0 u₁ u₂ o) =
          fun _ => (0 : ℝ) • (0 : Vec d × Vec d) := by
        funext x
        rw [ho]
        simp [kernelMean]
      rw [e2, coordDeriv_smul_fun _ _ _ contDiff_const, zero_smul, enorm_zero,
        zero_pow two_ne_zero]
    constructor
    · rw [lintegral_congr_ae (g := fun _ => 0) hz, lintegral_zero]
      exact zero_le
    · rw [lintegral_congr_ae (g := fun _ => 0) (by
        filter_upwards [hz] with o ho
        rw [ho, ENNReal.zero_rpow_of_pos hp0]), lintegral_zero]
      exact zero_le
  have ht0 : 0 < t := Real.sqrt_pos.2 h0
  set b₀ : BlockVec d := t⁻¹ • b with hb₀
  have hform : F.form b₀ = 1 := by
    have h1 : F.form b₀ = t⁻¹ ^ 2 * F.form b := by
      rw [hb₀, Level.form, Level.form, Prod.smul_fst, Prod.smul_snd, meanForm_smul,
        mul_div_assoc]
    rw [h1, ← ht2, inv_pow, inv_mul_cancel₀ (pow_pos ht0 2).ne']
  have hu₀ : IsMinimizer V F b₀ (t⁻¹ • u₁) (t⁻¹ • u₂) := X6.isMinimizer_smul hu _
  set v₁ := t⁻¹ • u₁ with hv₁
  set v₂ := t⁻¹ • u₂ with hv₂
  have hsc : ∀ o, coordDeriv (l • F.A) j
        (kernelMean χ (bandMat F.A l i) (pairField F ρ b u₁ u₂ o)) y =
      t • coordDeriv (l • F.A) j
        (kernelMean χ (bandMat F.A l i) (pairField F ρ b₀ v₁ v₂ o)) y := by
    intro o
    have e : pairField F ρ b u₁ u₂ o = fun x => t • pairField F ρ b₀ v₁ v₂ o x := by
      funext x
      rw [← pairField_smul, hb₀, hv₁, hv₂, smul_inv_smul₀ ht0.ne', smul_inv_smul₀ ht0.ne',
        smul_inv_smul₀ ht0.ne']
    rw [e, kernelMean_smul_field,
      coordDeriv_smul_fun _ _ _ (contDiff_meanPair hd1 hρ hχ hMi o)]
  have hsq : ∀ o, ‖coordDeriv (l • F.A) j
        (kernelMean χ (bandMat F.A l i) (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 =
      ENNReal.ofReal (F.form b) * ‖coordDeriv (l • F.A) j
        (kernelMean χ (bandMat F.A l i) (pairField F ρ b₀ v₁ v₂ o)) y‖ₑ ^ 2 := by
    intro o
    rw [hsc, enorm_smul, mul_pow, Real.enorm_of_nonneg ht0.le, ← ENNReal.ofReal_pow ht0.le, ht2]
  constructor
  · simp only [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul' hf0, ← mul_assoc,
      mul_comm (ENNReal.ofReal (F.form b))]
    refine mul_le_mul_left ?_ _
    have hbm : bandMat F.A l i = ((if i = 0 then 1 else 2) * l) • F.A := by
      fin_cases i
      · simp [bandMat]
      · simp [bandMat]
    rw [hbm]
    exact hsec n S V K hn hK hV F hF b₀ v₁ v₂ hform hu₀ l hSl hl0 hlM _
      (by split_ifs <;> simp) k hk j y
  · simp only [hsq, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      mul_comm]
    refine mul_le_mul_left ?_ _
    -- the norms of the two matrices
    obtain ⟨hΛ, hM'⟩ := band_norms hK hU hCm hMF hl hlM
    have hM'i := hM' i
    exact hhigh n S V K hn hK hV F hF hMF b₀ v₁ v₂ hform hu₀ _ _ hMi hM'i hΛ k hk j y

/-- `S_U / l` times the energy. -/
@[expose] noncomputable def bandQ (F : Level d n S) (β E K l : ℝ) (b : BlockVec d) : ℝ :=
  F.radius β (1 / 2) E K / l * F.form b

/-- A mean square with a weight, by a mean square, a higher moment and a moment of the weight. -/
theorem weighted_bound {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {Hw X : Ω → ℝ≥0∞}
    (hHm : Measurable Hw) (hX : Measurable X) {p q : ℝ} (hpq : p.HolderConjugate q)
    {w U K δ C₂ Ch m' A M f : ℝ} {Nw : ℕ} (hK : 1 < K) (hU : 1 ≤ U) (hδ : 0 < δ)
    (hC₂ : 0 ≤ C₂) (hCh : 0 ≤ Ch) (hm' : 0 ≤ m') (hA : 0 ≤ A) (hf : 0 ≤ f)
    (h1 : ∫⁻ o, X o ∂Q ≤ lossFactor K U C₂ δ * ENNReal.ofReal A)
    (h2 : ∫⁻ o, X o ^ p ∂Q ≤ ENNReal.ofReal ((2 * K * U) ^ Ch) * ENNReal.ofReal f ^ p)
    (h3 : ∫⁻ o, ((Hw o ^ w) ^ (Nw + 1)) ^ q ∂Q ≤ ENNReal.ofReal ((2 * K) ^ m'))
    (hM : 0 ≤ M) (hQ : (2 * K * U) ^ (-(2 * M)) * f ≤ A) (hNw : Ch + 2 * M ≤ δ * Nw) :
    ∫⁻ o, Hw o ^ w * X o ∂Q ≤
      lossFactor K U (C₂ + Ch + 2 * M + m' + 2) (2 * δ) * ENNReal.ofReal A := by
  have hp : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hZ0 : 0 < 2 * K * U := mul_pos h2K0 hU0
  have hZ1 : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2Kpow : ∀ x y : ℝ, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  set τ : ℝ≥0∞ := ENNReal.ofReal (U ^ δ) with hτ
  have hτ0 : τ ≠ 0 := by
    rw [hτ, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hU0 _
  have hUδ : 1 ≤ U ^ δ := Real.one_le_rpow hU hδ.le
  have hUδ0 : 0 ≤ U ^ δ := Real.rpow_nonneg hU0.le _
  have h4 : (∫⁻ o, ((Hw o ^ w) ^ (Nw + 1)) ^ q ∂Q) ^ (1 / q) ≤ ENNReal.ofReal ((2 * K) ^ m') := by
    refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2K0.le _) (by positivity),
      ← Real.rpow_mul h2K0.le]
    refine ENNReal.ofReal_le_ofReal (h2Kpow _ _ ?_)
    rw [mul_one_div]
    exact div_le_self hm' hq1.le
  have h5 : (∫⁻ o, X o ^ p ∂Q) ^ (1 / p) ≤ ENNReal.ofReal ((2 * K * U) ^ Ch * f) := by
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hZ0.le _) (by positivity),
      ← Real.rpow_mul hZ0.le, ENNReal.ofReal_mul (Real.rpow_nonneg hZ0.le _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hZ1 ?_)) _
    rw [mul_one_div]
    exact div_le_self hCh hp.le
  -- the large values of the weight are paid by the gain `U^{-δ N}`
  have h6 : τ⁻¹ ^ Nw = ENNReal.ofReal (U ^ (-(δ * Nw))) := by
    rw [hτ, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hU0 _),
      ← ENNReal.ofReal_pow (inv_nonneg.2 (Real.rpow_nonneg hU0.le _)),
      ← Real.rpow_neg hU0.le, ← Real.rpow_natCast (U ^ (-δ)), ← Real.rpow_mul hU0.le,
      neg_mul]
  have h7 : U ^ (-(δ * Nw)) * ((2 * K * U) ^ Ch * f * (2 * K) ^ m') ≤
      (2 * K) ^ (Ch + 2 * M + m') * A := by
    have h9 : U ^ (-(δ * Nw)) * U ^ Ch ≤ U ^ (-(2 * M)) := by
      rw [← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    have h10 : U ^ (-(2 * M)) * f ≤ (2 * K) ^ (2 * M) * A := by
      have e : U ^ (-(2 * M)) = (2 * K) ^ (2 * M) * (2 * K * U) ^ (-(2 * M)) := by
        rw [Real.mul_rpow h2K0.le hU0.le, ← mul_assoc, ← Real.rpow_add h2K0, add_neg_cancel,
          Real.rpow_zero, one_mul]
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg h2K0.le _)
    have e2 : U ^ (-(δ * Nw)) * ((2 * K * U) ^ Ch * f * (2 * K) ^ m') =
        (2 * K) ^ (Ch + m') * ((U ^ (-(δ * Nw)) * U ^ Ch) * f) := by
      rw [Real.mul_rpow h2K0.le hU0.le, Real.rpow_add h2K0]
      ring
    have e3 : (2 * K) ^ (Ch + 2 * M + m') * A = (2 * K) ^ (Ch + m') * ((2 * K) ^ (2 * M) * A) := by
      rw [← mul_assoc, ← Real.rpow_add h2K0]
      congr 2
      ring
    rw [e2, e3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2K0.le _)
    exact (mul_le_mul_of_nonneg_right h9 hf).trans h10
  have hK2 : 0 ≤ (2 * K) ^ (Ch + 2 * M + m') := Real.rpow_nonneg h2K0.le _
  have hK3 : 0 ≤ (2 * K) ^ C₂ := Real.rpow_nonneg h2K0.le _
  have hreal : U ^ δ * ((2 * K) ^ C₂ * U ^ δ * A) + (2 * K) ^ (Ch + 2 * M + m') * A ≤
      (2 * K) ^ (C₂ + Ch + 2 * M + m' + 2) * U ^ (2 * δ) * A := by
    have h2δ : U ^ (2 * δ) = U ^ δ * U ^ δ := by rw [two_mul, Real.rpow_add hU0]
    have hsum : (2 * K) ^ C₂ + (2 * K) ^ (Ch + 2 * M + m') ≤
        (2 * K) ^ (C₂ + Ch + 2 * M + m' + 2) := by
      have h10 : (2 * K) ^ C₂ ≤ (2 * K) ^ (C₂ + Ch + 2 * M + m') := h2Kpow _ _ (by linarith)
      have h11 : (2 * K) ^ (Ch + 2 * M + m') ≤ (2 * K) ^ (C₂ + Ch + 2 * M + m') :=
        h2Kpow _ _ (by linarith)
      have h12 : 2 ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      refine (add_le_add h10 h11).trans ?_
      rw [← two_mul, Real.rpow_add h2K0 (C₂ + Ch + 2 * M + m') 2,
        mul_comm ((2 * K) ^ (C₂ + Ch + 2 * M + m'))]
      exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg h2K0.le _)
    have h13 : (2 * K) ^ (Ch + 2 * M + m') * A ≤
        (2 * K) ^ (Ch + 2 * M + m') * (U ^ δ * U ^ δ) * A :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK2
        (one_le_mul_of_one_le_of_one_le hUδ hUδ)) hA
    have h14 := mul_le_mul_of_nonneg_right hsum (mul_nonneg (mul_nonneg hUδ0 hUδ0) hA)
    rw [h2δ]
    linear_combination h13 + h14
  refine (lintegral_weight_mul_le hHm hX hpq hτ0 ENNReal.ofReal_ne_top Nw).trans ?_
  refine (add_le_add (mul_le_mul_right h1 τ)
    (mul_le_mul_right (mul_le_mul' h5 h4) _)).trans ?_
  unfold lossFactor
  rw [h6, hτ, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hZ0.le _) hf),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hU0.le _), ← ENNReal.ofReal_mul (mul_nonneg hK3 hUδ0),
    ← ENNReal.ofReal_mul hUδ0,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))]
  refine (add_le_add_right (ENNReal.ofReal_le_ofReal h7) _).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hUδ0 (mul_nonneg (mul_nonneg hK3 hUδ0) hA))
    (mul_nonneg hK2 hA)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The size of the band**, for any load: its mean square, its moment of order `2p`, and its mean
square with the weight of any cell. -/
theorem exists_sizeMoments (hlw : LongWaves.Stmt) {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β : ℝ}
    {m₀ : ℕ} (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hsh : IsShape β (1 / 2)) (hm₀ : 2 ≤ m₀) (hC : CompactBound d 𝔟 E₀ β (1 / 2) m₀)
    {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) {c E : ℝ} (hc : 1 ≤ c)
    (hE : E₀ (1 / 2) c ≤ E) (N : ℕ) (M δ Cm w : ℝ) (hM1 : 1 ≤ M) (hδ : 0 < δ) (hCm : 0 ≤ Cm)
    (hw : 1 ≤ w) : ∃ Cs p Ch : ℝ, 0 ≤ Cs ∧ 1 < p ∧ 0 ≤ Ch ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → MatBounds Cm K F →
    ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (l : ℝ),
      F.radius β (1 / 2) E K ≤ l → 1 ≤ l → l ≤ (2 * K * F.U) ^ M →
      HasRadiusGE (l • F.A) 1 → 1 ≤ F.radius β (1 / 2) E K → ∀ a : Vec d,
        Measurable (fun o => cellSize χ (l • F.A) (bandMat F.A l) N (pairField F ρ b u₁ u₂ o) a) ∧
        ∫⁻ o, cellSize χ (l • F.A) (bandMat F.A l) N (pairField F ρ b u₁ u₂ o) a ^ 2 ∂V.law ≤
          lossFactor K F.U Cs (2 * δ) * ENNReal.ofReal (bandQ F β E K l b) ∧
        ∫⁻ o, (cellSize χ (l • F.A) (bandMat F.A l) N (pairField F ρ b u₁ u₂ o) a ^ 2) ^ p
            ∂V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ Ch) * ENNReal.ofReal (F.form b) ^ p ∧
        ∀ z : Fin d → ℤ, ∫⁻ o, ENNReal.ofReal (V.weight (o z)) ^ w *
            cellSize χ (l • F.A) (bandMat F.A l) N (pairField F ρ b u₁ u₂ o) a ^ 2 ∂V.law ≤
          lossFactor K F.U Cs (2 * δ) * ENNReal.ofReal (bandQ F β E K l b) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₂, p, Ch, hC₂, hp, hCh, hpt⟩ :=
    exists_pointMoments hlw hd h𝔟 hE₀ hsh hm₀ hC hρ hχ hc hE (N + d) M δ Cm hM1 hδ hCm
  obtain ⟨Cq, hCq, hsize⟩ := exists_cellSize_sq_le d N
  have hp0 : 0 < p := by linarith
  set q : ℝ := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  set Nw : ℕ := ⌈(Ch + 2 * M) / δ⌉₊ with hNw
  have hNw' : Ch + 2 * M ≤ δ * Nw := by
    have h := Nat.le_ceil ((Ch + 2 * M) / δ)
    rw [← hNw, div_le_iff₀ hδ] at h
    linarith
  set e : ℝ := w * (Nw + 1) * q with he
  have he1 : 1 ≤ e := by
    have h1 : (1 : ℝ) ≤ Nw + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hw h1) hq1.le
  set m' : ℝ := max (𝔟.moment e) 0 with hm'
  have hm'0 : 0 ≤ m' := le_max_right _ _
  set C₃ : ℝ := C₂ + Ch + 2 * M + m' + 2 with hC₃
  set Cs : ℝ := Cq + Ch + C₃ with hCs
  have hM0 : 0 ≤ M := by linarith
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨Cs, p, p * Cq + Ch, hCs0, hp, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF hMF b u₁ u₂ hu l hSl hl hlM hrad hSF a
  have := hV.isProbabilityMeasure
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hl0 : 0 < l := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hf0 : 0 ≤ F.form b :=
    div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  have hQ0 : 0 ≤ bandQ F β E K l b :=
    mul_nonneg (div_nonneg (zero_le_one.trans hSF) hl0.le) hf0
  have hM : ∀ i, (bandMat F.A l i).PosDef := posDef_bandMat hMF.posDef hl0
  have hL : (l • F.A).PosDef := hMF.posDef.smul hl0
  have hs : ∀ i o, ContDiff ℝ ∞ (kernelMean χ (bandMat F.A l i) (pairField F ρ b u₁ u₂ o)) :=
    fun i o => contDiff_meanPair hd1 hρ hχ (hM i) o
  have hm : ∀ i y, Measurable fun o =>
      kernelMean χ (bandMat F.A l i) (pairField F ρ b u₁ u₂ o) y :=
    fun i y => measurable_meanField hF hρ hχ hu _ y
  have hD : ∀ i, ∀ k ≤ N + d, ∀ (j : Fin k → Fin d) (y : Vec d), Measurable fun o =>
      ‖coordDeriv (l • F.A) j (kernelMean χ (bandMat F.A l i)
        (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 := fun i k _ j y =>
    (measurable_coordDeriv _ (hs i) (hm i) j y).enorm.pow_const 2
  have hYm := measurable_cellSize (χ := χ) hχ (l • F.A) (bandMat F.A l) N
    (Z := pairField F ρ b u₁ u₂) hs hm a
  have hpt' := hpt n S V K hn hK hV F hF hMF b u₁ u₂ hu l hSl hl hlM
  -- from a weighted bound at points to the size
  have main : ∀ (Wt : Sample d S → ℝ≥0∞), Measurable Wt → ∀ T : ℝ≥0∞,
      (∀ i, ∀ k ≤ N + d, ∀ (j : Fin k → Fin d) (y : Vec d),
        ∫⁻ o, Wt o * ‖coordDeriv (l • F.A) j (kernelMean χ (bandMat F.A l i)
          (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 ∂V.law ≤ T) →
      ∫⁻ o, Wt o * cellSize χ (l • F.A) (bandMat F.A l) N (pairField F ρ b u₁ u₂ o) a ^ 2
          ∂V.law ≤ ENNReal.ofReal Cq * T := fun Wt hWt T hT =>
    hsize hχ hM hs hm hL hrad hWt hT a
  have hA : ∀ i, ∀ k ≤ N + d, ∀ (j : Fin k → Fin d) (y : Vec d),
      ∫⁻ o, ‖coordDeriv (l • F.A) j (kernelMean χ (bandMat F.A l i)
        (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 ∂V.law ≤
          lossFactor K F.U C₂ δ * ENNReal.ofReal (bandQ F β E K l b) := fun i k hk j y =>
    (hpt' i k hk j y).1
  refine ⟨hYm, ?_, ?_, ?_⟩
  · have h := main (fun _ => 1) measurable_const
      (lossFactor K F.U C₂ δ * ENNReal.ofReal (bandQ F β E K l b)) fun i k hk j y => by
        simp only [one_mul]
        exact hA i k hk j y
    simp only [one_mul] at h
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (const_mul_loss_le hK hU hCq le_rfl
      (by rw [hCs, hC₃]; linarith) (by linarith)) _
  · set R : ℝ≥0∞ := (ENNReal.ofReal ((2 * K * F.U) ^ Ch) *
      ENNReal.ofReal (F.form b) ^ p) ^ (1 / p) with hR
    have h := lintegral_rpow_le_of_weighted (Q := V.law) hYm hpq (C := ENNReal.ofReal Cq * R)
      fun Wt hWt => by
        refine (main Wt hWt ((∫⁻ o, Wt o ^ q ∂V.law) ^ (1 / q) * R) fun i k hk j y => ?_).trans
          (le_of_eq (by ring))
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq V.law hpq.symm hWt.aemeasurable
          (hD i k hk j y).aemeasurable).trans ?_
        refine mul_le_mul_right ?_ _
        exact ENNReal.rpow_le_rpow (hpt' i k hk j y).2 (by positivity)
    refine h.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hR, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hZ2 : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right h2K0.le hU
    have hZ0 : 0 < 2 * K * F.U := mul_pos h2K0 hU0
    rw [ENNReal.ofReal_rpow_of_nonneg hCq hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hCq _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_add hZ0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hZ0.le _)
    have h1 : Cq ≤ (2 * K * F.U) ^ Cq :=
      (X6.le_two_mul_rpow hK.le hCq).trans (Real.rpow_le_rpow h2K0.le hZ2 hCq)
    refine (Real.rpow_le_rpow hCq h1 hp0.le).trans_eq ?_
    rw [← Real.rpow_mul hZ0.le, mul_comm Cq]
  · intro z
    have hHm : Measurable fun o : Sample d S => ENNReal.ofReal (V.weight (o z)) :=
      (hV.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal
    have hZ1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
    have hZ0 : 0 < 2 * K * F.U := by linarith
    have hQ2 : (2 * K * F.U) ^ (-(2 * M)) * F.form b ≤ bandQ F β E K l b := by
      refine mul_le_mul_of_nonneg_right ?_ hf0
      have h2 : l ≤ (2 * K * F.U) ^ (2 * M) :=
        hlM.trans (Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith))
      rw [Real.rpow_neg hZ0.le, ← one_div]
      exact div_le_div₀ (zero_le_one.trans hSF) hSF hl0 h2
    have h3 : (∫⁻ o, ((ENNReal.ofReal (V.weight (o z)) ^ w) ^ (Nw + 1)) ^ q ∂V.law) ≤
        ENNReal.ofReal ((2 * K) ^ m') := by
      have e1 : ∀ᵐ o ∂V.law, ((ENNReal.ofReal (V.weight (o z)) ^ w) ^ (Nw + 1)) ^ q =
          ENNReal.ofReal (V.weight (o z) ^ e) := by
        filter_upwards [hV.one_le_weight] with o ho
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg (by linarith [ho z]) (by positivity), he]
        congr 2
        push_cast
        ring
      rw [lintegral_congr_ae e1]
      exact (X6.lintegral_weight_le hV z he1).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)))
    have key : ∀ i, ∀ k ≤ N + d, ∀ (j : Fin k → Fin d) (y : Vec d),
        ∫⁻ o, ENNReal.ofReal (V.weight (o z)) ^ w * ‖coordDeriv (l • F.A) j
          (kernelMean χ (bandMat F.A l i) (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 ∂V.law ≤
          lossFactor K F.U C₃ (2 * δ) * ENNReal.ofReal (bandQ F β E K l b) := by
      intro i k hk j y
      exact weighted_bound hHm (hD i k hk j y) hpq hK hU hδ hC₂ hCh hm'0 hQ0 hf0
        (hA i k hk j y) (hpt' i k hk j y).2 h3 hM0 hQ2 hNw'
    have h := main (fun o => ENNReal.ofReal (V.weight (o z)) ^ w) (hHm.pow_const w) _ key
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (const_mul_loss_le hK hU hCq le_rfl
      (by rw [hCs]; linarith) le_rfl) _

end HDHC.H14
