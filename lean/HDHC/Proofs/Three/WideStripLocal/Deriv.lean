module

public import HDHC.Proofs.Exterior.StripLocal.Deriv
public import HDHC.Proofs.Three.WideStripLocal.Load
public import HDHC.Proofs.Three.WideStripLocal.Second

/-!
# The derivatives of the flat load in the coordinates of a lower level

Helper of `WideStripLocal.Stmt`: the hypothesis of `FaceLoads` for `b' = -ξ (PF, PJ)`. The mean
price of the derivatives is at most a loss, by the bounds at the level itself, and the higher
moments are polynomial.

`load_deriv_high` is that of `Proofs/Exterior/StripLocal/Deriv.lean`, the proof for `d ≥ 4`, for the
wider strip.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H13

open TrialLoad HDHC.MeanPotential
open HDHC.X7 (form_le_sq loadConst loadConst_nonneg le_rpow_self)

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}

/-- The mean price of a derivative of the flat load. -/
theorem load_deriv_mean {F : Level d n S} (hF : IsLevel V c F) {K a Clf δ' Λ w XF : ℝ}
    {h : ℕ} (hd1 : 1 ≤ d) (hK : 1 < K) (ha : 0 ≤ a) (hΛ0 : 0 < Λ) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {L : Mat d} (hL : L.PosDef) {z₀ : Fin d → ℤ} {l : ℕ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsWideStrip z₀ l w M ξ) (hw0 : 0 < w) (A' : Mat d) (hA'w : opNorm A' ≤ w)
    (haL : opNorm (L⁻¹ * A') ≤ (2 * K) ^ a)
    {FF JJ : Sample d S → Vec d → Vec d} (hu1F : ∀ x, LocallyIntegrable (FF x))
    (hu1J : ∀ x, LocallyIntegrable (JJ x)) (huF : Measurable (Function.uncurry FF))
    (huJ : Measurable (Function.uncurry JJ))
    (hLF : ∀ i ≤ h, ∀ (l' : Fin i → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l' χ v
      TopBounds V F ((2 * K) ^ Clf * F.U ^ δ') (fun x => kernelMean ψ L (FF x) y)
        (fun x => kernelMean ψ L (JJ x) y))
    {k : ℕ} (hk : k ≤ h) (j : Fin k → Fin d) (y : Vec d)
    (hXF : (loadConst d h M Λ + 1) * (2 * K) ^ (2 * a * (h : ℝ) + Clf + 1) * F.U ^ δ' ≤ XF) :
    ∫⁻ x, ENNReal.ofReal (F.form (coordDeriv A' j (fun v => (-1 : ℝ) •
        (ξ v • (kernelMean χ L (FF x) v, kernelMean χ L (JJ x) v))) y)) ∂V.law ≤
      ENNReal.ofReal XF := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 * K) ^ Clf * F.U ^ δ' := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (hKpos _).le (hUpos _).le
  have h3 : ∀ i ≤ h, ∀ l' : Fin i → Fin d,
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l' χ v
      ∫⁻ x, ENNReal.ofReal (F.form (kernelMean ψ L (FF x) y,
        kernelMean ψ L (JJ x) y)) ∂V.law ≤ ENNReal.ofReal (2 * Y) := by
    intro i hi l' ψ
    have hψm : Measurable ψ :=
      ((contDiff_coordDeriv 1 l' hχ.contDiff).continuous.const_mul _).measurable
    exact lintegral_form_top hF hY0 ((measurable_kernelMean hψm L huF).of_uncurry_right (y := y))
      ((measurable_kernelMean hψm L huJ).of_uncurry_right (y := y)) (hY ▸ hLF i hi l' y)
  have h1 := lintegral_form_load_le (V := V) hF hd1 hχ hL hk hξ hw0 A' hA'w
    (Real.one_le_rpow h2K1 ha) haL hΛ0 hu1F hu1J huF huJ j y h3
  refine h1.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hXF))
  have hLC0 : 0 ≤ loadConst d h M Λ := loadConst_nonneg _ _ _ _
  have e1 : ((2 * K) ^ a) ^ (2 * h) * (2 * (2 * K) ^ Clf) ≤
      (2 * K) ^ (2 * a * (h : ℝ) + Clf + 1) := by
    have e2 : (2 * K) ^ (2 * a * (h : ℝ) + Clf + 1) =
        ((2 * K) ^ a) ^ (2 * h) * ((2 * K) * (2 * K) ^ Clf) := by
      rw [← Real.rpow_natCast ((2 * K) ^ a), ← Real.rpow_mul h2K0.le,
        Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_one]
      have e3 : a * ((2 * h : ℕ) : ℝ) = 2 * a * (h : ℝ) := by push_cast; ring
      rw [e3]
      ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2K (hKpos _).le)
      (pow_nonneg (hKpos _).le _)
  have e4 : loadConst d h M Λ * ((2 * K) ^ a) ^ (2 * h) * (2 * Y) =
      loadConst d h M Λ * (((2 * K) ^ a) ^ (2 * h) * (2 * (2 * K) ^ Clf)) * F.U ^ δ' := by
    rw [hY]
    ring
  rw [e4]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith) e1 (mul_nonneg (pow_nonneg (hKpos _).le _)
      (mul_nonneg zero_le_two (hKpos _).le)) (by linarith)) (hUpos _).le

/-- The higher moments of the price of a derivative of the flat load. -/
theorem load_deriv_high {F : Level d n S} (hF : IsLevel V c F) {K κ Cp p w XF MF : ℝ} {h : ℕ}
    (hd1 : 1 ≤ d) (hK : 1 < K) (hκ0 : 0 ≤ κ) (hCp : 0 ≤ Cp) (hp : 1 ≤ p)
    (hFb : DiffCost.LevelBounds K κ F) {z₀ : Fin d → ℤ} {L : ℕ} {M : ℕ → ℝ}
    {ξ : Vec d → ℝ} (hξ : IsWideStrip z₀ L w M ξ) (hw0 : 0 < w) (A' : Mat d) (hA'w : opNorm A' ≤ w)
    {f g : Sample d S → Vec d → Vec d} (hfs : ∀ x, ContDiff ℝ ∞ (f x))
    (hgs : ∀ x, ContDiff ℝ ∞ (g x)) (hfm : ∀ y, Measurable fun x => f x y)
    (hgm : ∀ y, Measurable fun x => g x y)
    (hPM : ∀ i ≤ h, ∀ (q : Fin i → Fin d) (y : Vec d),
      lqNorm p (fun x => ENNReal.ofReal (vecNormSq (coordDeriv A' q (f x) y))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ Cp) ∧
        lqNorm p (fun x => ENNReal.ofReal (vecNormSq (coordDeriv A' q (g x) y))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ Cp))
    {k : ℕ} (hk : k ≤ h) (j : Fin k → Fin d) (y : Vec d)
    (hMF : 6 * loadConst d h M 1 + 3 * κ + Cp + 2 ≤ MF) (hXFU : 1 ≤ 2 * K * F.U * XF) :
    lqNorm p (fun x => ENNReal.ofReal (F.form (coordDeriv A' j
        (fun v => (-1 : ℝ) • (ξ v • (f x v, g x v))) y))) V.law ≤
      ENNReal.ofReal ((2 * K * F.U) ^ MF * XF) := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2KU : (2 : ℝ) ≤ 2 * K * F.U :=
    le_trans (by linarith) (le_mul_of_one_le_right h2K0.le hU1)
  have h2KU1 : (1 : ℝ) ≤ 2 * K * F.U := by linarith
  have h2KU0 : (0 : ℝ) < 2 * K * F.U := by linarith
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  obtain ⟨LC1, hLC1⟩ : ∃ LC1, LC1 = loadConst d h M 1 := ⟨_, rfl⟩
  have hLC10 : 0 ≤ LC1 := by rw [hLC1]; exact loadConst_nonneg _ _ _ _
  rw [← hLC1] at hMF
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = (2 * K * F.U) ^ Cp := ⟨_, rfl⟩
  have hB₂1 : 1 ≤ B₂ := by rw [hB₂]; exact Real.one_le_rpow h2KU1 hCp
  have hXF0 : 0 ≤ XF := by
    by_contra hc'
    have := mul_nonpos_of_nonneg_of_nonpos h2KU0.le (le_of_lt (not_le.1 hc'))
    linarith
  have h1 := lqNorm_form_load_le (V := V) hF hd1 hp hk hξ hw0 A' hA'w
    (cf := 3 * ((2 * K) ^ κ) ^ 3 * F.U)
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hKpos _).le 3)) hU0.le)
    (form_le_sq hF hK hκ0 hFb) hfs hgs hfm hgm j y (B := ENNReal.ofReal B₂)
    (fun i hi q => hB₂ ▸ (hPM i hi q y).1) (fun i hi q => hB₂ ▸ (hPM i hi q y).2)
  rw [← hLC1, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hLC10) (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (hKpos _).le 3)) hU0.le))] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h6 : 6 * LC1 ≤ (2 * K * F.U) ^ (6 * LC1) :=
    le_rpow_self (mul_nonneg (by norm_num) hLC10) h2KU
  have h7 : ((2 * K) ^ κ) ^ 3 ≤ (2 * K * F.U) ^ (3 * κ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, mul_comm κ]
    push_cast
    exact Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU1) (by linarith)
  have h8 : F.U ≤ (2 * K * F.U) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact le_mul_of_one_le_left hU0.le h2K1
  have h9 : (2 * K * F.U) ^ (6 * LC1) * (2 * K * F.U) ^ (3 * κ) *
      (2 * K * F.U) ^ (1 : ℝ) * B₂ * (2 * K * F.U) ^ (1 : ℝ) ≤ (2 * K * F.U) ^ MF := by
    rw [hB₂, ← Real.rpow_add h2KU0, ← Real.rpow_add h2KU0, ← Real.rpow_add h2KU0,
      ← Real.rpow_add h2KU0]
    exact Real.rpow_le_rpow_of_exponent_le h2KU1 (by linarith)
  have h10 : 2 * LC1 * (3 * ((2 * K) ^ κ) ^ 3 * F.U) * B₂ ≤
      (2 * K * F.U) ^ (6 * LC1) * (2 * K * F.U) ^ (3 * κ) * (2 * K * F.U) ^ (1 : ℝ) * B₂ := by
    have e2 : 2 * LC1 * (3 * ((2 * K) ^ κ) ^ 3 * F.U) * B₂ =
        6 * LC1 * ((2 * K) ^ κ) ^ 3 * F.U * B₂ := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul (mul_le_mul h6 h7 (pow_nonneg (hKpos _).le 3)
      (Real.rpow_nonneg h2KU0.le _)) h8 hU0.le
      (mul_nonneg (Real.rpow_nonneg h2KU0.le _) (Real.rpow_nonneg h2KU0.le _))
  refine h10.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h9 hXF0))
  rw [mul_assoc _ _ XF]
  refine le_mul_of_one_le_right ?_ (by rwa [Real.rpow_one])
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2KU0.le _)
    (Real.rpow_nonneg h2KU0.le _)) (Real.rpow_nonneg h2KU0.le _)) (by linarith)

end HDHC.H13
