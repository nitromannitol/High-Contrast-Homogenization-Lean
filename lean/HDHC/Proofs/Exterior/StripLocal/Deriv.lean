module

public import HDHC.Proofs.Exterior.StripLocal.Load
public import HDHC.Proofs.Exterior.StripLocal.Means

/-!
# The derivatives of the flat load in the coordinates of a lower level

Helper of `StripLocal.Stmt`: the hypothesis of `FaceLoads` for `b' = -ξ (PF, PJ)`. The mean price of
the derivatives is small by `LastFields`, and the higher moments are polynomial by
`PotentialMoments`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7

open TrialLoad HDHC.MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}

/-- The form of a level is at most `3 (2K)^{3κ} U` times the square of the norm. -/
theorem form_le_sq {F : Level d n S} (hF : IsLevel V c F) {K κ : ℝ} (hK : 1 < K) (hκ0 : 0 ≤ κ)
    (hFb : DiffCost.LevelBounds K κ F) (v : BlockVec d) :
    F.form v ≤ 3 * ((2 * K) ^ κ) ^ 3 * F.U * (vecNormSq v.1 + vecNormSq v.2) := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  set c' : ℝ := (2 * K) ^ κ with hc'
  have hc'1 : 1 ≤ c' := Real.one_le_rpow h2K1 hκ0
  have hc'0 : 0 ≤ c' := by linarith
  have hn1 := vecNormSq_nonneg v.1
  have hn2 := vecNormSq_nonneg v.2
  rw [DiffCost.form_eq hF]
  have h1 : vecNormSq (F.A *ᵥ v.1) / F.U ≤ c' * vecNormSq v.1 := by
    rw [div_le_iff₀ hU0]
    exact (hFb.up v.1).trans_eq (by ring)
  have h2 := hFb.vecNormSq_inv_le hK (v.2 - F.Km *ᵥ v.1)
  have h3 : vecNormSq (v.2 - F.Km *ᵥ v.1) ≤
      2 * vecNormSq v.2 + 2 * vecNormSq (F.Km *ᵥ v.1) := by
    simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith only [sq_nonneg (v.2 i + (F.Km *ᵥ v.1) i)]
  have h4 : vecNormSq (F.Km *ᵥ v.1) ≤ c' * (c' * F.U * vecNormSq v.1) :=
    (hFb.drift v.1).trans (mul_le_mul_of_nonneg_left (hFb.up v.1) hc'0)
  have h3' : vecNormSq (v.2 - F.Km *ᵥ v.1) ≤
      2 * vecNormSq v.2 + 2 * (c' * (c' * F.U * vecNormSq v.1)) := by linarith only [h3, h4]
  rw [← hc'] at h2
  have h5 := h2.trans (mul_le_mul_of_nonneg_left h3' hc'0)
  refine (add_le_add h1 h5).trans ?_
  have h6 : c' ≤ c' ^ 3 := le_self_pow₀ hc'1 (by norm_num)
  have h7 : c' * vecNormSq v.1 ≤ c' ^ 3 * F.U * vecNormSq v.1 :=
    mul_le_mul_of_nonneg_right (h6.trans (le_mul_of_one_le_right (by positivity) hU1)) hn1
  have h8 : c' * vecNormSq v.2 ≤ c' ^ 3 * F.U * vecNormSq v.2 :=
    mul_le_mul_of_nonneg_right (h6.trans (le_mul_of_one_le_right (by positivity) hU1)) hn2
  have h9 : 0 ≤ c' ^ 3 * F.U * vecNormSq v.2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hc'0 3) hU0.le) hn2
  have e1 : c' * (2 * vecNormSq v.2 + 2 * (c' * (c' * F.U * vecNormSq v.1))) =
      2 * (c' * vecNormSq v.2) + 2 * (c' ^ 3 * F.U * vecNormSq v.1) := by ring
  rw [e1]
  nlinarith only [h7, h8, h9]

omit [MeasurableSpace S] in
/-- `|(n_* A_W)⁻¹ L_H| ≤ (2K)^{3C₃}` for every lower level `H`. -/
theorem norm_last_inv_mul_le {F W H : Level d n S} {K κ E C₃ ns SH : ℝ} (hK : 1 < K)
    (hU1 : 1 ≤ F.U) (hH1 : 0 ≤ H.U) (hHF : H.U ≤ F.U) (hFb : DiffCost.LevelBounds K κ F)
    (hlen : LastLength K κ E F W ns) (hWU : W.U = F.U ^ (1 - Exterior.eta))
    (hSH0 : 0 ≤ SH) (hSF0 : 0 < F.radius Exterior.bet (1 / 4) E K)
    (h2 : SH / F.radius Exterior.bet (1 / 4) E K ≤
      (2 * K) ^ C₃ * (H.U / F.U) ^ Exterior.bet)
    (h3 : opNorm (F.A⁻¹ * H.A) ≤ (2 * K) ^ C₃)
    (h4 : opNorm (W.A⁻¹ * F.A) ≤ (2 * K) ^ C₃ * √(F.U / W.U)) :
    opNorm ((ns • W.A)⁻¹ * (SH • H.A)) ≤ (2 * K) ^ (3 * C₃) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUp : ∀ a b : ℝ, a ≤ b → F.U ^ a ≤ F.U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hns0 : 0 < ns := lt_of_lt_of_le one_pos hlen.one_le
  have hnslow := hlen.low
  have hbet0 : 0 ≤ Exterior.bet := by norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  rw [← hSF] at h2 hSF0 hnslow
  have hSHF : SH ≤ (2 * K) ^ C₃ * SF := by
    rw [div_le_iff₀ hSF0] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hKpos _).le ?_) hSF0.le)
    exact Real.rpow_le_one (div_nonneg hH1 hU0.le) ((div_le_one hU0).2 hHF) hbet0
  have hsq : √(F.U / W.U) ≤ F.U ^ (Exterior.sig / 2) := by
    have e1 : F.U / W.U = F.U ^ Exterior.eta := by
      rw [hWU]
      nth_rw 1 [← Real.rpow_one F.U]
      rw [← Real.rpow_sub hU0]
      ring_nf
    rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul hU0.le]
    exact hUp _ _ (by norm_num [Exterior.eta, Exterior.sig])
  have e2 : (ns • W.A)⁻¹ * (SH • H.A) = (SH / ns) • ((W.A⁻¹ * F.A) * (F.A⁻¹ * H.A)) := by
    have e4 : (W.A⁻¹ * F.A) * (F.A⁻¹ * H.A) = W.A⁻¹ * H.A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.A, Matrix.mul_nonsing_inv _ hFb.isUnit_det,
        Matrix.one_mul]
    rw [e4, hlen.inv_eq, smul_mul, Matrix.mul_smul, smul_smul, inv_mul_eq_div]
  rw [e2, opNorm_smul' (div_nonneg hSH0 hns0.le)]
  have h5 : SH / ns * √(F.U / W.U) ≤ (2 * K) ^ C₃ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hns0]
    refine (mul_le_mul hSHF hsq (Real.sqrt_nonneg _)
      (mul_nonneg (hKpos _).le hSF0.le)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hnslow (hKpos _).le
  calc SH / ns * opNorm ((W.A⁻¹ * F.A) * (F.A⁻¹ * H.A))
      ≤ SH / ns * (((2 * K) ^ C₃ * √(F.U / W.U)) * (2 * K) ^ C₃) :=
        mul_le_mul_of_nonneg_left ((opNorm_mul_le' _ _).trans (mul_le_mul h4 h3
          (opNorm_nonneg _) (mul_nonneg (hKpos _).le (Real.sqrt_nonneg _))))
          (div_nonneg hSH0 hns0.le)
    _ = (SH / ns * √(F.U / W.U)) * ((2 * K) ^ C₃ * (2 * K) ^ C₃) := by ring
    _ ≤ (2 * K) ^ C₃ * ((2 * K) ^ C₃ * (2 * K) ^ C₃) :=
        mul_le_mul_of_nonneg_right h5 (mul_nonneg (hKpos _).le (hKpos _).le)
    _ = (2 * K) ^ (3 * C₃) := by
        rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
        ring_nf

/-- The mean price of a derivative of the flat load. -/
theorem load_deriv_mean {F W : Level d n S} (hF : IsLevel V c F) {K κ E C₃ Clf δ' Λ ns w XF : ℝ}
    {m₀ : ℕ} (hd1 : 1 ≤ d) (hK : 1 < K) (hC₃ : 0 ≤ C₃) (hlen : LastLength K κ E F W ns)
    (hΛ0 : 0 < Λ) {χ : Vec d → ℝ} (hχ : IsBump χ) {z₀ : Fin d → ℤ} {L : ℕ} {M : ℕ → ℝ}
    {ξ : Vec d → ℝ} (hξ : IsStrip z₀ L w M ξ) (hw0 : 0 < w) (A' : Mat d) (hA'w : opNorm A' ≤ w)
    (haL : opNorm ((ns • W.A)⁻¹ * A') ≤ (2 * K) ^ (3 * C₃))
    {FF JJ : Sample d S → Vec d → Vec d} (hu1F : ∀ x, LocallyIntegrable (FF x))
    (hu1J : ∀ x, LocallyIntegrable (JJ x)) (huF : Measurable (Function.uncurry FF))
    (huJ : Measurable (Function.uncurry JJ))
    (hLF : ∀ i ≤ m₀ + d + 1, ∀ (l : Fin i → Fin d) (y : Vec d),
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l χ v
      LastBounds V K Clf δ' E ns F W (fun x => kernelMean ψ (ns • W.A) (FF x) y)
        (fun x => kernelMean ψ (ns • W.A) (JJ x) y))
    {k : ℕ} (hk : k ≤ m₀ + d + 1) (j : Fin k → Fin d) (y : Vec d)
    (hXF : (loadConst d (m₀ + d + 1) M Λ + 1) *
      (2 * K) ^ (6 * C₃ * ((m₀ + d + 1 : ℕ) : ℝ) + Clf) * F.U ^ (δ' - 2 * Exterior.eta) ≤ XF) :
    ∫⁻ x, ENNReal.ofReal (F.form (coordDeriv A' j (fun v => (-1 : ℝ) •
        (ξ v • (kernelMean χ (ns • W.A) (FF x) v, kernelMean χ (ns • W.A) (JJ x) v))) y)) ∂V.law ≤
      ENNReal.ofReal XF := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < F.U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  have hUp : ∀ a b : ℝ, a ≤ b → F.U ^ a ≤ F.U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hns0 : 0 < ns := lt_of_lt_of_le one_pos hlen.one_le
  have hnslow := hlen.low
  have hLstpos := hlen.posDef
  obtain ⟨SF, hSF⟩ : ∃ SF, SF = F.radius Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  rw [← hSF] at hnslow
  have hSF0 : 0 ≤ SF := by
    rw [hSF]
    exact mul_nonneg (mul_nonneg (hKpos _).le (hUpos _).le)
      (Real.rpow_nonneg (opNorm_nonneg _) _)
  obtain ⟨Lst, hLst⟩ : ∃ Lst : Mat d, Lst = ns • W.A := ⟨_, rfl⟩
  simp only [← hLst] at hLF haL hLstpos ⊢
  obtain ⟨LC, hLC⟩ : ∃ LC, LC = loadConst d (m₀ + d + 1) M Λ := ⟨_, rfl⟩
  have hLC0 : 0 ≤ LC := by rw [hLC]; exact loadConst_nonneg _ _ _ _
  obtain ⟨eX, heX⟩ : ∃ eX, eX = 6 * C₃ * ((m₀ + d + 1 : ℕ) : ℝ) + Clf := ⟨_, rfl⟩
  rw [← hLC, ← heX] at hXF
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (2 * K) ^ Clf * F.U ^ (δ' - 2 * Exterior.eta) := ⟨_, rfl⟩
  have h3 : ∀ i ≤ m₀ + d + 1, ∀ l' : Fin i → Fin d,
      let ψ := fun v => Λ⁻¹ * coordDeriv 1 l' χ v
      ∫⁻ x, ENNReal.ofReal (F.form (kernelMean ψ Lst (FF x) y,
        kernelMean ψ Lst (JJ x) y)) ∂V.law ≤ ENNReal.ofReal Y := by
    intro i hi l' ψ
    have h := hLF i hi l' y
    unfold LastBounds at h
    rw [← hSF] at h
    refine h.2.2.trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hDl : (SF * F.U ^ (2 * Exterior.eta)) ^ 2 / ns ^ 2 ≤ F.U ^ (-(2 * Exterior.eta)) := by
      rw [div_le_iff₀ (pow_pos hns0 2)]
      have h1 : SF * F.U ^ (2 * Exterior.eta) ≤ F.U ^ (-Exterior.eta) * ns := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hnslow (hUpos _).le)
        rw [mul_left_comm, ← Real.rpow_add hU0]
        exact mul_le_mul_of_nonneg_left
          (hUp _ _ (by norm_num [Exterior.eta, Exterior.sig])) hSF0
      refine (pow_le_pow_left₀ (mul_nonneg hSF0 (hUpos _).le) h1 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (F.U ^ (-Exterior.eta)), ← Real.rpow_mul hU0.le]
      norm_num [mul_comm]
    refine (mul_le_mul_of_nonneg_left hDl (mul_nonneg (hKpos _).le (hUpos _).le)).trans_eq ?_
    rw [hY, mul_assoc, ← Real.rpow_add hU0, sub_eq_add_neg]
  have h := lintegral_form_load_le (V := V) hF hd1 hχ hLstpos hk hξ hw0 A' hA'w
    (Real.one_le_rpow h2K1 (by linarith)) haL hΛ0 hu1F hu1J huF huJ j y h3
  refine h.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hXF))
  rw [← hLC, hY]
  have e2 : ((2 * K) ^ (3 * C₃)) ^ (2 * (m₀ + d + 1)) * (2 * K) ^ Clf = (2 * K) ^ eX := by
    rw [← Real.rpow_natCast ((2 * K) ^ (3 * C₃)), ← Real.rpow_mul h2K0.le,
      ← Real.rpow_add h2K0, heX]
    congr 1
    push_cast
    ring
  have e3 : LC * ((2 * K) ^ (3 * C₃)) ^ (2 * (m₀ + d + 1)) *
      ((2 * K) ^ Clf * F.U ^ (δ' - 2 * Exterior.eta)) =
      LC * (2 * K) ^ eX * F.U ^ (δ' - 2 * Exterior.eta) := by
    rw [← e2]
    ring
  rw [e3]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hKpos _).le)
    (hUpos _).le

/-- The higher moments of the price of a derivative of the flat load. -/
theorem load_deriv_high {F : Level d n S} (hF : IsLevel V c F) {K κ Cp p w XF MF : ℝ} {h : ℕ}
    (hd1 : 1 ≤ d) (hK : 1 < K) (hκ0 : 0 ≤ κ) (hCp : 0 ≤ Cp) (hp : 1 ≤ p)
    (hFb : DiffCost.LevelBounds K κ F) {z₀ : Fin d → ℤ} {L : ℕ} {M : ℕ → ℝ}
    {ξ : Vec d → ℝ} (hξ : IsStrip z₀ L w M ξ) (hw0 : 0 < w) (A' : Mat d) (hA'w : opNorm A' ≤ w)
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

end HDHC.X7
