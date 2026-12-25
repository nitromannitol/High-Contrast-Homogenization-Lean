module

public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Exterior.LastFields.Means
public import HDHC.Proofs.Exterior.LastFieldsShort
public import HDHC.Proofs.Exterior.StripSlope.Levels

/-!
# The means of the pair at the lengths of the second list

Helper of `StripSlope.Stmt`. If `m_U^+ > U^{1-θ₀}` the bounds of `LastFieldsShort` (E25b) hold with
`D₀² = W`, and otherwise those of `LastFields` (E25a) with `D₀² = S_U² U^{4η₉}`. In both cases `(U /
W) D₀² ‖M_W‖ / w² ≤ (2K)^b`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- `‖M_W‖ ≤ (2K)^{2C} ‖M_F‖` if `‖A_F⁻¹ A_W‖ ≤ (2K)^C`. -/
theorem opNorm_M_le_of_ratio {V : CellEnv d S} {c K C : ℝ} {F W : Level d n S}
    (hF : IsLevel V c F) (hW : IsLevel V c W) (hK : 1 < K)
    (h : opNorm (F.A⁻¹ * W.A) ≤ (2 * K) ^ C) :
    opNorm W.M ≤ (2 * K) ^ (2 * C) * opNorm F.M := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h0 : 0 ≤ opNorm F.M := CompactK5.opNorm_nonneg' _
  have ht : 0 ≤ √(opNorm F.M) * (2 * K) ^ C :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h2K0.le _)
  refine (opNorm_M_le_sq hW ht fun v => ?_).trans_eq ?_
  · have e : F.A * (F.A⁻¹ * W.A) = W.A := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hF.posDef_A.det_pos.ne'.isUnit, Matrix.one_mul]
    nth_rw 1 [← e]
    rw [← mulVec_mulVec, mul_assoc]
    refine (eLen_A_le hF _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (TrialLoad.eLen_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right h (CompactK2.eLen_nonneg _))
  · have e : ((2 * K) ^ C) ^ 2 = (2 * K) ^ (2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, Real.sq_sqrt h0, e, mul_comm]

/-- The two means of the pair at the lengths `l ∈ [r, 2r]`, with a number `D₀²`. -/
theorem exists_long_loads (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ m : ℕ)
    (𝒩 : LevelClass d) (hd : 4 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀)
    (hVar : HasVarianceBound d 𝔟 E₀ 𝒩 m) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ (1 / 4) c ≤ E)
    (Cl : ℝ) (hCl : 0 ≤ Cl) : ∃ b₀ : ℝ, 0 ≤ b₀ ∧ ∀ (ρ : Vec d → ℝ), IsBump ρ →
    ∀ δ : ℝ, 0 < δ → ∃ CD : ℝ, 1 ≤ CD ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) → 𝒩 n S V K F →
      (2 * K) ^ CD ≤ F.U → IsLevelData Exterior.bet E K Cl F.U W →
      IsLevelData Exterior.bet E K Cl F.U F →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (w r : ℝ), 0 < w → F.U ^ (2 - Exterior.eta / 4) ≤ w ^ 2 →
      W.radius Exterior.bet (1 / 4) E K ≤ r →
      r ≤ F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) →
      ∃ D₀ : ℝ, 0 < D₀ ∧ F.U / W.U * (D₀ ^ 2 * opNorm W.M / w ^ 2) ≤ (2 * K) ^ b₀ ∧
        ∀ l : ℝ, r ≤ l → l ≤ 2 * r → ∀ χ : Vec d → ℝ, IsKernel (max m (m₀ + d + 2)) χ → ∀ y,
          meanNormSq V (fun x => W.A *ᵥ kernelMean χ (l • W.A) (minGrad b u₁ u₂ x) y) ≤
            ENNReal.ofReal ((2 * K) ^ CD * F.U ^ δ * (F.U * D₀ ^ 2 / l ^ 2)) ∧
          meanNormSq V (fun x => W.A⁻¹ *ᵥ kernelMean χ (l • W.A)
              (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y) ≤
            ENNReal.ofReal ((2 * K) ^ CD * F.U ^ δ * (F.U / W.U * D₀ ^ 2 / l ^ 2)) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₂, hC₂, hthr⟩ := hE₀.two_levels (1 / 4) c 1 le_rfl (by norm_num) hc
  have hE0 : 0 ≤ E := (hE₀.nonneg (1 / 4) c).trans hE
  have hβ : IsShape Exterior.bet (1 / 4) := by
    refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> norm_num [Exterior.bet, Exterior.eps]
  refine ⟨Cl + (2 * E + 2 * C₂), by positivity, fun ρ hρ δ hδ => ?_⟩
  obtain ⟨CA, hCA, hA⟩ := LastFields.proof d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hCB ρ hρ c E
    (2 * Cl + 4) δ hc hE hδ
  obtain ⟨CB, hCB', hB⟩ := LastFieldsShort.proof d 𝔟 E₀ m₀ m 𝒩 hd h𝔟 hE₀ hm₀ hCB hVar ρ hρ c
    E δ hc hE hδ
  set CD : ℝ := max CA (max CB 1) with hCD
  have hCAD : CA ≤ CD := le_max_left _ _
  have hCBD : CB ≤ CD := (le_max_left _ _).trans (le_max_right _ _)
  have h1D : 1 ≤ CD := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨CD, h1D, ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred htop h𝒩 hUK hWd hFd b u₁ u₂ hb hu w r hw hwU hSr hr
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hWU := hW.one_le
  have hWU0 : 0 < W.U := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have hKmono : ∀ {C : ℝ}, C ≤ CD → (2 * K) ^ C ≤ (2 * K) ^ CD := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  have h2KleU : 2 * K ≤ F.U := by
    refine le_trans ?_ hUK
    nth_rw 1 [← Real.rpow_one (2 * K)]
    exact Real.rpow_le_rpow_of_exponent_le h2K h1D
  have hSW1 := hWd.one_le_radius
  have hr1 : 1 ≤ r := hSW1.trans hSr
  have hr0 : 0 < r := by linarith
  have hflux : ∀ (χ : Vec d → ℝ) (m' : ℕ), IsKernel m' χ → ∀ (l : ℝ), 0 < l → ∀ x y,
      kernelMean χ (l • W.A) (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y')
        y = kernelMean χ (l • W.A) (minFlux F ρ b u₁ u₂ x) y -
          W.Km *ᵥ kernelMean χ (l • W.A) (minGrad b u₁ u₂ x) y := by
    intro χ m' hχ l hl x y
    refine X1.kernelMean_flux_sub hd1 hρ hχ.contDiff.continuous hχ.hasCompactSupport ?_
      F W.Km b u₁ u₂ x y
    rw [det_smul]
    exact mul_pos (pow_pos hl _) hW.posDef_A.det_pos
  -- the bound of `E25`, at one length
  have hloss : ∀ {C : ℝ}, C ≤ CD → ∀ t : ℝ, lossFactor K F.U C δ * ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 * K) ^ CD * F.U ^ δ * t) := by
    intro C hC t
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    rcases le_total 0 t with ht | ht
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKmono hC) (by positivity)) ht)
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)]
      exact zero_le
  by_cases hshort : F.U ^ (1 - Exterior.the) < opNorm F.M
  · refine ⟨√W.U, Real.sqrt_pos.2 hWU0, ?_⟩
    rw [Real.sq_sqrt hWU0.le]
    refine ⟨?_, fun l hrl hl2 χ hχ y => ?_⟩
    · have e : F.U / W.U * (W.U * opNorm W.M / w ^ 2) = F.U * opNorm W.M / w ^ 2 := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have h1 : F.U * W.U ≤ w ^ 2 := by
        refine le_trans ?_ hwU
        rw [htop]
        nth_rw 1 [← Real.rpow_one F.U]
        rw [← Real.rpow_add hU0]
        exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.eta])
      calc F.U * opNorm W.M ≤ F.U * ((2 * K) ^ Cl * W.U) :=
            mul_le_mul_of_nonneg_left hWd.norm_le hU0.le
        _ = (2 * K) ^ Cl * (F.U * W.U) := by ring
        _ ≤ (2 * K) ^ (Cl + (2 * E + 2 * C₂)) * w ^ 2 :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_add_of_nonneg_right
              (by positivity))) h1 (by positivity) (by positivity)
    have hl0 : 0 < l := lt_of_lt_of_le hr0 hrl
    have h := hB n S V K hn hK hV F W hF hW hred htop h𝒩
      ((Real.rpow_le_rpow_of_exponent_le h2K hCBD).trans hUK) hshort b u₁ u₂ hb hu l χ y hχ
      (hSr.trans hrl) (hl2.trans (mul_le_mul_of_nonneg_left hr zero_le_two))
    have e : F.U / W.U * W.U = F.U := div_mul_cancel₀ _ hWU0.ne'
    simp only [hflux χ _ hχ l hl0, e]
    exact ⟨h.1.trans (hloss hCBD _), h.2.trans (hloss hCBD _)⟩
  · push Not at hshort
    set SF := F.radius Exterior.bet (1 / 4) E K with hSF
    have hSF0 : 0 < SF := lt_of_lt_of_le one_pos hFd.one_le_radius
    set D₀ : ℝ := SF * F.U ^ (2 * Exterior.eta) with hD₀
    have hD₀0 : 0 < D₀ := mul_pos hSF0 (Real.rpow_pos_of_pos hU0 _)
    refine ⟨D₀, hD₀0, ?_, fun l hrl hl2 χ hχ y => ?_⟩
    · have hratio := (hthr Exterior.bet E hβ hE n S V K hn hK hV F W hF
        ⟨W, hW, hred, rfl⟩).2.2.1
      have hMW := opNorm_M_le_of_ratio hF hW hK hratio
      have hMF0 := hFd.norm_pos
      have hsq : √(opNorm F.M) ≤ F.U ^ ((1 - Exterior.the) / 2) := by
        rw [Real.sqrt_eq_rpow]
        refine (Real.rpow_le_rpow hMF0.le hshort (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul hU0.le]
        congr 1
        ring
      have h1 : SF ^ 2 * opNorm W.M ≤ (2 * K) ^ (2 * C₂ + 2 * E) *
          (F.U ^ (2 * Exterior.bet + 1 / 2) * F.U ^ ((1 - Exterior.the) / 2)) := by
        refine (mul_le_mul_of_nonneg_left hMW (sq_nonneg _)).trans ?_
        have e : SF ^ 2 * ((2 * K) ^ (2 * C₂) * opNorm F.M) =
            (2 * K) ^ (2 * C₂) * (SF ^ 2 * opNorm F.M) := by ring
        rw [e, hSF, hFd.radius_sq, Real.rpow_add h2K0]
        have h2 : (2 * K) ^ (2 * E) * F.U ^ (2 * Exterior.bet + 1 / 2) * √(opNorm F.M) ≤
            (2 * K) ^ (2 * E) *
              (F.U ^ (2 * Exterior.bet + 1 / 2) * F.U ^ ((1 - Exterior.the) / 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        rw [mul_assoc ((2 * K) ^ (2 * C₂))]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hUW : F.U / W.U = F.U ^ Exterior.eta := by
        rw [htop]
        nth_rw 1 [← Real.rpow_one F.U]
        rw [← Real.rpow_sub hU0]
        congr 1
        ring
      have e : F.U / W.U * (D₀ ^ 2 * opNorm W.M / w ^ 2) =
          (SF ^ 2 * opNorm W.M) * (F.U ^ Exterior.eta * (F.U ^ (2 * Exterior.eta)) ^ 2) /
            w ^ 2 := by
        rw [hUW, hD₀]
        ring
      rw [e, div_le_iff₀ (by positivity)]
      have h3 : F.U ^ (2 * Exterior.bet + 1 / 2) * F.U ^ ((1 - Exterior.the) / 2) *
          (F.U ^ Exterior.eta * (F.U ^ (2 * Exterior.eta)) ^ 2) ≤ w ^ 2 := by
        refine le_trans ?_ hwU
        rw [← Real.rpow_natCast (F.U ^ (2 * Exterior.eta)), ← Real.rpow_mul hU0.le,
          ← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
        refine Real.rpow_le_rpow_of_exponent_le hU ?_
        norm_num [Exterior.eta, Exterior.bet, Exterior.eps, Exterior.the]
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith)) h3
        (by positivity) (by positivity)
    have hl0 : 0 < l := lt_of_lt_of_le hr0 hrl
    -- `l ≤ U^{2 C_l + 4}`
    have hlM : l ≤ F.U ^ (2 * Cl + 4) := by
      have hs : F.U ^ (Exterior.sig / 2) ≤ 2 * K * F.U := by
        refine le_trans ?_ (le_mul_of_one_le_left hU0.le h2K)
        nth_rw 2 [← Real.rpow_one F.U]
        exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig])
      have h2 : (2 : ℝ) ≤ 2 * K * F.U := by
        have := one_le_mul_of_one_le_of_one_le hK.le hU
        linarith
      have h3 : l ≤ (2 * K * F.U) ^ (Cl + 2) := by
        rw [Real.rpow_add (by linarith), Real.rpow_two, sq, mul_comm]
        calc l ≤ 2 * r := hl2
          _ ≤ 2 * (SF * F.U ^ (Exterior.sig / 2)) := mul_le_mul_of_nonneg_left hr zero_le_two
          _ ≤ (2 * K * F.U) * ((2 * K * F.U) ^ Cl * (2 * K * F.U)) :=
              mul_le_mul h2 (mul_le_mul hFd.radius_le hs (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      refine h3.trans ?_
      have h4 : 2 * K * F.U ≤ F.U ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq]
        exact mul_le_mul_of_nonneg_right h2KleU hU0.le
      refine (Real.rpow_le_rpow (by positivity) h4 (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul hU0.le]
      congr 1
      ring
    have h := hA n S V K hn hK hV F W hF hW hred htop b u₁ u₂ hb hu l χ y
      (X1.isKernel_mono (le_max_right _ _) hχ) (hSr.trans hrl) hlM
    simp only [hflux χ _ hχ l hl0]
    exact ⟨h.1.trans (hloss hCAD _), h.2.1.trans (hloss hCAD _)⟩

end HDHC.X7.Slope
