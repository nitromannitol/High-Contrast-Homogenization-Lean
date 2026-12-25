module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.PotentialMoments.Cells
public import HDHC.Proofs.Compact.TailFour.Fields
public import HDHC.Proofs.Exterior.BandPrice.Fields
public import HDHC.Proofs.Exterior.BandTail.Loads
public import HDHC.Proofs.Three.WideBandPrice.Levels
public import HDHC.Statements.Three.LongWaves

/-!
# The moments of the field of the returned bands

Helper of `WideBandPrice.Stmt`. A derivative of a mean of the field `Z = (A_U F / √U, A_U⁻¹ (J - K_U
F))` in the coordinates of `l A_U` has the mean square `S_U / l` of `LongWaves` (AC18f) and a moment
of order larger than two that is at most a power of `2KU` (C21).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H14

open X8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-! ## The mean square, from `LongWaves` -/

/-- The mean of `𝒢_U(F, J)` for means of the two fields, from the two bounds of `LongWaves`. -/
theorem lintegral_form_le {V : CellEnv d S} {c : ℝ} {F : Level d n S} (hF : IsLevel V c F)
    {G J : Sample d S → Vec d} (hG : Measurable G) {L : ℝ≥0∞} {g : ℝ}
    (h1 : meanNormSq V (fun o => F.A *ᵥ G o) ≤ L * ENNReal.ofReal (F.U * g))
    (h2 : meanNormSq V (fun o => F.A⁻¹ *ᵥ (J o - F.Km *ᵥ G o)) ≤ L * ENNReal.ofReal g) :
    ∫⁻ o, ENNReal.ofReal (F.form (G o, J o)) ∂V.law ≤ 2 * L * ENNReal.ofReal g := by
  have hU : 0 < F.U := by linarith [hF.one_le]
  have e : ∀ o, ENNReal.ofReal (F.form (G o, J o)) =
      ENNReal.ofReal F.U⁻¹ * ENNReal.ofReal (vecNormSq (F.A *ᵥ G o)) +
        ENNReal.ofReal (vecNormSq (F.A⁻¹ *ᵥ (J o - F.Km *ᵥ G o))) := by
    intro o
    rw [form_eq hF, formMap_apply, CompactK1.vecNormSq_smul, inv_pow, Real.sq_sqrt hU.le,
      ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hU.le) (CompactK1.vecNormSq_nonneg' _))
        (CompactK1.vecNormSq_nonneg' _), ENNReal.ofReal_mul (inv_nonneg.2 hU.le)]
  have hm : Measurable fun o => ENNReal.ofReal (vecNormSq (F.A *ᵥ G o)) := by
    have h3 : Measurable fun o => F.A *ᵥ G o :=
      (Matrix.mulVecLin F.A).toContinuousLinearMap.continuous.measurable.comp hG
    exact ((K7.continuous_vecNormSq.measurable.comp h3 :)).ennreal_ofReal
  rw [lintegral_congr e, lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
  refine (add_le_add (mul_le_mul_right h1 _) h2).trans_eq ?_
  have e2 : ENNReal.ofReal F.U⁻¹ * ENNReal.ofReal (F.U * g) = ENNReal.ofReal g := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hU.le), ← mul_assoc, inv_mul_cancel₀ hU.ne',
      one_mul]
  rw [mul_left_comm, e2, two_mul, add_mul]

/-- The second moment of a derivative of order at most `H` of a mean of `Z`, for the lengths `l` and
`2 l`, and normalized loads: it is at most `S_U / l`. -/
theorem exists_fieldSecond (hlw : LongWaves.Stmt) {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β : ℝ}
    {m₀ : ℕ} (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hsh : IsShape β (1 / 2)) (hm₀ : 2 ≤ m₀) (hC : CompactBound d 𝔟 E₀ β (1 / 2) m₀)
    {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) {c E : ℝ} (hc : 1 ≤ c)
    (hE : E₀ (1 / 2) c ≤ E) (H : ℕ) (M δ : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ (l : ℝ),
      F.radius β (1 / 2) E K ≤ l → 0 < l → l ≤ (2 * K * F.U) ^ M →
      ∀ t : ℝ, t = 1 ∨ t = 2 → ∀ k ≤ H, ∀ (j : Fin k → Fin d) (y : Vec d),
        ∫⁻ o, ‖coordDeriv (l • F.A) j (kernelMean χ ((t * l) • F.A) (pairField F ρ b u₁ u₂ o)) y‖ₑ
            ^ 2 ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.radius β (1 / 2) E K / l) := by
  have hd1 : 1 ≤ d := by omega
  have hχs : HasCompactSupport χ := MeanPotential.hasCompactSupport_bump hχ
  obtain ⟨hder, hker⟩ := KernelDerivative.proof d χ hd1 hχ.contDiff hχs hχ.support
  obtain ⟨Λ, hΛ, hΛk⟩ := hker H (m₀ + d + 2)
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C, hC0, hlf⟩ := hlw d 𝔟 E₀ β (1 / 2) m₀ hd h𝔟 hE₀ hsh hm₀ hC ρ hρ c E (M + 1) hc hE
    (by linarith) δ hδ
  refine ⟨C + 2 * Λ + 1, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu l hSl hl hlM t ht k hk j y
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht1 : 1 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have htl : 0 < t * l := mul_pos (by linarith) hl
  have hA := Level.posDef_A hF
  set M' : Mat d := (t * l) • F.A with hM'
  have hM'p : M'.PosDef := hA.smul htl
  set κ : Vec d → ℝ := fun w => Λ⁻¹ * coordDeriv 1 j χ w with hκ
  have hκk : IsKernel (m₀ + d + 2) κ := hΛk k hk j
  set r : ℝ := F.radius β (1 / 2) E K with hr
  have hr1 : 1 ≤ r := (Real.one_le_rpow hU1 (by linarith [hsh.half_lt])).trans
    (hE₀.one_level β (1 / 2) c E hsh hc hE n S V K hn hK hV F hF).1
  have hr0 : 0 < r := by linarith
  have hlen : r ≤ t * l := hSl.trans (le_mul_of_one_le_left hl.le ht1)
  have hZ2 : 2 ≤ 2 * K * F.U := by nlinarith
  have hZ0 : 0 < 2 * K * F.U := by linarith
  have hlenM : t * l ≤ (2 * K * F.U) ^ (M + 1) := by
    have h1 : t ≤ 2 * K * F.U := by rcases ht with rfl | rfl <;> linarith
    rw [Real.rpow_add hZ0, Real.rpow_one, mul_comm ((2 * K * F.U) ^ M)]
    exact mul_le_mul h1 hlM hl.le hZ0.le
  have h3 := hlf n S V K hn hK hV F hF b u₁ u₂ hb hu (t * l) hlen hlenM κ hκk y
  dsimp only at h3
  obtain ⟨h31, h32⟩ := h3
  set g : ℝ := (r / (t * l)) ^ min ((d : ℝ) - 2) 2 with hg
  have hg0 : 0 ≤ g := Real.rpow_nonneg (div_nonneg hr0.le htl.le) _
  have hgl : g ≤ r / l := by
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : g ≤ (r / (t * l)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hr0 htl) ((div_le_one htl).2 hlen)
        (le_min (by linarith) (by norm_num))
    rw [Real.rpow_one] at h1
    exact h1.trans (div_le_div_of_nonneg_left hr0.le hl (le_mul_of_one_le_left hl.le ht1))
  -- the mean of the form
  have hGi : ∀ o : Sample d S, LocallyIntegrable (minGrad b u₁ u₂ o) := fun o =>
    locallyIntegrable_minGrad hd1 hρ o
  have hJi : ∀ o : Sample d S, LocallyIntegrable (minFlux F ρ b u₁ u₂ o) := fun o =>
    (contDiff_minFlux (b := b) (u₁ := u₁) (u₂ := u₂) F hd1 hρ o).continuous.locallyIntegrable
  have hκc : Continuous κ := hκk.contDiff.continuous
  have hGm : Measurable fun o => kernelMean κ M' (minGrad b u₁ u₂ o) y := by
    have h4 := TrialLoad.measurable_kernelMean hκc.measurable M' (g := minGrad b u₁ u₂)
      (measurable_minGrad hu)
    exact (h4.comp (measurable_prodMk_right (y := y)) :)
  have hsub : ∀ o : Sample d S, kernelMean κ M' (fun y' => minFlux F ρ b u₁ u₂ o y' -
        F.Km *ᵥ minGrad b u₁ u₂ o y') y =
      kernelMean κ M' (minFlux F ρ b u₁ u₂ o) y -
        F.Km *ᵥ kernelMean κ M' (minGrad b u₁ u₂ o) y := by
    intro o
    have hκs : HasCompactSupport κ := by
      have h0 : HasCompactSupport (coordDeriv 1 j χ) := by
        rw [funext (coordDeriv_eq_apply 1 j hχ.contDiff)]
        exact (hχs.iteratedFDeriv (𝕜 := ℝ) k).comp_left
          (g := fun m : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec d) ℝ =>
            m fun i => (1 : Mat d) *ᵥ Pi.single (j i) 1) rfl
      exact h0.mul_left
    set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin F.Km).toContinuousLinearMap with hT
    have hi := locallyIntegrable_clm T (hGi o)
    have i1 := integrable_kernel_smul hκc hκs hM'p (hJi o) y
    have i2 := integrable_kernel_smul hκc hκs hM'p hi y
    change (∫ z, (M'.det⁻¹ * κ (M'⁻¹ *ᵥ (y - z))) •
        (minFlux F ρ b u₁ u₂ o z - T (minGrad b u₁ u₂ o z))) =
      _ - T (kernelMean κ M' (minGrad b u₁ u₂ o) y)
    have i3 := integrable_kernel_smul hκc hκs hM'p (hGi o) y
    have e3 : T (kernelMean κ M' (minGrad b u₁ u₂ o) y) =
        ∫ z, (M'.det⁻¹ * κ (M'⁻¹ *ᵥ (y - z))) • T (minGrad b u₁ u₂ o z) := by
      rw [kernelMean, ← T.integral_comp_comm i3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => map_smul _ _ _)
    rw [e3, kernelMean, ← integral_sub i1 i2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => smul_sub _ _ _)
  have hform : ∫⁻ o, ENNReal.ofReal (F.form (kernelMean κ M' (minGrad b u₁ u₂ o) y,
        kernelMean κ M' (minFlux F ρ b u₁ u₂ o) y)) ∂V.law ≤
      2 * lossFactor K F.U C δ * ENNReal.ofReal g := by
    refine lintegral_form_le hF hGm h31 ?_
    simp only [← hsub]
    exact h32
  -- the derivative as a mean for the derivative of the kernel
  have key : ∀ o, ‖coordDeriv (l • F.A) j (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal
        (F.form (kernelMean κ M' (minGrad b u₁ u₂ o) y,
          kernelMean κ M' (minFlux F ρ b u₁ u₂ o) y)) := by
    intro o
    have hZi := locallyIntegrable_pairField (b := b) (u₁ := u₁) (u₂ := u₂) F hd1 hρ o
    have hm : kernelMean χ M' (pairField F ρ b u₁ u₂ o) = fun x => formMap F
        (kernelMean χ M' (minGrad b u₁ u₂ o) x, kernelMean χ M' (minFlux F ρ b u₁ u₂ o) x) :=
      funext fun x => kernelMean_formMap F hχ.contDiff.continuous hχs hM'p (hGi o) (hJi o) x
    have hs : ContDiff ℝ ∞ (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) :=
      MeanPotential.contDiff_kernelMean hχ hM'p hZi
    have eL : l • F.A = t⁻¹ • M' := by
      rw [hM', smul_smul, ← mul_assoc, inv_mul_cancel₀ (by linarith : t ≠ 0), one_mul]
    have e1 : ∀ g : Vec d → Vec d, LocallyIntegrable g →
        coordDeriv M' j (kernelMean χ M' g) y = Λ • kernelMean κ M' g y := by
      intro g hg
      rw [hder M' g hM'p hg k j y, hκ, X6.kernelMean_const_mul_kernel, smul_smul,
        mul_inv_cancel₀ hΛ0.ne', one_smul]
    have e2 : coordDeriv M' j (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) y =
        Λ • formMap F (kernelMean κ M' (minGrad b u₁ u₂ o) y,
          kernelMean κ M' (minFlux F ρ b u₁ u₂ o) y) := by
      rw [hm, coordDeriv_clm_pair (formMap F) M' j
        (MeanPotential.contDiff_kernelMean hχ hM'p (hGi o))
        (MeanPotential.contDiff_kernelMean hχ hM'p (hJi o)), e1 _ (hGi o), e1 _ (hJi o),
        ← map_smul]
      rfl
    rw [eL, coordDeriv_smul_matrix t⁻¹ M' j hs, e2, enorm_smul, enorm_smul, mul_pow, mul_pow]
    have h4 : ‖t⁻¹ ^ k‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_pow, abs_inv,
        abs_of_pos (by linarith : (0 : ℝ) < t)]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht1)
    refine (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h4)).trans ?_
    refine mul_le_mul' (le_of_eq ?_) ?_
    · rw [Real.enorm_of_nonneg hΛ0.le, ENNReal.ofReal_pow hΛ0.le]
    · refine (enorm_pair_sq_le _).trans_eq ?_
      rw [form_eq hF]
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (hform.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hgl) _))
    _).trans ?_
  unfold lossFactor
  have hTδ : 0 ≤ F.U ^ δ := Real.rpow_nonneg hU0.le _
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _)
      zero_le_two)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : Λ ^ 2 ≤ (2 * K) ^ (2 * Λ) := by
    have h2 := X6.le_two_mul_rpow (K := K) (x := Λ) hK.le hΛ0.le
    refine (pow_le_pow_left₀ hΛ0.le h2 2).trans_eq ?_
    rw [← Real.rpow_natCast ((2 * K) ^ Λ), ← Real.rpow_mul h2K0.le]
    congr 1
    push_cast
    ring
  have h5 : (2 : ℝ) ≤ (2 * K) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  have e6 : (2 * K) ^ (C + 2 * Λ + 1) * F.U ^ δ =
      (2 * K) ^ (2 * Λ) * (2 * K) ^ (1 : ℝ) * ((2 * K) ^ C * F.U ^ δ) := by
    rw [show C + 2 * Λ + 1 = 2 * Λ + 1 + C by ring, Real.rpow_add h2K0, Real.rpow_add h2K0,
      mul_assoc]
  rw [e6]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h5 zero_le_two (Real.rpow_nonneg h2K0.le _))
    (mul_nonneg (Real.rpow_nonneg h2K0.le _) hTδ)

/-! ## A higher moment, from C21 -/

/-- A moment of order larger than two of the same derivatives is at most a power of `2KU`. -/
theorem exists_fieldHigh {𝔟 : CompactBase} (hd : 3 ≤ d) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : IsBump χ) {c : ℝ} (hc : 1 ≤ c) (H : ℕ) (M₁ Cm : ℝ) (hM₁ : 0 ≤ M₁) (hCm : 0 ≤ Cm) :
    ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → MatBounds Cm K F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ (M' Λ : Mat d), M'.PosDef →
      opNorm M' + opNorm M'⁻¹ ≤ (2 * K * F.U) ^ M₁ → opNorm Λ ≤ (2 * K * F.U) ^ M₁ →
      ∀ k ≤ H, ∀ (j : Fin k → Fin d) (y : Vec d),
        ∫⁻ o, (‖coordDeriv Λ j (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2) ^ p
            ∂V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (1 / 4 : ℝ) < min 1 (((d : ℝ) - 2) / 2) :=
    lt_min (by norm_num) (by linarith)
  have hθ : ((d : ℝ) + 1) / (d - 2) < 5 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨s, k₀, C₀, δ₁, cw, hk₀, hδ₁, -, hdec⟩ :=
    LevelDecay.proof d 𝔟 c (1 / 4) 5 hd hc (by norm_num) ha hθ
  set Md : ℝ := max k₀ 5 with hMd
  obtain ⟨p₁, hp₁, hpm⟩ :=
    PotentialMoments.proof d 𝔟 s c (1 / 4) C₀ δ₁ Md cw hd hc (by norm_num) hδ₁
  have hch : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ _ := fun k => hpm ρ χ hρ hχ k M₁ hM₁
  choose Cpm hCpm hpm' using hch
  set p : ℝ := p₁ / 2 with hp
  have hp1 : 1 < p := by rw [hp]; linarith
  have hp0 : 0 < p := by linarith
  set R : ℝ := ∑ i ∈ Finset.range (H + 1), Cpm i with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => hCpm i
  refine ⟨p, p * (2 * Cm + R + 1), hp1, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF hMat b u₁ u₂ hb hu M' Λ hM' hMn hΛn k hk j y
  have := hV.isProbabilityMeasure
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  set Z : ℝ := 2 * K * F.U with hZ
  have hZ2 : 2 ≤ Z := by rw [hZ]; nlinarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  obtain ⟨m, κ₀, hmass, hdecay⟩ := hdec n S V K hn hK hV F hF
  set T₀ : ℝ := (2 * K) ^ k₀ * F.U ^ (5 : ℝ) with hT₀
  have hT1 : 1 ≤ T₀ := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) hk₀) (Real.one_le_rpow hU (by norm_num))
  have hT2 : T₀ ≤ Z ^ Md := by
    rw [hZ, Real.mul_rpow (by linarith) hU0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hU (le_max_right _ _)) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg (by linarith) _)
  -- one direction for the unused tensor bound
  set ν : Vec d := Pi.single ⟨0, by omega⟩ 1 with hν
  have hν1 : vecNormSq ν = 1 := by
    simp [hν, vecNormSq, vecDot, Pi.single_apply]
  have hL : ∀ L ∈ insert M' (none : Option (Mat d)).toFinset,
      L.PosDef ∧ opNorm L + opNorm L⁻¹ ≤ Z ^ M₁ := by
    intro L hL
    simp only [Option.toFinset_none, insert_empty_eq, Finset.mem_singleton] at hL
    subst hL
    exact ⟨hM', hMn⟩
  have hskew : IsSkewMat (0 : Mat d) := by simp [IsSkewMat]
  have hK' : opNorm (0 : Mat d) + opNorm Λ ≤ Z ^ M₁ := by
    have h0 : opNorm (0 : Mat d) = 0 := by simp [opNorm]
    rw [h0, zero_add]
    exact hΛn
  have h := hpm' k n S V K hn hK F m κ₀ T₀ hmass hT1 hT2 hdecay b u₁ u₂ hb hu none M' 0 Λ
    hL hskew (fun _ => rfl) hK' j y ν hν1
  obtain ⟨h1, h2, -⟩ := h
  have hRk : Cpm k ≤ R := Finset.single_le_sum (fun i _ => hCpm i)
    (Finset.mem_range.2 (by omega))
  have hbound : ∀ (X : Sample d S → ℝ), lqNorm p (fun x => ENNReal.ofReal (X x)) V.law ≤
      ENNReal.ofReal (Z ^ Cpm k) →
      ∫⁻ x, ENNReal.ofReal (X x) ^ p ∂V.law ≤ ENNReal.ofReal (Z ^ (R * p)) := by
    intro X hX
    refine (lintegral_rpow_le_of_lqNorm hp0 hX).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hZ0.le _) hp0.le, ← Real.rpow_mul hZ0.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hZ1 (mul_le_mul_of_nonneg_right hRk hp0.le))
  have b1 := hbound _ h1
  have b2 := hbound _ h2
  -- the field through the two mean fields
  have hGi : ∀ o : Sample d S, LocallyIntegrable (minGrad b u₁ u₂ o) := fun o =>
    locallyIntegrable_minGrad hd1 hρ o
  have hJs := fun o : Sample d S => contDiff_minFlux (b := b) (u₁ := u₁) (u₂ := u₂) F hd1 hρ o
  have hχs : HasCompactSupport χ := MeanPotential.hasCompactSupport_bump hχ
  have key : ∀ o, ‖coordDeriv Λ j (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Z ^ (2 * Cm)) *
        (ENNReal.ofReal (vecNormSq (coordDeriv Λ j (kernelMean χ M' (minGrad b u₁ u₂ o)) y)) +
          ENNReal.ofReal
            (vecNormSq (coordDeriv Λ j (kernelMean χ M' (minFlux F ρ b u₁ u₂ o)) y))) := by
    intro o
    have hJi : LocallyIntegrable (minFlux F ρ b u₁ u₂ o) := (hJs o).continuous.locallyIntegrable
    have hm : kernelMean χ M' (pairField F ρ b u₁ u₂ o) = fun x => formMap F
        (kernelMean χ M' (minGrad b u₁ u₂ o) x, kernelMean χ M' (minFlux F ρ b u₁ u₂ o) x) :=
      funext fun x => kernelMean_formMap F hχ.contDiff.continuous hχs hM' (hGi o) hJi x
    rw [hm, coordDeriv_clm_pair (formMap F) Λ j
      (MeanPotential.contDiff_kernelMean hχ hM' (hGi o))
      (MeanPotential.contDiff_kernelMean hχ hM' hJi)]
    set a := coordDeriv Λ j (kernelMean χ M' (minGrad b u₁ u₂ o)) y
    set e := coordDeriv Λ j (kernelMean χ M' (minFlux F ρ b u₁ u₂ o)) y
    have h3 : ‖formMap F (a, e)‖ₑ ≤ ENNReal.ofReal (Z ^ Cm) * ‖((a, e) : Vec d × Vec d)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hZ0.le _)]
      exact ENNReal.ofReal_le_ofReal (((formMap F).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hMat.form_le (norm_nonneg _)))
    refine (pow_le_pow_left' h3 2).trans ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hZ0.le _), ← Real.rpow_natCast (Z ^ Cm),
      ← Real.rpow_mul hZ0.le, mul_comm Cm, Nat.cast_ofNat]
    refine mul_le_mul_right ((enorm_pair_sq_le _).trans_eq ?_) _
    exact ENNReal.ofReal_add (CompactK1.vecNormSq_nonneg' _) (CompactK1.vecNormSq_nonneg' _)
  have hm1 : Measurable fun o : Sample d S =>
      ENNReal.ofReal (vecNormSq (coordDeriv Λ j (kernelMean χ M' (minGrad b u₁ u₂ o)) y)) := by
    have h3 := measurable_coordDeriv Λ (f := fun o => kernelMean χ M' (minGrad b u₁ u₂ o))
      (fun o => MeanPotential.contDiff_kernelMean hχ hM' (hGi o)) (fun z => by
        have h4 : Measurable fun q : Sample d S × Vec d =>
            kernelMean χ M' (minGrad b u₁ u₂ q.1) q.2 :=
          TrialLoad.measurable_kernelMean hχ.contDiff.continuous.measurable M'
            (g := minGrad b u₁ u₂) (measurable_minGrad hu)
        exact (h4.comp (measurable_prodMk_right (y := z)) :)) j y
    exact ((K7.continuous_vecNormSq.measurable.comp h3 :)).ennreal_ofReal
  refine (lintegral_mono fun o => ENNReal.rpow_le_rpow (key o) hp0.le).trans ?_
  have key2 : ∀ x y : ℝ≥0∞, (ENNReal.ofReal (Z ^ (2 * Cm)) * (x + y)) ^ p ≤
      ENNReal.ofReal (Z ^ (2 * Cm * p)) * (2 ^ (p - 1) * (x ^ p + y ^ p)) := by
    intro x y
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hZ0.le _) hp0.le, ← Real.rpow_mul hZ0.le]
    exact mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow x y hp1.le) _
  refine (lintegral_mono fun o => key2 _ _).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
    lintegral_add_left (hm1.pow_const p)]
  refine (mul_le_mul_right (mul_le_mul_right (add_le_add b1 b2) _) _).trans ?_
  have h5 : (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal (Z ^ (R * p)) + ENNReal.ofReal (Z ^ (R * p))) =
      ENNReal.ofReal (2 ^ p * Z ^ (R * p)) := by
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
      conv_lhs => arg 2; rw [← ENNReal.rpow_one 2]
      rw [← ENNReal.rpow_add _ _ (by norm_num) ENNReal.ofNat_ne_top, sub_add_cancel]
    rw [← two_mul, ← mul_assoc, h2, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h5, ← ENNReal.ofReal_mul (Real.rpow_nonneg hZ0.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : (2 : ℝ) ^ p ≤ Z ^ p := Real.rpow_le_rpow zero_le_two hZ2 hp0.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hZ0.le _))
    (Real.rpow_nonneg hZ0.le _)).trans_eq ?_
  rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]
  congr 1
  ring

end HDHC.H14
