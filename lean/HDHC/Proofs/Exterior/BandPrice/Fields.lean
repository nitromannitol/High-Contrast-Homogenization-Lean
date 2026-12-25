module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.PotentialMoments.Cells
public import HDHC.Proofs.Compact.TailFour.Fields
public import HDHC.Proofs.Exterior.BandPrice.Levels
public import HDHC.Proofs.Exterior.BandPrice.Moments
public import HDHC.Proofs.Exterior.BandTail.Loads
public import HDHC.Statements.Exterior.LastFields

/-!
# The field of the returned bands and its moments

Helper of `BandPrice.Stmt`. The field `Z = (A_U F / √U, A_U⁻¹ (J - K_U F))` has `|Z|² = 𝒢_U(F, J)`.
A derivative of a mean of `Z` in the coordinates of `l A_W` or `2 l A_W` has the mean square `D² /
l²` of `LastFields` (E25a) and a moment of order larger than two that is at most a power of `2KU`
(C21).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- `Z(x) = (A F / √U, A⁻¹ (J - K F))` for the pair of the load `b`. -/
@[expose] noncomputable def pairField (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (o : Sample d S) (x : Vec d) : Vec d × Vec d :=
  formMap F (minGrad b u₁ u₂ o x, minFlux F ρ b u₁ u₂ o x)

omit [MeasurableSpace S] in
theorem pairField_smul (F : Level d n S) (ρ : Vec d → ℝ) (t : ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (o : Sample d S) (x : Vec d) :
    pairField F ρ (t • b) (t • u₁) (t • u₂) o x = t • pairField F ρ b u₁ u₂ o x := by
  rw [pairField, pairField, X6.minGrad_smul, X6.minFlux_smul, ← map_smul]
  rfl

section Fields

variable {V : CellEnv d S} {c : ℝ} {F : Level d n S} {ρ : Vec d → ℝ} {b : BlockVec d}
  {u₁ u₂ : Sample d S → Contact d n → ℝ}

theorem measurable_minGrad (hu : IsMinimizer V F b u₁ u₂) :
    Measurable fun p : Sample d S × Vec d => minGrad b u₁ u₂ p.1 p.2 :=
  PairFields.measurable_gradField_param b.1 (v := fun o => u₁ o + u₂ o) fun y =>
    (hu.forward.measurable_volt y).add (hu.adjoint.measurable_volt y)

theorem measurable_minFlux (hF : IsLevel V c F) (hρ : IsBump ρ) (hu : IsMinimizer V F b u₁ u₂) :
    Measurable fun p : Sample d S × Vec d => minFlux F ρ b u₁ u₂ p.1 p.2 :=
  K7.measurable_fluxField hρ b.2 (H := fun o => pairCurrent F (u₁ o) (u₂ o) o) fun z a =>
    PotentialMoments.measurable_pairCurrent F hF.measurable_net hu.forward.measurable_volt
      hu.adjoint.measurable_volt z a

theorem measurable_pairField (hF : IsLevel V c F) (hρ : IsBump ρ) (hu : IsMinimizer V F b u₁ u₂) :
    Measurable fun p : Sample d S × Vec d => pairField F ρ b u₁ u₂ p.1 p.2 :=
  (formMap F).continuous.measurable.comp
    ((measurable_minGrad hu).prodMk (measurable_minFlux hF hρ hu))

omit [MeasurableSpace S] in
theorem locallyIntegrable_minGrad (hd : 1 ≤ d) (hρ : IsBump ρ) (o : Sample d S) :
    LocallyIntegrable (minGrad b u₁ u₂ o) :=
  ((FieldRegularity.proof d n ρ hd hρ).1 b.1 (u₁ o + u₂ o)).2

omit [MeasurableSpace S] in
theorem locallyLipschitz_minPot (hd : 1 ≤ d) (hρ : IsBump ρ) (o : Sample d S) :
    LocallyLipschitz (potential b.1 (u₁ o + u₂ o)) :=
  ((FieldRegularity.proof d n ρ hd hρ).1 b.1 (u₁ o + u₂ o)).1

omit [MeasurableSpace S] in
theorem contDiff_minFlux (F : Level d n S) (hd : 1 ≤ d) (hρ : IsBump ρ) (o : Sample d S) :
    ContDiff ℝ ∞ (minFlux F ρ b u₁ u₂ o) :=
  ((FieldRegularity.proof d n ρ hd hρ).2 b.2 (pairCurrent F (u₁ o) (u₂ o) o)).1

theorem locallyIntegrable_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ →L[ℝ] E₂) {g : Vec d → E₁}
    (hg : LocallyIntegrable g) : LocallyIntegrable fun x => T (g x) := by
  intro x
  obtain ⟨s, hs, hi⟩ := hg x
  exact ⟨s, hs, T.integrable_comp hi⟩

omit [MeasurableSpace S] in
theorem locallyIntegrable_pairField (F : Level d n S) (hd : 1 ≤ d) (hρ : IsBump ρ)
    (o : Sample d S) : LocallyIntegrable (pairField F ρ b u₁ u₂ o) := by
  have h1 := locallyIntegrable_clm ((formMap F).comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec d)))
    (locallyIntegrable_minGrad (b := b) (u₁ := u₁) (u₂ := u₂) hd hρ o)
  have h2 := locallyIntegrable_clm ((formMap F).comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)))
    (contDiff_minFlux (b := b) (u₁ := u₁) (u₂ := u₂) F hd hρ o).continuous.locallyIntegrable
  have e : pairField F ρ b u₁ u₂ o =
      (fun x => (formMap F).comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec d))
          (minGrad b u₁ u₂ o x)) +
        fun x => (formMap F).comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d))
          (minFlux F ρ b u₁ u₂ o x) := by
    funext x
    simp only [pairField, Pi.add_apply, ContinuousLinearMap.comp_apply, ← map_add,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
      zero_add]
  rw [e]
  exact h1.add h2

end Fields

/-! ## Means of the field -/

theorem integrable_kernel_smul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {κ : Vec d → ℝ} (hκ : Continuous κ) (hκs : HasCompactSupport κ) {M : Mat d} (hM : M.PosDef)
    {g : Vec d → E'} (hg : LocallyIntegrable g) (y : Vec d) :
    Integrable fun z => (M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z))) • g z := by
  have h1 : Continuous fun z : Vec d => M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z)) :=
    continuous_const.mul (hκ.comp (Continuous.matrix_mulVec continuous_const
      (continuous_const.sub continuous_id)))
  have h2 : HasCompactSupport fun z : Vec d => M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z)) := by
    have h3 := (MeanPotential.hasCompactSupport_meanKernel hκs hM).comp_homeomorph
      (Homeomorph.subLeft y)
    exact h3
  exact hg.integrable_smul_left_of_hasCompactSupport h1 h2

omit [MeasurableSpace S] in
theorem kernelMean_formMap (F : Level d n S) {κ : Vec d → ℝ} (hκ : Continuous κ)
    (hκs : HasCompactSupport κ) {M : Mat d} (hM : M.PosDef) {f g : Vec d → Vec d}
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) (y : Vec d) :
    kernelMean κ M (fun x => formMap F (f x, g x)) y =
      formMap F (kernelMean κ M f y, kernelMean κ M g y) := by
  have h1 := integrable_kernel_smul hκ hκs hM hf y
  have h2 := integrable_kernel_smul hκ hκs hM hg y
  have h3 : (∫ z, (M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z))) • (f z, g z)) =
      (kernelMean κ M f y, kernelMean κ M g y) := by
    have e : (fun z => (M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z))) • (f z, g z)) =
        fun z => ((M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z))) • f z,
          (M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z))) • g z) := rfl
    rw [e, integral_pair h1 h2]
    rfl
  have h4 : Integrable fun z => (M.det⁻¹ * κ (M⁻¹ *ᵥ (y - z))) • (f z, g z) := h1.prodMk h2
  rw [← h3, ← (formMap F).integral_comp_comm h4, kernelMean]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (map_smul _ _ _).symm)

theorem coordDeriv_clm_pair {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (T : E₁ × E₂ →L[ℝ] E₃) (M : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E₁}
    {g : Vec d → E₂} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : Vec d) :
    coordDeriv M j (fun x => T (f x, g x)) y = T (coordDeriv M j f y, coordDeriv M j g y) := by
  have hfg : ContDiff ℝ ∞ fun x => (f x, g x) := hf.prodMk hg
  have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h1 : coordDeriv M j (fun x => T (f x, g x)) y =
      T (coordDeriv M j (fun x => (f x, g x)) y) := by
    have e : (fun x => T (f x, g x)) = T ∘ fun x => (f x, g x) := rfl
    rw [e, coordDeriv_eq_apply M j (T.contDiff.comp hfg), coordDeriv_eq_apply M j hfg,
      T.iteratedFDeriv_comp_left hfg.contDiffAt hk]
    rfl
  have h3 : coordDeriv M j f y = (coordDeriv M j (fun x => (f x, g x)) y).1 := by
    have e : f = ContinuousLinearMap.fst ℝ E₁ E₂ ∘ fun x => (f x, g x) := rfl
    conv_lhs => rw [e]
    rw [coordDeriv_eq_apply M j ((ContinuousLinearMap.fst ℝ E₁ E₂).contDiff.comp hfg),
      coordDeriv_eq_apply M j hfg,
      (ContinuousLinearMap.fst ℝ E₁ E₂).iteratedFDeriv_comp_left hfg.contDiffAt hk]
    rfl
  have h4 : coordDeriv M j g y = (coordDeriv M j (fun x => (f x, g x)) y).2 := by
    have e : g = ContinuousLinearMap.snd ℝ E₁ E₂ ∘ fun x => (f x, g x) := rfl
    conv_lhs => rw [e]
    rw [coordDeriv_eq_apply M j ((ContinuousLinearMap.snd ℝ E₁ E₂).contDiff.comp hfg),
      coordDeriv_eq_apply M j hfg,
      (ContinuousLinearMap.snd ℝ E₁ E₂).iteratedFDeriv_comp_left hfg.contDiffAt hk]
    rfl
  rw [h1, h3, h4]

theorem coordDeriv_smul_matrix {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (t : ℝ)
    (M : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E'} (hf : ContDiff ℝ ∞ f) (y : Vec d) :
    coordDeriv (t • M) j f y = t ^ k • coordDeriv M j f y := by
  rw [coordDeriv_eq_apply _ _ hf, coordDeriv_eq_apply _ _ hf]
  have e : (fun i => (t • M) *ᵥ Pi.single (j i) 1) =
      fun i => t • (M *ᵥ Pi.single (j i) 1 : Vec d) := funext fun i => smul_mulVec _ _ _
  rw [e, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_smul_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem enorm_pair_sq_le (p : Vec d × Vec d) :
    ‖p‖ₑ ^ 2 ≤ ENNReal.ofReal (vecNormSq p.1 + vecNormSq p.2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ∀ v : Vec d, ‖v‖ ^ 2 ≤ vecNormSq v := fun v => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_sqrt_vecNormSq' v) 2).trans_eq ?_
    exact Real.sq_sqrt (CompactK1.vecNormSq_nonneg' v)
  have h1 := CompactK1.vecNormSq_nonneg' p.1
  have h2 := CompactK1.vecNormSq_nonneg' p.2
  rcases le_total ‖p.1‖ ‖p.2‖ with hle | hle
  · rw [Prod.norm_def, max_eq_right hle]
    exact (h p.2).trans (le_add_of_nonneg_left h1)
  · rw [Prod.norm_def, max_eq_left hle]
    exact (h p.1).trans (le_add_of_nonneg_right h2)

/-! ## The mean square, from `LastFields` -/

/-- The second moment of a derivative of order at most `H` of a mean of `Z`, for the lengths `l` and
`2 l`, and normalized loads. -/
theorem exists_fieldSecond (hlast : LastFields.Stmt) {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {m₀ : ℕ}
    (hd : 4 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hm₀ : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : IsBump χ) {c E : ℝ} (hc : 1 ≤ c) (hE : E₀ (1 / 4) c ≤ E) (H : ℕ) (M δ : ℝ)
    (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
    IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ (l : ℝ), 2 ≤ F.U →
      W.radius Exterior.bet (1 / 4) E K ≤ l → 0 < l → l ≤ F.U ^ M →
      ∀ t : ℝ, t = 1 ∨ t = 2 → ∀ k ≤ H, ∀ (j : Fin k → Fin d) (y : Vec d),
        ∫⁻ o, ‖coordDeriv (l • W.A) j (kernelMean χ ((t * l) • W.A) (pairField F ρ b u₁ u₂ o)) y‖ₑ
            ^ 2 ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal
            ((F.radius Exterior.bet (1 / 4) E K * F.U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hχs : HasCompactSupport χ := MeanPotential.hasCompactSupport_bump hχ
  obtain ⟨hder, hker⟩ := KernelDerivative.proof d χ hd1 hχ.contDiff hχs hχ.support
  obtain ⟨Λ, hΛ, hΛk⟩ := hker H (m₀ + d + 2)
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C, hC0, hlf⟩ := hlast d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hC ρ hρ c E (M + 1) δ hc hE hδ
  refine ⟨C + 2 * Λ, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hr hWU b u₁ u₂ hb hu l hU2 hSW hl hlM t ht k hk j y
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht1 : 1 ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have htl : 0 < t * l := mul_pos (by linarith) hl
  have hA := Level.posDef_A hW
  set M' : Mat d := (t * l) • W.A with hM'
  have hM'p : M'.PosDef := hA.smul htl
  set κ : Vec d → ℝ := fun w => Λ⁻¹ * coordDeriv 1 j χ w with hκ
  have hκk : IsKernel (m₀ + d + 2) κ := hΛk k hk j
  have hlen : W.radius Exterior.bet (1 / 4) E K ≤ t * l :=
    hSW.trans (le_mul_of_one_le_left hl.le ht1)
  have hlenM : t * l ≤ F.U ^ (M + 1) := by
    have h1 : t ≤ F.U := by rcases ht with rfl | rfl <;> linarith
    rw [Real.rpow_add hU0, Real.rpow_one, mul_comm (F.U ^ M)]
    exact mul_le_mul h1 hlM hl.le hU0.le
  have h3 := (hlf n S V K hn hK hV F W hF hW hr hWU b u₁ u₂ hb hu (t * l) κ y hκk hlen hlenM).2.2
  set D : ℝ := F.radius Exterior.bet (1 / 4) E K * F.U ^ (2 * Exterior.eta) with hD
  -- the derivative as a mean for the derivative of the kernel
  have key : ∀ o, ‖coordDeriv (l • W.A) j (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal
        (F.form (kernelMean κ M' (minGrad b u₁ u₂ o) y,
          kernelMean κ M' (minFlux F ρ b u₁ u₂ o) y)) := by
    intro o
    have hGi := locallyIntegrable_minGrad (b := b) (u₁ := u₁) (u₂ := u₂) hd1 hρ o
    have hJi := (contDiff_minFlux (b := b) (u₁ := u₁) (u₂ := u₂) F hd1 hρ o).continuous
      |>.locallyIntegrable (μ := volume)
    have hZi := locallyIntegrable_pairField (b := b) (u₁ := u₁) (u₂ := u₂) F hd1 hρ o
    have hm : kernelMean χ M' (pairField F ρ b u₁ u₂ o) = fun x => formMap F
        (kernelMean χ M' (minGrad b u₁ u₂ o) x, kernelMean χ M' (minFlux F ρ b u₁ u₂ o) x) :=
      funext fun x => kernelMean_formMap F hχ.contDiff.continuous hχs hM'p hGi hJi x
    have hs : ContDiff ℝ ∞ (kernelMean χ M' (pairField F ρ b u₁ u₂ o)) :=
      MeanPotential.contDiff_kernelMean hχ hM'p hZi
    have eL : l • W.A = t⁻¹ • M' := by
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
        (MeanPotential.contDiff_kernelMean hχ hM'p hGi)
        (MeanPotential.contDiff_kernelMean hχ hM'p hJi), e1 _ hGi, e1 _ hJi, ← map_smul]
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
  refine (mul_le_mul_right h3 _).trans ?_
  unfold lossFactor
  have hTδ : 0 ≤ F.U ^ δ := Real.rpow_nonneg hU0.le _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
  · have h1 : Λ ^ 2 ≤ (2 * K) ^ (2 * Λ) := by
      have h2 := X6.le_two_mul_rpow (K := K) (x := Λ) hK.le hΛ0.le
      refine (pow_le_pow_left₀ hΛ0.le h2 2).trans_eq ?_
      rw [← Real.rpow_natCast ((2 * K) ^ Λ), ← Real.rpow_mul h2K0.le]
      congr 1
      push_cast
      ring
    rw [show C + 2 * Λ = 2 * Λ + C by ring, Real.rpow_add h2K0, mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg h2K0.le _) hTδ)
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hl 2)
      (pow_le_pow_left₀ hl.le (le_mul_of_one_le_left hl.le ht1) 2)

/-! ## A higher moment, from C21 -/

theorem lintegral_rpow_le_of_lqNorm {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ≥0∞} {p : ℝ} (hp : 0 < p) {R : ℝ≥0∞} (h : lqNorm p Z Q ≤ R) :
    ∫⁻ x, Z x ^ p ∂Q ≤ R ^ p := by
  have h1 := ENNReal.rpow_le_rpow h hp.le
  rwa [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h1

/-- A moment of order larger than two of the same derivatives is at most a power of `2KU`. -/
theorem exists_fieldHigh {𝔟 : CompactBase} (hd : 4 ≤ d) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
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
  have hd3 : 3 ≤ d := by omega
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (1 / 2 : ℝ) < min 1 (((d : ℝ) - 2) / 2) :=
    lt_min (by norm_num) (by linarith)
  have hθ : ((d : ℝ) + 1) / (d - 2) < 3 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨s, k₀, C₀, δ₁, cw, hk₀, hδ₁, -, hdec⟩ :=
    LevelDecay.proof d 𝔟 c (1 / 2) 3 hd3 hc (by norm_num) ha hθ
  set Md : ℝ := max k₀ 3 with hMd
  obtain ⟨p₁, hp₁, hpm⟩ :=
    PotentialMoments.proof d 𝔟 s c (1 / 2) C₀ δ₁ Md cw hd3 hc (by norm_num) hδ₁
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
  set T₀ : ℝ := (2 * K) ^ k₀ * F.U ^ (3 : ℝ) with hT₀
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

end HDHC.X8
