module

public import HDHC.Statements.Compact.KernelDerivative
public import HDHC.Proofs.Compact.KernelMean
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# `KernelDerivative.Stmt`: derivatives of means

The derivative of `kernelMean χ L g` in `L` coordinates falls on `χ`: after the change of variables
`y = x - L u` the mean at `x + L w` is `∫ χ(w + u) g(x - L u) du`, a convolution with a smooth
compactly supported factor.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff Convolution

namespace HDHC

namespace KernelDerivative

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- `g (x - L ·)` is locally integrable with `g`. -/
theorem locallyIntegrable_comp_sub_mulVec {L : Mat d} (hL : L.det ≠ 0) {g : Vec d → V}
    (hg : LocallyIntegrable g) (x : Vec d) : LocallyIntegrable fun u => g (x - L *ᵥ u) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  have hcont : Continuous fun w : Vec d => L *ᵥ w :=
    (Matrix.mulVecLin L).continuous_of_finiteDimensional
  have hsub : MeasurableEmbedding fun z : Vec d => x - z :=
    (Homeomorph.subLeft x).measurableEmbedding
  have h1 : IntegrableOn (fun z => g (x - z)) ((fun w => L *ᵥ w) '' K) volume := by
    have hmp : MeasurePreserving (fun z : Vec d => x - z) volume volume :=
      Measure.measurePreserving_sub_left volume x
    exact (hmp.integrableOn_image hsub).1
      (hg.integrableOn_isCompact ((hK.image hcont).image (continuous_const.sub continuous_id)))
  have h2 : IntegrableOn (fun z => g (x - z)) ((fun w => L *ᵥ w) '' K)
      (Measure.map (fun w : Vec d => L *ᵥ w) volume) := by
    have e : (fun w : Vec d => L *ᵥ w) = (Matrix.toLin' L : Vec d → Vec d) := by
      funext w; rw [Matrix.toLin'_apply]
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hL
    rw [← e] at hm
    rw [IntegrableOn, hm, Measure.restrict_smul]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  have h3 := (measurableEmbedding_mulVec hL).integrableOn_map_iff.1 h2
  rwa [Set.preimage_image_eq K (measurableEmbedding_mulVec hL).injective] at h3

/-- `w ↦ ∫ χ(w + u) G(u) du`. -/
noncomputable def shiftMean (χ : Vec d → ℝ) (G : Vec d → V) (w : Vec d) : V :=
  ∫ u, χ (w + u) • G u

private theorem shiftMean_eq_convolution (χ : Vec d → ℝ) (G : Vec d → V) :
    shiftMean χ G =
      (fun t => G (-t)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] χ := by
  funext w
  rw [shiftMean, convolution_def, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [sub_eq_add_neg]

private theorem hasFDerivAt_shiftMean_apply [CompleteSpace V] {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) {G : Vec d → V} (hG : LocallyIntegrable G)
    (w v : Vec d) :
    fderiv ℝ (shiftMean χ G) w v = shiftMean (fun y => fderiv ℝ χ y v) G w := by
  have hGn : LocallyIntegrable fun t => G (-t) := by
    have h := locallyIntegrable_comp_sub_mulVec (L := (1 : Mat d)) (by simp) hG 0
    simpa using h
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have h := hχs.hasFDerivAt_convolution_right (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip hGn hχ1 w
  rw [shiftMean_eq_convolution, h.fderiv,
    convolution_precompR_apply _ hGn (hχs.fderiv ℝ) (hχ1.continuous_fderiv one_ne_zero),
    shiftMean_eq_convolution]

/-- All derivatives of `w ↦ ∫ χ(w + u) G(u) du` fall on `χ`. -/
theorem iteratedFDeriv_shiftMean [CompleteSpace V] {G : Vec d → V} (hG : LocallyIntegrable G)
    {k : ℕ} : ∀ {χ : Vec d → ℝ}, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∀ (m : Fin k → Vec d) w,
    iteratedFDeriv ℝ k (shiftMean χ G) w m =
      shiftMean (fun y => iteratedFDeriv ℝ k χ y m) G w := by
  induction k with
  | zero => intro χ _ _ m w; simp
  | succ k ih =>
    intro χ hχ hχs m w
    have hsm : ContDiff ℝ ∞ (shiftMean χ G) := by
      have hGn : LocallyIntegrable fun t => G (-t) := by
        have h := locallyIntegrable_comp_sub_mulVec (L := (1 : Mat d)) (by simp) hG 0
        simpa using h
      rw [shiftMean_eq_convolution]
      exact hχs.contDiff_convolution_right _ hGn hχ
    -- the last derivative first
    have step : ∀ (f : Vec d → V), ContDiff ℝ ∞ f →
        iteratedFDeriv ℝ (k + 1) f w m =
          iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (m (Fin.last k))) w (Fin.init m) := by
      intro f hf
      rw [iteratedFDeriv_succ_apply_right]
      have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
      have e := (ContinuousLinearMap.apply ℝ V (m (Fin.last k))).iteratedFDeriv_comp_left
        (hfd.contDiffAt (x := w)) (i := k) (by exact_mod_cast le_top)
      have e' := congrArg (fun T => T (Fin.init m)) e
      exact e'.symm
    have stepχ : ∀ y, iteratedFDeriv ℝ (k + 1) χ y m =
        iteratedFDeriv ℝ k (fun z => fderiv ℝ χ z (m (Fin.last k))) y (Fin.init m) := by
      intro y
      rw [iteratedFDeriv_succ_apply_right]
      have hfd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right le_rfl
      have e := (ContinuousLinearMap.apply ℝ ℝ (m (Fin.last k))).iteratedFDeriv_comp_left
        (hfd.contDiffAt (x := y)) (i := k) (by exact_mod_cast le_top)
      have e' := congrArg (fun T => T (Fin.init m)) e
      exact e'.symm
    have hdχ : ContDiff ℝ ∞ fun z => fderiv ℝ χ z (m (Fin.last k)) :=
      (hχ.fderiv_right le_rfl).clm_apply contDiff_const
    have hdχs : HasCompactSupport fun z => fderiv ℝ χ z (m (Fin.last k)) :=
      hχs.fderiv_apply ℝ _
    have hfun : (fun y => fderiv ℝ (shiftMean χ G) y (m (Fin.last k))) =
        shiftMean (fun z => fderiv ℝ χ z (m (Fin.last k))) G := by
      funext y
      exact hasFDerivAt_shiftMean_apply hχ hχs hG y _
    rw [step _ hsm, hfun, ih hdχ hdχs]
    simp only [stepχ]

/-- The derivative of a smooth function in the standard coordinates. -/
theorem coordDeriv_one_eq (χ : Vec d → V) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv 1 j χ x = iteratedFDeriv ℝ k χ x fun i => Pi.single (j i) 1 := by
  simp only [coordDeriv, Matrix.one_mulVec]
  rw [iteratedFDeriv_comp_add_left, add_zero]

/-- `∂_L^α P_L^χ g = P_L^{∂^α χ} g`, for any `L` with positive determinant. -/
theorem coordDeriv_kernelMean [CompleteSpace V] {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) {L : Mat d} (hL : 0 < L.det) {g : Vec d → V}
    (hg : LocallyIntegrable g) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L j (kernelMean χ L g) x = kernelMean (coordDeriv 1 j χ) L g x := by
  have hfun : (fun w => kernelMean χ L g (x + L *ᵥ w)) =
      shiftMean χ fun u => g (x - L *ᵥ u) := by
    funext w
    rw [kernelMean_eq_integral_comp χ hL, shiftMean,
      ← integral_add_left_eq_self (fun v => χ v • g (x + L *ᵥ w - L *ᵥ v)) w]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Matrix.mulVec_add,
      show x + L *ᵥ w - (L *ᵥ w + L *ᵥ u) = x - L *ᵥ u by abel]
  rw [coordDeriv, hfun,
    iteratedFDeriv_shiftMean (locallyIntegrable_comp_sub_mulVec hL.ne' hg x) hχ hχs,
    shiftMean, kernelMean_eq_integral_comp _ hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [zero_add, coordDeriv_one_eq]

/-- The derivatives of a smooth compactly supported kernel are smooth, with compact support in the
support of the kernel. -/
theorem contDiff_coordDeriv_one {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {k : ℕ}
    (j : Fin k → Fin d) : ContDiff ℝ ∞ (coordDeriv 1 j χ) := by
  have e : coordDeriv 1 j χ = fun x => iteratedFDeriv ℝ k χ x fun i => Pi.single (j i) 1 :=
    funext fun x => coordDeriv_one_eq χ j x
  rw [e]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec d) ℝ
    fun i => Pi.single (j i) 1).contDiff.comp (hχ.iteratedFDeriv_right (by exact_mod_cast le_top))

theorem tsupport_coordDeriv_one_subset (χ : Vec d → ℝ) {k : ℕ} (j : Fin k → Fin d) :
    tsupport (coordDeriv 1 j χ) ⊆ tsupport χ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
  refine support_iteratedFDeriv_subset (𝕜 := ℝ) k fun h0 => hx ?_
  rw [coordDeriv_one_eq, h0]
  rfl

end KernelDerivative

open KernelDerivative in
theorem KernelDerivative.proof : KernelDerivative.Stmt := by
  intro d χ _ hχ hχs hsupp
  refine ⟨fun L g hL hg k j x => coordDeriv_kernelMean hχ hχs hL.det_pos hg j x, fun h h' => ?_⟩
  have hcs : ∀ {k : ℕ} (j : Fin k → Fin d), HasCompactSupport (coordDeriv 1 j χ) := fun j =>
    hχs.of_isClosed_subset (isClosed_tsupport _) (tsupport_coordDeriv_one_subset χ j)
  have hbound : ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ {k : ℕ} (j : Fin k → Fin d), ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |coordDeriv 1 j f x| ≤ B := by
    intro f hf hfs k j
    have hc : Continuous (coordDeriv 1 j f) := (contDiff_coordDeriv_one hf j).continuous
    have hs : HasCompactSupport (coordDeriv 1 j f) :=
      hfs.of_isClosed_subset (isClosed_tsupport _) (tsupport_coordDeriv_one_subset f j)
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
    exact ⟨B, (norm_nonneg _).trans (hB 0), fun x => by simpa [Real.norm_eq_abs] using hB x⟩
  choose B hB0 hB using fun (k : ℕ) (j : Fin k → Fin d) (k' : ℕ) (j' : Fin k' → Fin d) =>
    hbound (coordDeriv 1 j χ) (contDiff_coordDeriv_one hχ j) (hcs j) j'
  set T : (k : ℕ) → (Fin k → Fin d) → ℝ := fun k j =>
    ∑ k' ∈ Finset.range (h' + 1), ∑ j' : Fin k' → Fin d, B k j k' j' with hT
  set Λ : ℝ := 1 + ∑ k ∈ Finset.range (h + 1), ∑ j : Fin k → Fin d, T k j with hΛ
  have hT0 : ∀ k j, 0 ≤ T k j := fun k j =>
    Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun j' _ => hB0 k j k' j'
  have hΛ1 : 1 ≤ Λ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hT0 k j)
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨Λ, hΛ1, fun k hk j => ?_⟩
  have hle : ∀ k' ≤ h', ∀ (j' : Fin k' → Fin d), B k j k' j' ≤ Λ := by
    intro k' hk' j'
    have h1 : B k j k' j' ≤ T k j := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k' => ∑ j' : Fin k' → Fin d, B k j k' j')
        (fun k' _ => Finset.sum_nonneg fun j' _ => hB0 k j k' j')
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk')))
      exact Finset.single_le_sum (fun j' _ => hB0 k j k' j') (Finset.mem_univ j')
    have h2 : T k j ≤ ∑ k ∈ Finset.range (h + 1), ∑ j : Fin k → Fin d, T k j := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => ∑ j : Fin k → Fin d, T k j)
        (fun k _ => Finset.sum_nonneg fun j _ => hT0 k j)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
      exact Finset.single_le_sum (fun j _ => hT0 k j) (Finset.mem_univ j)
    linarith
  have hsm := contDiff_coordDeriv_one hχ j
  have hts : tsupport (fun x => Λ⁻¹ * coordDeriv 1 j χ x) ⊆ tsupport (coordDeriv 1 j χ) :=
    tsupport_mul_subset_right
  refine ⟨contDiff_const.mul hsm, (hcs j).mul_left,
    (hts.trans (tsupport_coordDeriv_one_subset χ j)).trans hsupp, fun k' hk' j' x => ?_⟩
  have e : coordDeriv 1 j' (fun x => Λ⁻¹ * coordDeriv 1 j χ x) x =
      Λ⁻¹ * coordDeriv 1 j' (coordDeriv 1 j χ) x := by
    rw [coordDeriv_one_eq, coordDeriv_one_eq]
    have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := Λ⁻¹) (f := coordDeriv 1 j χ) (x := x)
      (i := k') (hsm.contDiffAt.of_le (by exact_mod_cast le_top))
    exact congrArg (fun T => T fun i => Pi.single (j' i) 1) this
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hΛ0), inv_mul_le_iff₀ hΛ0, mul_one]
  exact (hB k j k' j' x).trans (hle k' hk' j')

end HDHC
