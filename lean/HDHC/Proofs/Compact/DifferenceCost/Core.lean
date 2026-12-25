module

public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Compact.DifferenceCost.Translate
public import HDHC.Proofs.Compact.DifferenceCost.Calculus
public import HDHC.Proofs.Compact.PreliminaryMoments.Coordinates
public import HDHC.Proofs.Compact.MeanPotential.Segment
public import HDHC.Statements.Compact.KernelDerivative
public import HDHC.Statements.Compact.MeanPotential

/-!
# Second moments of the potential and the skew potential of a difference of means

Helpers of `DifferenceCost.Stmt` and `DifferenceCostLong.Stmt`. The pointwise bounds of
`MeanPotential` are averages over a probability measure, so their second moments are bounded by
those of the integrands. Derivatives are moved into the inner mean, where they change the kernel.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.DiffCost

open HDHC.MeanPotential (meanKernel meanKernel_nonneg integral_meanKernel contDiff_meanKernel)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-! ## The averaging measure -/

/-- The probability measure `κ_L(z) dz ds` on `ℝ^d × [0, 1]`. -/
noncomputable def avgMeasure (χ : Vec d → ℝ) (L : Mat d) : Measure (Vec d × ℝ) :=
  (volume.withDensity fun z => ENNReal.ofReal (meanKernel χ L z)).prod
    (volume.restrict (Set.Icc 0 1))

theorem isProbabilityMeasure_avgMeasure {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) : IsProbabilityMeasure (avgMeasure χ L) := by
  have h1 : IsProbabilityMeasure
      (volume.withDensity fun z => ENNReal.ofReal (meanKernel χ L z)) := by
    constructor
    have hint : Integrable (meanKernel χ L) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [integral_meanKernel hχ hL]
      exact one_ne_zero
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (meanKernel_nonneg hχ hL)),
      integral_meanKernel hχ hL, ENNReal.ofReal_one]
  have h2 : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold avgMeasure
  infer_instance

theorem lintegral_avgMeasure {χ : Vec d → ℝ} (hχ : Continuous χ) (L : Mat d)
    {h : Vec d × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, h p ∂avgMeasure χ L =
      ∫⁻ z, ENNReal.ofReal (meanKernel χ L z) * ∫⁻ s in Set.Icc (0 : ℝ) 1, h (z, s) := by
  have hm : Measurable fun z => ENNReal.ofReal (meanKernel χ L z) := by
    refine (continuous_const.mul (hχ.comp ?_)).measurable.ennreal_ofReal
    exact (LinearMap.toContinuousLinearMap (mulVecLin L⁻¹)).continuous
  rw [avgMeasure, lintegral_prod _ hh.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hm hh.lintegral_prod_right']
  rfl

/-- A property that holds almost everywhere holds at the averaged points. -/
theorem ae_avgMeasure (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) {P : Vec d → Prop}
    (h : ∀ᵐ w, P w) : ∀ᵐ p ∂avgMeasure χ L, P (y - p.2 • p.1) := by
  obtain ⟨T, hsub, hT, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : Measurable fun p : Vec d × ℝ => y - p.2 • p.1 :=
    measurable_const.sub (measurable_snd.smul measurable_fst)
  have key : avgMeasure χ L ((fun p : Vec d × ℝ => y - p.2 • p.1) ⁻¹' T) = 0 := by
    rw [avgMeasure, Measure.prod_apply_symm (hf hT)]
    have h1 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ≠ 0 :=
      ae_restrict_of_ae (Measure.ae_ne volume 0)
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h1] with s hs
    refine withDensity_absolutelyContinuous _ _ ?_
    have e : (fun x : Vec d => (x, s)) ⁻¹' ((fun p : Vec d × ℝ => y - p.2 • p.1) ⁻¹' T) =
        (fun x : Vec d => s • x) ⁻¹' ((fun v => y - v) ⁻¹' T) := rfl
    rw [e, Measure.addHaar_preimage_smul volume hs,
      (Measure.measurePreserving_sub_left volume y).measure_preimage hT.nullMeasurableSet,
        h0, mul_zero]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) key)
  exact hsub hp

/-- The second moment of an average is at most that of the integrand. -/
theorem lintegral_sq_le_of_avg {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {Q : Measure Ω} [SFinite Q] {G : Ω → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (y : Vec d) {X : Ω → ℝ≥0∞} {c N : ℝ≥0∞} (hc : c ≠ ⊤)
    (hX : ∀ᵐ x ∂Q, X x ≤ c * ∫⁻ z, ENNReal.ofReal (meanKernel χ L z) *
      ∫⁻ s in Set.Icc (0 : ℝ) 1, G x (y - s • z))
    (hN : ∀ᵐ w, ∫⁻ x, G x w ^ 2 ∂Q ≤ N) : ∫⁻ x, X x ^ 2 ∂Q ≤ c ^ 2 * N := by
  have := isProbabilityMeasure_avgMeasure hχ hL
  have hm : Measurable fun q : Ω × Vec d × ℝ => G q.1 (y - q.2.2 • q.2.1) :=
    hG.comp (measurable_fst.prodMk (measurable_const.sub
      ((measurable_snd.comp measurable_snd).smul (measurable_fst.comp measurable_snd))))
  have h1 : ∀ x, ∫⁻ z, ENNReal.ofReal (meanKernel χ L z) *
      ∫⁻ s in Set.Icc (0 : ℝ) 1, G x (y - s • z) =
      ∫⁻ p, G x (y - p.2 • p.1) ∂avgMeasure χ L := fun x =>
    (lintegral_avgMeasure hχ.contDiff.continuous L
      (h := fun p => G x (y - p.2 • p.1)) (hm.comp measurable_prodMk_left)).symm
  have h2 : ∀ x, (∫⁻ p, G x (y - p.2 • p.1) ∂avgMeasure χ L) ^ 2 ≤
      ∫⁻ p, G x (y - p.2 • p.1) ^ 2 ∂avgMeasure χ L := by
    intro x
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq (avgMeasure χ L) Real.HolderConjugate.two_two
      (f := fun p => G x (y - p.2 • p.1)) (g := fun _ => 1)
      (hm.comp measurable_prodMk_left).aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, one_pow, ENNReal.one_rpow, lintegral_const, measure_univ,
      ENNReal.rpow_two] at h3
    refine (pow_le_pow_left₀ zero_le h3 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc ∫⁻ x, X x ^ 2 ∂Q
      ≤ ∫⁻ x, c ^ 2 * ∫⁻ p, G x (y - p.2 • p.1) ^ 2 ∂avgMeasure χ L ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hX] with x hx
        rw [h1] at hx
        refine (pow_le_pow_left₀ zero_le hx 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_right (h2 x) _
    _ = c ^ 2 * ∫⁻ p, ∫⁻ x, G x (y - p.2 • p.1) ^ 2 ∂Q ∂avgMeasure χ L := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),
          lintegral_lintegral_swap (f := fun x (p : Vec d × ℝ) => G x (y - p.2 • p.1) ^ 2)
            (hm.pow_const 2).aemeasurable]
    _ ≤ c ^ 2 * N := by
        refine mul_le_mul_right ?_ _
        refine (lintegral_mono_ae (ae_avgMeasure χ L y hN)).trans_eq ?_
        rw [lintegral_const, measure_univ, mul_one]

/-- The second moment of a weighted sum. -/
theorem lintegral_sq_sum_le {ι : Type*} [Fintype ι] {Q : Measure Ω} (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {g : ι → Ω → ℝ} (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i x, 0 ≤ g i x)
    {B A : ℝ} (hB : 0 ≤ B) (hA : ∑ i, a i ≤ A) {N : ℝ≥0∞}
    (hN : ∀ i, ∫⁻ x, ENNReal.ofReal (g i x ^ 2) ∂Q ≤ N) :
    ∫⁻ x, ENNReal.ofReal (B * ∑ i, a i * g i x) ^ 2 ∂Q ≤ ENNReal.ofReal ((B * A) ^ 2) * N := by
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun i _ => ha i).trans hA
  have h1 : ∀ x, ENNReal.ofReal (B * ∑ i, a i * g i x) ^ 2 ≤
      ENNReal.ofReal (B ^ 2 * A) * ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (g i x ^ 2) := by
    intro x
    have h2 : (∑ i, a i * g i x) ^ 2 ≤ (∑ i, a i) * ∑ i, a i * g i x ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ha i)
        (fun i _ => mul_nonneg (ha i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
    have h3 : 0 ≤ ∑ i, a i * g i x ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
    have h4 : 0 ≤ B * ∑ i, a i * g i x :=
      mul_nonneg hB (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hg0 i x))
    have e : ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (g i x ^ 2) =
        ENNReal.ofReal (∑ i, a i * g i x ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (ha i)).symm
    rw [e, ← ENNReal.ofReal_pow h4, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hA0), mul_pow,
      mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_right hA h3)) (sq_nonneg _))
  have hm : ∀ i, Measurable fun x => ENNReal.ofReal (g i x ^ 2) := fun i =>
    ((hg i).pow_const 2).ennreal_ofReal
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
  have h5 : ∑ i, ∫⁻ x, ENNReal.ofReal (a i) * ENNReal.ofReal (g i x ^ 2) ∂Q ≤
      ENNReal.ofReal A * N := by
    calc _ ≤ ∑ i, ENNReal.ofReal (a i) * N := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_const_mul _ (hm i)]
          exact mul_le_mul_right (hN i) _
      _ ≤ _ := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => ha i]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hA) _
  refine (mul_le_mul_right h5 _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hA0)]
  congr 2
  ring

/-! ## Kernels -/

theorem contDiff_derivKernel {χ : Vec d → ℝ} (hχ : IsBump χ) {k : ℕ} (l : Fin k → Fin d) :
    ContDiff ℝ ∞ (coordDeriv 1 l χ) := contDiff_coordDeriv 1 l hχ.contDiff

theorem inBall_derivKernel {χ : Vec d → ℝ} (hχ : IsBump χ) {k : ℕ} (l : Fin k → Fin d) :
    InBall (coordDeriv 1 l χ) := by
  intro u hu
  have h1 : u ∈ tsupport χ := by
    by_contra h
    exact hu (LocalMin.coordDeriv_eq_zero_of_notMem_tsupport 1 l h)
  obtain ⟨v, hv, e⟩ := hχ.support h1
  have : u = v := by simpa using e
  rwa [this]

theorem measurable_kernelMean_uncurry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (L : Mat d) {g : Ω → Vec d → V} (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : Ω × Vec d => kernelMean ψ L (g q.1) q.2 := by
  have h1 : Measurable fun p : (Ω × Vec d) × Vec d =>
      (L.det⁻¹ * ψ (L⁻¹ *ᵥ (p.1.2 - p.2))) • g p.1.1 p.2 := by
    refine Measurable.smul ?_ (hg.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))
    refine measurable_const.mul ((hψ.comp ?_).measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd))
    exact (LinearMap.toContinuousLinearMap (mulVecLin L⁻¹)).continuous
  exact (h1.stronglyMeasurable.integral_prod_right').measurable

theorem integrable_kernel_smul {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hb : InBall ψ) {L : Mat d}
    (hL : IsUnit L.det) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Vec d → V}
    (hg : LocallyIntegrable g) (x : Vec d) :
    Integrable fun y => (L.det⁻¹ * ψ (L⁻¹ *ᵥ (x - y))) • g y := by
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_meanKernel hb hL
  have hc : Continuous fun y => meanKernel ψ L (x - y) := by
    refine (continuous_const.mul (hψ.comp ?_)).comp (continuous_const.sub continuous_id)
    exact (LinearMap.toContinuousLinearMap (mulVecLin L⁻¹)).continuous
  refine hg.integrable_smul_left_of_hasCompactSupport hc
    (HasCompactSupport.intro (isCompact_closedBall x R) fun y hy => ?_)
  by_contra h
  refine hy ?_
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact hR _ h

theorem kernelMean_sub_mulVec {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hb : InBall ψ) {L : Mat d}
    (hL : IsUnit L.det) {F J : Vec d → Vec d} (hF : LocallyIntegrable F) (hJ : LocallyIntegrable J)
    (K : Mat d) (x : Vec d) :
    kernelMean ψ L (fun y => J y - K *ᵥ F y) x =
      kernelMean ψ L J x - K *ᵥ kernelMean ψ L F x := by
  set T : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (mulVecLin K) with hT
  have h1 := integrable_kernel_smul hψ hb hL hF x
  have h2 := integrable_kernel_smul hψ hb hL hJ x
  have h3 : K *ᵥ kernelMean ψ L F x = kernelMean ψ L (fun y => K *ᵥ F y) x := by
    have h4 := T.integral_comp_comm h1
    simp only [map_smul] at h4
    exact h4.symm
  have h5 : Integrable fun y => (L.det⁻¹ * ψ (L⁻¹ *ᵥ (x - y))) • (K *ᵥ F y) := by
    have h6 := T.integrable_comp h1
    simp only [map_smul] at h6
    exact h6
  rw [h3]
  simp only [kernelMean, smul_sub]
  exact integral_sub h2 h5

/-- The derivatives of a mean in any coordinates are sums of means with other kernels. -/
theorem coordDeriv_kernelMean_eq_sum (hker : KernelDerivative.Stmt) (hd : 1 ≤ d) {χ : Vec d → ℝ}
    (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) {g : Vec d → Vec d} (hg : LocallyIntegrable g)
    (M : Mat d) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv M j (kernelMean χ L g) x =
      ∑ l : Fin k → Fin d, (∏ i, (L⁻¹ * M) (l i) (j i)) •
        kernelMean (coordDeriv 1 l χ) L g x := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hL.det_pos.ne'
  have hs : ContDiff ℝ ∞ (kernelMean χ L g) := MeanPotential.contDiff_kernelMean hχ hL hg
  have e : M = L * (L⁻¹ * M) := by rw [← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
  conv_lhs => rw [e]
  rw [coordDeriv_mul_eq_sum _ _ hs]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hker d χ hd hχ.contDiff (MeanPotential.hasCompactSupport_bump hχ) hχ.support).1
    L g hL hg k l x]

/-! ## The pointwise bounds of `MeanPotential` -/

/-- The bound for the potential `(I - P_{L'}) Ψ`. -/
theorem abs_meanDiff_le (hpot : MeanPotential.Stmt) (hd : 2 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {Lo A : Mat d} (hLo : Lo.PosDef) (hA : A.PosDef) {Ψ : Vec d → ℝ} (hΨ : LocallyLipschitz Ψ)
    {B : ℝ} (hB : ∀ z, meanKernel χ Lo z ≠ 0 → √(vecNormSq (A⁻¹ *ᵥ z)) ≤ B) (y : Vec d) :
    ENNReal.ofReal |meanDiff χ none Lo Ψ y| ≤
      ∫⁻ z, ENNReal.ofReal (meanKernel χ Lo z) * ∫⁻ s in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (B * √(vecNormSq (A *ᵥ vecGrad Ψ (y - s • z)))) := by
  have h := ((hpot d χ hd hχ).2.2 none Lo 0 0 Ψ 0 (fun _ h => by simp at h) hLo
    (by simp [IsSkewMat]) (fun _ => rfl) contDiff_const HasCompactSupport.zero hΨ contDiff_const
    (fun g _ _ => by simp)).2.2.2.2.2.2 A y hA
  refine h.1.trans (lintegral_mono fun z => ?_)
  change ENNReal.ofReal (meanKernel χ Lo z) * _ ≤ ENNReal.ofReal (meanKernel χ Lo z) * _
  rcases eq_or_ne (meanKernel χ Lo z) 0 with h0 | h0
  · simp [h0]
  refine mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_) _
  exact (MeanPotential.abs_vecDot_le _ _).trans
    (mul_le_mul_of_nonneg_right (hB z h0) (Real.sqrt_nonneg _))

/-- The bound for `A⁻¹ σ A⁻¹ ν`, `σ` the skew potential of a smooth divergence free field. -/
theorem sqrt_skew_le (hpot : MeanPotential.Stmt) (hd : 2 ≤ d) {χ : Vec d → ℝ} (hχ : IsBump χ)
    {Lo A : Mat d} (hLo : Lo.PosDef) (hA : A.PosDef) {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D)
    (hdiv : IsDivFree D) {B : ℝ}
    (hB : ∀ z, meanKernel χ Lo z ≠ 0 → √(vecNormSq (A⁻¹ *ᵥ z)) ≤ B) (y ν : Vec d)
    (hν : vecNormSq ν = 1) :
    ENNReal.ofReal (√(vecNormSq ((A⁻¹ * skewPotential χ Lo D y * A⁻¹) *ᵥ ν))) ≤
      2 * ∫⁻ z, ENNReal.ofReal (meanKernel χ Lo z) * ∫⁻ s in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (B * √(vecNormSq (A⁻¹ *ᵥ D (y - s • z)))) := by
  have h := ((hpot d χ hd hχ).2.2 none Lo 0 0 0 D (fun _ h => by simp at h) hLo
    (by simp [IsSkewMat]) (fun _ => rfl) contDiff_const HasCompactSupport.zero
    (LipschitzWith.const 0).locallyLipschitz hD hdiv).2.2.2.2.2.2 A y hA
  have e : driftField χ none 0 (vecGrad (0 : Vec d → ℝ)) D = D := by
    funext x
    simp [driftField, optMean]
  have h2 := h.2
  rw [e] at h2
  have h3 : √(vecNormSq ((A⁻¹ * skewPotential χ Lo D y * A⁻¹) *ᵥ ν)) ≤
      opNorm (A⁻¹ * skewPotential χ Lo D y * A⁻¹) := by
    refine (LocalMin.sqrt_vecNormSq_mulVec_le _ _).trans_eq ?_
    rw [hν, Real.sqrt_one, mul_one]
  refine (ENNReal.ofReal_le_ofReal h3).trans (h2.trans (mul_le_mul_right
    (lintegral_mono fun z => ?_) 2))
  change ENNReal.ofReal (meanKernel χ Lo z) * _ ≤ ENNReal.ofReal (meanKernel χ Lo z) * _
  rcases eq_or_ne (meanKernel χ Lo z) 0 with h0 | h0
  · simp [h0]
  exact mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hB z h0) (Real.sqrt_nonneg _))) _

/-- The derivatives of `A⁻¹ σ A⁻¹ ν` fall on the field. -/
theorem coordDeriv_skew_mulVec {χ : Vec d → ℝ} (hχ : IsBump χ) {Lo : Mat d} (hLo : Lo.PosDef)
    (A : Mat d) {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D) (M : Mat d) {k : ℕ}
    (j : Fin k → Fin d) (y ν : Vec d) :
    coordDeriv M j (fun y' => (A⁻¹ * skewPotential χ Lo D y' * A⁻¹) *ᵥ ν) y =
      (A⁻¹ * skewPotential χ Lo (coordDeriv M j D) y * A⁻¹) *ᵥ ν := by
  have hu : IsUnit Lo.det := isUnit_iff_ne_zero.2 hLo.det_pos.ne'
  have hb := InBall.of_isBump hχ
  have hc := hχ.contDiff.continuous
  let T : (Fin d → Fin d → ℝ) →ₗ[ℝ] Vec d :=
    { toFun := fun m => (A⁻¹ * Matrix.of m * A⁻¹) *ᵥ ν
      map_add' := fun m m' => by
        rw [show Matrix.of (m + m') = Matrix.of m + Matrix.of m' from rfl, Matrix.mul_add,
          Matrix.add_mul, add_mulVec]
      map_smul' := fun t m => by
        rw [show Matrix.of (t • m) = t • Matrix.of m from rfl, Matrix.mul_smul, smul_mul,
          smul_mulVec, RingHom.id_apply] }
  let T' := LinearMap.toContinuousLinearMap T
  let s : Vec d → Fin d → Fin d → ℝ := fun y a b => skewPotential χ Lo D y a b
  have hs : ContDiff ℝ ∞ s := contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
    contDiff_skewPotential hc hb hu hD a b
  have e1 : coordDeriv M j s y =
      fun a b => skewPotential χ Lo (coordDeriv M j D) y a b := by
    funext a b
    have h1 := coordDeriv_clm M j hs
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) a)) y
    exact h1.symm.trans (coordDeriv_skewPotential hc hb hu hD M j y a b)
  have h2 := coordDeriv_clm M j hs T' y
  rw [e1] at h2
  exact h2

/-! ## The two second moments -/

section Moments

variable (hpot : MeanPotential.Stmt) (hker : KernelDerivative.Stmt) (hd : 2 ≤ d)
  {χ : Vec d → ℝ} (hχ : IsBump χ) {Q : Measure Ω} [SFinite Q] {Φ : Ω → Vec d → ℝ}
  (hΦ : ∀ x, LocallyLipschitz (Φ x))
  (hF : Measurable (Function.uncurry fun x => vecGrad (Φ x)))
  {Li Lo A M : Mat d} (hLi : Li.PosDef) (hLo : Lo.PosDef) (hA : A.PosDef)
  {B m : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, meanKernel χ Lo z ≠ 0 → √(vecNormSq (A⁻¹ *ᵥ z)) ≤ B)
  (hm : ∀ a b, |(Li⁻¹ * M) a b| ≤ m) {k : ℕ} (j : Fin k → Fin d) (y : Vec d) {N : ℝ≥0∞}

include hpot hker hd hχ hΦ hF hLi hLo hA hB0 hB hm

/-- The second moment of `∂_M^α (I - P_{Lo}) P_{Li} Φ`. -/
theorem lintegral_sq_coordDeriv_meanDiff_le
    (hN : ∀ (l : Fin k → Fin d) (w : Vec d), ∫⁻ x, ENNReal.ofReal (vecNormSq
      (A *ᵥ kernelMean (coordDeriv 1 l χ) Li (vecGrad (Φ x)) w)) ∂Q ≤ N) :
    ∫⁻ x, ENNReal.ofReal
        (coordDeriv M j (meanDiff χ (some Li) Lo (Φ x)) y ^ 2) ∂Q ≤
      ENNReal.ofReal ((B * (d * m) ^ k) ^ 2) * N := by
  have hui : IsUnit Li.det := isUnit_iff_ne_zero.2 hLi.det_pos.ne'
  have huo : IsUnit Lo.det := isUnit_iff_ne_zero.2 hLo.det_pos.ne'
  have hc := hχ.contDiff.continuous
  have hb := InBall.of_isBump hχ
  obtain ⟨coef, hcoef⟩ : ∃ coef : (Fin k → Fin d) → ℝ,
    coef = fun l => ∏ i, (Li⁻¹ * M) (l i) (j i) := ⟨_, rfl⟩
  have hcsum : ∑ l, |coef l| ≤ (d * m) ^ k := by rw [hcoef]; exact sum_abs_prod_le hm j
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → Fin d) → Ω → Vec d → ℝ, g = fun l x w =>
    √(vecNormSq (A *ᵥ kernelMean (coordDeriv 1 l χ) Li (vecGrad (Φ x)) w)) := ⟨_, rfl⟩
  have hgm : ∀ l, Measurable fun q : Ω × Vec d => g l q.1 q.2 := by
    intro l
    rw [hg]
    have h1 := measurable_kernelMean_uncurry (contDiff_derivKernel hχ l).continuous Li hF
    have h2 : Continuous fun v : Vec d => √(vecNormSq (A *ᵥ v)) := by
      have h3 : Continuous fun v : Vec d => A *ᵥ v :=
        (LinearMap.toContinuousLinearMap (mulVecLin A)).continuous
      unfold vecNormSq vecDot
      fun_prop
    exact h2.measurable.comp h1
  obtain ⟨G, hGdef⟩ : ∃ G : Ω → Vec d → ℝ≥0∞,
    G = fun x w => ENNReal.ofReal (B * ∑ l, |coef l| * g l x w) := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    rw [hGdef]
    exact (measurable_const.mul (Finset.measurable_fun_sum _ fun l _ =>
      measurable_const.mul (hgm l))).ennreal_ofReal
  have hpt : ∀ x, ENNReal.ofReal |coordDeriv M j (meanDiff χ (some Li) Lo (Φ x)) y| ≤
      1 * ∫⁻ z, ENNReal.ofReal (meanKernel χ Lo z) *
        ∫⁻ s in Set.Icc (0 : ℝ) 1, G x (y - s • z) := by
    intro x
    have hFx : LocallyIntegrable (vecGrad (Φ x)) := MeanPotential.locallyIntegrable_vecGrad (hΦ x)
    set f : Vec d → ℝ := kernelMean χ Li (Φ x) with hf
    have hfs : ContDiff ℝ ∞ f := ((hpot d χ hd hχ).2.1 Li hLi (Φ x) (hΦ x)).1
    set Ψ := coordDeriv M j f with hΨ
    have hΨs : ContDiff ℝ ∞ Ψ := contDiff_coordDeriv M j hfs
    have hPs : ContDiff ℝ ∞ (kernelMean χ Lo f) := contDiff_kernelMean hc hb huo hfs
    have e1 : coordDeriv M j (meanDiff χ (some Li) Lo (Φ x)) y = meanDiff χ none Lo Ψ y := by
      have e0 : meanDiff χ (some Li) Lo (Φ x) = fun w => f w - kernelMean χ Lo f w := rfl
      rw [e0, coordDeriv_eq_apply M j (hfs.sub hPs),
        fun_iteratedFDeriv_sub_apply (hfs.contDiffAt.of_le (by exact_mod_cast le_top))
          (hPs.contDiffAt.of_le (by exact_mod_cast le_top)),
        _root_.sub_apply, ← coordDeriv_eq_apply M j hfs, ← coordDeriv_eq_apply M j hPs,
        coordDeriv_kernelMean hc hb huo hfs]
      rfl
    have e2 : ∀ w, vecGrad Ψ w =
        ∑ l, coef l • kernelMean (coordDeriv 1 l χ) Li (vecGrad (Φ x)) w := by
      intro w
      simp only [hcoef]
      rw [← coordDeriv_kernelMean_eq_sum hker (by omega) hχ hLi hFx M j w]
      funext i
      have hg' : ContDiff ℝ ∞ (kernelMean χ Li (vecGrad (Φ x))) :=
        MeanPotential.contDiff_kernelMean hχ hLi hFx
      have h1 : (fun v => fderiv ℝ f v (Pi.single i 1)) =
          fun v => kernelMean χ Li (vecGrad (Φ x)) v i := by
        funext v
        exact congrFun (((hpot d χ hd hχ).2.1 Li hLi (Φ x) (hΦ x)).2 v) i
      change fderiv ℝ Ψ w (Pi.single i 1) = _
      rw [hΨ, fderiv_coordDeriv M _ j hfs, h1]
      exact coordDeriv_clm M j hg'
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) w
    rw [e1, one_mul]
    refine (abs_meanDiff_le hpot hd hχ hLo hA
      (hΨs.of_le (m := 1) (by exact_mod_cast le_top)).locallyLipschitz hB y).trans
      (lintegral_mono fun z => mul_le_mul_right (lintegral_mono fun s => ?_) _)
    rw [hGdef]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [e2, mulVec_sum]
    simp only [mulVec_smul]
    simp only [hg, LocalMin.sqrt_vecNormSq, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have hE : ∀ w, ∫⁻ x, G x w ^ 2 ∂Q ≤ ENNReal.ofReal ((B * (d * m) ^ k) ^ 2) * N := by
    intro w
    rw [hGdef]
    refine lintegral_sq_sum_le (fun l => |coef l|) (fun l => abs_nonneg _)
      (g := fun l x => g l x w)
      (fun l => (hgm l).comp (measurable_id.prodMk measurable_const :
        Measurable fun x : Ω => (x, w)))
      (fun l x => by rw [hg]; exact Real.sqrt_nonneg _) hB0 hcsum fun l => ?_
    refine (lintegral_congr fun x => ?_).trans_le (hN l w)
    simp only [hg]
    rw [Real.sq_sqrt (vecNormSq_nonneg _)]
  have h := lintegral_sq_le_of_avg hχ hLo (Q := Q) hGm y
    (X := fun x => ENNReal.ofReal |coordDeriv M j (meanDiff χ (some Li) Lo (Φ x)) y|)
    ENNReal.one_ne_top (Filter.Eventually.of_forall hpt) (Filter.Eventually.of_forall hE)
  rw [one_pow, one_mul] at h
  refine (lintegral_congr fun x => ?_).trans_le h
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The second moment of `∂_M^α (A⁻¹ σ A⁻¹ ν)` for the difference `(I - P_{Lo}) P_{Li}`. -/
theorem meanNormSq_coordDeriv_skew_le {J : Ω → Vec d → Vec d}
    (hJs : ∀ x, ContDiff ℝ ∞ (J x)) (hJm : Measurable (Function.uncurry J))
    (hdiv : ∀ᵐ x ∂Q, IsDivFree (J x)) {K' : Mat d} (hK' : IsSkewMat K') (ν : Vec d)
    (hν : vecNormSq ν = 1)
    (hN : ∀ (l : Fin k → Fin d) (w : Vec d), ∫⁻ x, ENNReal.ofReal (vecNormSq
      (A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ) Li
        (fun v => J x v - K' *ᵥ vecGrad (Φ x) v) w)) ∂Q ≤ N) :
    ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv M j (fun y' =>
        (A⁻¹ * skewPotential χ Lo (driftField χ (some Li) K' (vecGrad (Φ x)) (J x)) y' * A⁻¹)
          *ᵥ ν) y)) ∂Q ≤
      ENNReal.ofReal ((2 * B * (d * m) ^ k) ^ 2) * N := by
  obtain ⟨coef, hcoef⟩ : ∃ coef : (Fin k → Fin d) → ℝ,
    coef = fun l => ∏ i, (Li⁻¹ * M) (l i) (j i) := ⟨_, rfl⟩
  have hcsum : ∑ l, |coef l| ≤ (d * m) ^ k := by rw [hcoef]; exact sum_abs_prod_le hm j
  obtain ⟨H, hH⟩ : ∃ H : Ω → Vec d → Vec d,
    H = fun x v => J x v - K' *ᵥ vecGrad (Φ x) v := ⟨_, rfl⟩
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Continuous fun v : Vec d => K' *ᵥ v :=
      (LinearMap.toContinuousLinearMap (mulVecLin K')).continuous
    rw [hH]
    exact hJm.sub (h1.measurable.comp hF)
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → Fin d) → Ω → Vec d → ℝ, g = fun l x w =>
    √(vecNormSq (A⁻¹ *ᵥ kernelMean (coordDeriv 1 l χ) Li (H x) w)) := ⟨_, rfl⟩
  have hgm : ∀ l, Measurable fun q : Ω × Vec d => g l q.1 q.2 := by
    intro l
    rw [hg]
    have h1 := measurable_kernelMean_uncurry (contDiff_derivKernel hχ l).continuous Li hHm
    have h2 : Continuous fun v : Vec d => √(vecNormSq (A⁻¹ *ᵥ v)) := by
      have h3 : Continuous fun v : Vec d => A⁻¹ *ᵥ v :=
        (LinearMap.toContinuousLinearMap (mulVecLin A⁻¹)).continuous
      unfold vecNormSq vecDot
      fun_prop
    exact h2.measurable.comp h1
  obtain ⟨G, hGdef⟩ : ∃ G : Ω → Vec d → ℝ≥0∞,
    G = fun x w => ENNReal.ofReal (B * ∑ l, |coef l| * g l x w) := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    rw [hGdef]
    exact (measurable_const.mul (Finset.measurable_fun_sum _ fun l _ =>
      measurable_const.mul (hgm l))).ennreal_ofReal
  obtain ⟨X, hXdef⟩ : ∃ X : Ω → ℝ≥0∞, X = fun x => ENNReal.ofReal (√(vecNormSq
      (coordDeriv M j (fun y' => (A⁻¹ * skewPotential χ Lo
        (driftField χ (some Li) K' (vecGrad (Φ x)) (J x)) y' * A⁻¹) *ᵥ ν) y))) := ⟨_, rfl⟩
  have hpt : ∀ᵐ x ∂Q, X x ≤ 2 * ∫⁻ z, ENNReal.ofReal (meanKernel χ Lo z) *
      ∫⁻ s in Set.Icc (0 : ℝ) 1, G x (y - s • z) := by
    filter_upwards [hdiv] with x hx
    have hFx : LocallyIntegrable (vecGrad (Φ x)) := MeanPotential.locallyIntegrable_vecGrad (hΦ x)
    have hJx : LocallyIntegrable (J x) := (hJs x).continuous.locallyIntegrable
    have hHx : LocallyIntegrable (H x) := by
      have h1 : LocallyIntegrable fun v => K' *ᵥ vecGrad (Φ x) v := by
        refine fun p => ?_
        obtain ⟨s, hs, hi⟩ := hFx p
        exact ⟨s, hs,
          (LinearMap.toContinuousLinearMap (mulVecLin K')).integrable_comp hi⟩
      rw [hH]
      exact hJx.sub h1
    obtain ⟨D, hD⟩ : ∃ D, D = driftField χ (some Li) K' (vecGrad (Φ x)) (J x) := ⟨_, rfl⟩
    have eD : D = kernelMean χ Li (H x) := by rw [hD, hH]; rfl
    have hDs : ContDiff ℝ ∞ D := by
      rw [eD]; exact MeanPotential.contDiff_kernelMean hχ hLi hHx
    have hDdiv : IsDivFree D := by
      rw [hD] at hDs ⊢
      have h1 := ((hpot d χ hd hχ).2.2 (some Li) Lo K' 0 (Φ x) (J x)
        (fun L h => by cases h; exact hLi) hLo hK' (fun h => by simp at h) contDiff_const
        HasCompactSupport.zero (hΦ x) (hJs x) hx).2.2.2.1
      exact isDivFree_of_divergence hDs h1
    have e2 : ∀ w, coordDeriv M j D w =
        ∑ l, coef l • kernelMean (coordDeriv 1 l χ) Li (H x) w := by
      intro w
      rw [eD]
      simp only [hcoef]
      exact coordDeriv_kernelMean_eq_sum hker (by omega) hχ hLi hHx M j w
    have e3 := coordDeriv_skew_mulVec hχ hLo A hDs M j y ν
    rw [hD] at e3
    simp only [hXdef]
    rw [e3, ← hD]
    refine (sqrt_skew_le hpot hd hχ hLo hA (contDiff_coordDeriv M j hDs)
      (hDdiv.coordDeriv hDs M j) hB y ν hν).trans (mul_le_mul_right
      (lintegral_mono fun z => mul_le_mul_right (lintegral_mono fun s => ?_) _) 2)
    rw [hGdef]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [e2, mulVec_sum]
    simp only [mulVec_smul]
    simp only [hg, LocalMin.sqrt_vecNormSq, WithLp.toLp_sum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have hE : ∀ w, ∫⁻ x, G x w ^ 2 ∂Q ≤ ENNReal.ofReal ((B * (d * m) ^ k) ^ 2) * N := by
    intro w
    rw [hGdef]
    refine lintegral_sq_sum_le (fun l => |coef l|) (fun l => abs_nonneg _)
      (g := fun l x => g l x w)
      (fun l => (hgm l).comp (measurable_id.prodMk measurable_const :
        Measurable fun x : Ω => (x, w)))
      (fun l x => by rw [hg]; exact Real.sqrt_nonneg _) hB0 hcsum fun l => ?_
    refine (lintegral_congr fun x => ?_).trans_le (hN l w)
    simp only [hg, hH]
    rw [Real.sq_sqrt (vecNormSq_nonneg _)]
  have h := lintegral_sq_le_of_avg hχ hLo (Q := Q) hGm y (X := X) (by simp) hpt
    (Filter.Eventually.of_forall hE)
  have e3 : (2 : ℝ≥0∞) ^ 2 * (ENNReal.ofReal ((B * (d * m) ^ k) ^ 2) * N) =
      ENNReal.ofReal ((2 * B * (d * m) ^ k) ^ 2) * N := by
    rw [← mul_assoc, show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal (2 ^ 2) by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  rw [e3] at h
  refine (lintegral_congr fun x => ?_).trans_le h
  rw [hXdef]
  simp only
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq_nonneg _)]

end Moments

end HDHC.DiffCost
