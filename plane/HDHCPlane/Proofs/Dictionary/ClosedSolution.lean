import HDHCPlane.Proofs.Dictionary.WeakNormPairing
import HDHC.Bridge.Basic
import Homogenization.Sobolev.CubeEmbedding.Extension
import HCPoly.Analytic.WeightedEnergy

/-!
# Solutions on the open ellipse are solutions on the closed ellipsoid

Target `HDHC.Plane.ClosedSolution.Stmt` (items T5 (b), (c) and the glue of I5). The smooth
approximants of `w ∈ H¹(E_r)` are the dilated mollifications of `CoarseGraining`
(`convexApproxSmoothH1`); they give both `H¹_𝐚` membership and, by integration by parts on the whole
plane, the weak gradient on the closed set. The equation is extended to tests supported in the
closed set by dilating the test function.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HDHC.Plane

noncomputable section

/-! ## Norms of a difference that tends to zero in `L²` -/

private theorem tendsto_lintegral_abs {μ : Measure (Vec 2)} [IsFiniteMeasure μ]
    {f : ℕ → Vec 2 → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |f n x| ∂μ) atTop (𝓝 0) := by
  have h1 : ∀ n, ∫⁻ x, ENNReal.ofReal |f n x| ∂μ = eLpNorm (f n) 1 μ := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm (hf n)]
    exact lintegral_congr fun x => (Real.enorm_eq_ofReal_abs _).symm
  have h2 : Tendsto (fun n => eLpNorm (f n) 2 μ *
      μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const h
      (b := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    rwa [zero_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => bot_le) fun n => ?_
  rw [h1]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hf n)

private theorem lintegral_sq_eq_eLpNorm_sq {μ : Measure (Vec 2)} {f : Vec 2 → ℝ}
    (hf : MemLp f 2 μ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (f := f) two_ne_zero
    hf.aestronglyMeasurable
  norm_num at h
  rw [h]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem tendsto_lintegral_vecNormSq {μ : Measure (Vec 2)} {F : ℕ → Vec 2 → Vec 2}
    (hF : ∀ n i, MemLp (fun x => F n x i) 2 μ)
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun x => F n x i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (vecNormSq (F n x)) ∂μ) atTop (𝓝 0) := by
  have h1 : ∀ n, ∫⁻ x, ENNReal.ofReal (vecNormSq (F n x)) ∂μ =
      ∑ i, eLpNorm (fun x => F n x i) 2 μ ^ 2 := by
    intro n
    simp only [← lintegral_sq_eq_eLpNorm_sq (hF n _)]
    rw [← lintegral_finsetSum' _ fun i _ =>
      ((hF n i).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    simp only [vecNormSq, vecDot, pow_two]
  simp only [h1]
  have h2 := tendsto_finsetSum Finset.univ
    fun i (_ : i ∈ Finset.univ) => ENNReal.Tendsto.pow (n := 2) (h i)
  simpa using h2

/-! ## The weak gradient on the closed ellipsoid -/

private theorem hasWeakGradientOn_closed {E V : Set (Vec 2)}
    (hrestr : volume.restrict V = volume.restrict E) (w : H1Function E) {v : ℕ → Vec 2 → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n)) (hv2 : ∀ n, MemLp (v n) 2 (volume.restrict E))
    (hvD : ∀ n i, MemLp (fun x => grad (v n) x i) 2 (volume.restrict E))
    (hlim : Tendsto (fun n => eLpNorm (fun x => v n x - w.toFun x) 2 (volume.restrict E))
      atTop (𝓝 0))
    (hlimD : ∀ i, Tendsto (fun n => eLpNorm (fun x => grad (v n) x i - w.grad x i) 2
      (volume.restrict E)) atTop (𝓝 0)) :
    Homogenization.HasWeakGradientOn V w.toFun w.grad := by
  intro i φ hφ hφc hφs
  have hφ2 : MemLp φ 2 (volume.restrict E) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφ2 : MemLp (fun x => (fderiv ℝ φ x) (Pi.single i 1)) 2 (volume.restrict E) :=
    P1.memLp_grad_of_contDiff hφ hφc _ i
  have hb : Homogenization.basisVec i = (Pi.single i 1 : Vec 2) := by
    funext j
    simp [Pi.single_apply]
  rw [hb]
  change ∫ x in V, w.toFun x * (fderiv ℝ φ x) (Pi.single i 1) =
    -∫ x in V, w.grad x i * φ x
  rw [hrestr]
  have hn : ∀ n, ∫ x in E, v n x * (fderiv ℝ φ x) (Pi.single i 1) =
      -∫ x in E, grad (v n) x i * φ x := by
    intro n
    have h1 : ∀ x, x ∉ V → v n x * (fderiv ℝ φ x) (Pi.single i 1) = 0 := by
      intro x hx
      have h : fderiv ℝ φ x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun h => hx (hφs h)
      simp [h]
    have h2 : ∀ x, x ∉ V → grad (v n) x i * φ x = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), mul_zero]
    rw [← hrestr, setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]
    have hcv : Continuous (v n) := (hv n).continuous
    have hdv : Continuous fun x => (fderiv ℝ (v n) x) (Pi.single i 1) :=
      ((hv n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdv.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      ((hcv.mul hdφ).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ _).mul_left)
      ((hcv.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hv n).differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
  have h1 := P1.tendsto_integral_mul_of_tendsto_eLpNorm hv2 w.memL2 hdφ2 hlim
  have h2 := (P1.tendsto_integral_mul_of_tendsto_eLpNorm (fun n => hvD n i) (w.gradMemL2 i) hφ2
    (hlimD i)).neg
  exact tendsto_nhds_unique (h1.congr hn) h2

/-! ## The equation on the closed ellipsoid -/

private theorem isWeakSolutionOn_closed {E V : Set (Vec 2)} (a : CoeffSpace 2)
    (hrestr : volume.restrict V = volume.restrict E) (hEm : MeasurableSet E)
    (hEb : Bornology.IsBounded E) (hstar : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ x ∈ V, t • x ∈ E)
    (w : H1Function E) (hw : IsWeakSol a.field E w.grad) :
    Homogenization.HighContrast.IsWeakSolutionOn a.field V w.grad := by
  intro φ hφ
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  set f : Vec 2 → Vec 2 := fun x => matVecMul (a.field x) (w.grad x) with hf
  have hf2 : MemLp f 2 (volume.restrict E) := P1.memLp_coeff_mul a hEm hEb w.memLp_grad
  change IntegrableOn (fun x => vecDot (grad φ x) (f x)) V volume ∧
    ∫ x in V, vecDot (grad φ x) (f x) = 0
  unfold IntegrableOn
  rw [hrestr]
  have hD : MemLp (grad φ) 2 (volume.restrict E) :=
    memLp_pi_iff.2 (P1.memLp_grad_of_contDiff hφ.contDiff hφ.hasCompactSupport _)
  refine ⟨P1.integrable_vecDot hD hf2, ?_⟩
  set t : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with ht
  have ht0 : ∀ n, 0 < t n := fun n => by
    have h : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    simp only [ht]
    linarith
  have ht1 : ∀ n, t n < 1 := fun n => by
    have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [ht]
    linarith
  have htlim : Tendsto t atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    simp [ht]
  set ψ : ℕ → Vec 2 → ℝ := fun n x => φ ((t n)⁻¹ • x) with hψ
  have hψt : ∀ n, IsLocalTest E (ψ n) := by
    intro n
    have hsupp : tsupport (ψ n) ⊆ (fun x => t n • x) '' tsupport φ := by
      refine closure_minimal (fun x hx => ?_)
        ((hφ.hasCompactSupport.image (continuous_const_smul (t n))).isClosed)
      exact ⟨(t n)⁻¹ • x, subset_closure hx, smul_inv_smul₀ (ht0 n).ne' x⟩
    refine ⟨hφ.contDiff.comp (contDiff_const_smul _), ?_, ?_⟩
    · exact (hφ.hasCompactSupport.image (continuous_const_smul (t n))).of_isClosed_subset
        (isClosed_tsupport _) hsupp
    · refine hsupp.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hstar _ (ht0 n).le (ht1 n) y (hφ.tsupport_subset hy)
  have hgrad : ∀ n x, grad (ψ n) x = (t n)⁻¹ • grad φ ((t n)⁻¹ • x) := by
    intro n x
    funext i
    change (fderiv ℝ (fun y => φ ((t n)⁻¹ • y)) x) (Pi.single i 1) = _
    rw [fderiv_comp_smul]
    rfl
  have hzero : ∀ n, ∫ x in E, vecDot (f x) (grad (ψ n) x) = 0 := fun n => hw (ψ n) (hψt n)
  -- Dominated convergence.
  have hφ1 : ContDiff ℝ (⊤ : ℕ∞) φ := hφ.contDiff
  have hcD : ∀ i, Continuous fun x => grad φ x i := fun i =>
    (hφ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbd : ∀ i, ∃ C, ∀ x, ‖grad φ x i‖ ≤ C := fun i =>
    (hcD i).bounded_above_of_compact_support (hφ.hasCompactSupport.fderiv_apply ℝ _)
  choose C hC using hbd
  have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i 0)
  have hlim : Tendsto (fun n => ∫ x in E, vecDot (f x) (grad (ψ n) x)) atTop
      (𝓝 (∫ x in E, vecDot (grad φ x) (f x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ∑ i, ‖f x i‖ * (2 * C i)) (fun n => ?_) ?_ (fun n => ?_) ?_
    · have h := memLp_pi_iff.2 (P1.memLp_grad_of_contDiff (hψt n).contDiff
        (hψt n).hasCompactSupport (volume.restrict E))
      exact (P1.integrable_vecDot (f := f) (g := grad (ψ n)) hf2 h).aestronglyMeasurable
    · refine integrable_finsetSum _ fun i _ => ?_
      exact (((hf2.eval i).integrable one_le_two).norm).mul_const _
    · have h2 : (t n)⁻¹ ≤ 2 := by
        have h3 : 1 / 2 ≤ t n := by
          have h4 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
          simp only [ht]
          linarith
        have h5 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h3
        norm_num at h5 ⊢
        exact h5
      refine Eventually.of_forall fun x => ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, hgrad, Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 (ht0 n).le)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h2 (hC i _) (norm_nonneg _) zero_le_two) (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have e : vecDot (grad φ x) (f x) = ∑ i, f x i * ((1 : ℝ)⁻¹ * grad φ ((1 : ℝ)⁻¹ • x) i) := by
        simp only [inv_one, one_smul, one_mul, vecDot, mul_comm]
      rw [e]
      simp only [vecDot, hgrad, Pi.smul_apply, smul_eq_mul]
      refine tendsto_finsetSum _ fun i _ => ?_
      have hi : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) := htlim.inv₀ one_ne_zero
      exact tendsto_const_nhds.mul
        (hi.mul (((hcD i).tendsto _).comp (hi.smul_const x)))
  exact tendsto_nhds_unique hlim (by simp only [hzero]; exact tendsto_const_nhds)

/-! ## The statement -/

theorem ClosedSolution.proof : ClosedSolution.Stmt := by
  intro a abar r hs hr w hw
  have hrestr := P1.volume_restrict_ellipsoid (abar := abar) hs hr
  have hstar : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ x ∈ Homogenization.HighContrast.ellipsoid abar r,
      t • x ∈ ellipse (shape (symmPart abar)) 0 r := fun t ht0 ht1 x hx =>
    P1.smul_mem_ellipse_of_mem_ellipsoid hs hr ht0 ht1 hx
  have hEm : MeasurableSet (ellipse (shape (symmPart abar)) 0 r) := P1.measurableSet_ellipse _ _ _
  have hEb : Bornology.IsBounded (ellipse (shape (symmPart abar)) 0 r) := P1.isBounded_ellipse hs r
  have hEc : Homogenization.IsOpenBoundedConvexDomain (ellipse (shape (symmPart abar)) 0 r) :=
    P1.isOpenBoundedConvexDomain_ellipse hs r
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (P1.isOpen_ellipse _ 0 r) 0
    (P1.zero_mem_ellipse (shape (symmPart abar)) hr)
  generalize ellipse (shape (symmPart abar)) 0 r = E at w hw hrestr hstar hEm hEb hEc hball ⊢
  generalize Homogenization.HighContrast.ellipsoid abar r = V at hrestr hstar ⊢
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  have hcball : Metric.closedBall (0 : Vec 2) (ρ / 2) ⊆ E :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hρ2 : 0 < ρ / 2 := by linarith
  -- The smooth approximants.
  set u := w.toLib with hu
  set v : ℕ → Vec 2 → ℝ := fun n => Homogenization.convexApproxSmoothRepresentative E
    Homogenization.unitConvexApproxKernel u.toFun 0 (ρ / 2)
    (Homogenization.unitConvexApproxScale n) with hvd
  have hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) := fun n =>
    Homogenization.contDiff_convexApproxSmoothRepresentative (p := 2) hEm
      Homogenization.isConvexApproxKernel_unitConvexApproxKernel one_le_two u.memL2 hρ2
      (Homogenization.H1Function.unitConvexApproxScale_pos_meanZero n)
  have hfun : ∀ n,
      (Homogenization.H1Function.convexApproxSmoothH1 hEc u 0 hρ2 n).toFun = v n := fun n =>
    Homogenization.H1Function.convexApproxSmoothH1_toFun hEc u 0 hρ2 n
  have hder : ∀ n x i,
      (Homogenization.H1Function.convexApproxSmoothH1 hEc u 0 hρ2 n).grad x i = grad (v n) x i := by
    intro n x i
    rw [Homogenization.H1Function.convexApproxSmoothH1_grad hEc u 0 hρ2 n]
    rfl
  have hv2 : ∀ n, MemLp (v n) 2 (volume.restrict E) := fun n =>
    hfun n ▸ (Homogenization.H1Function.convexApproxSmoothH1 hEc u 0 hρ2 n).memL2
  have hvD : ∀ n i, MemLp (fun x => grad (v n) x i) 2 (volume.restrict E) := by
    intro n i
    simp only [← hder]
    exact (Homogenization.H1Function.convexApproxSmoothH1 hEc u 0 hρ2 n).gradMemL2 i
  have hlim : Tendsto (fun n => eLpNorm (fun x => v n x - w.toFun x) 2 (volume.restrict E))
      atTop (𝓝 0) := by
    have h := Homogenization.tendsto_eLpNorm_convexApproxSmoothH1 hEc u hρ2 hcball
    simp only [hfun] at h
    exact h
  have hlimD : ∀ i, Tendsto (fun n => eLpNorm (fun x => grad (v n) x i - w.grad x i) 2
      (volume.restrict E)) atTop (𝓝 0) := by
    intro i
    have h := Homogenization.tendsto_eLpNorm_grad_convexApproxSmoothH1 hEc u hρ2 hcball i
    simp only [hder] at h
    exact h
  have hweak := hasWeakGradientOn_closed hrestr w hv hv2 hvD hlim hlimD
  refine ⟨⟨?_, hweak, v, hv, ?_, ?_⟩, isWeakSolutionOn_closed a hrestr hEm hEb hstar w hw⟩
  · rw [hrestr]
    exact ⟨w.memL2.aestronglyMeasurable, fun i => (w.gradMemL2 i).aestronglyMeasurable⟩
  all_goals
    obtain ⟨lam, Lam, hlam, hle, hell⟩ := P1.exists_elliptic_of_isBounded a hEm hEb
    set F : ℕ → Vec 2 → Vec 2 := fun n x =>
      Homogenization.HighContrast.smoothGrad (v n) x - w.grad x with hF
    have hF2 : ∀ n i, MemLp (fun x => F n x i) 2 (volume.restrict E) := fun n i =>
      (hvD n i).sub (w.gradMemL2 i)
    have hFlim : Tendsto (fun n => ∫⁻ x in E, ENNReal.ofReal (vecNormSq (F n x))) atTop (𝓝 0) :=
      tendsto_lintegral_vecNormSq hF2 hlimD
  · -- the `H¹_s` part
    obtain ⟨M, hM0, hM⟩ := P1.exists_entry_bound a hEm hEb
    have h1 : Tendsto (fun n => (∫⁻ x in V, ENNReal.ofReal |v n x - w.toFun x|) ^ 2) atTop
        (𝓝 0) := by
      have h := tendsto_lintegral_abs (μ := volume.restrict E)
        (fun n => ((hv2 n).sub w.memL2).aestronglyMeasurable) hlim
      have h' := ENNReal.Tendsto.pow (n := 2) h
      rw [zero_pow two_ne_zero] at h'
      rw [hrestr]
      exact h'
    have h2 : Tendsto (fun n => Homogenization.HighContrast.sEnergyOn a.field V (F n)) atTop
        (𝓝 0) := by
      have h3 : Tendsto (fun n => ENNReal.ofReal (2 * M) *
          ∫⁻ x in E, ENNReal.ofReal (vecNormSq (F n x))) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * M)) hFlim
          (Or.inr ENNReal.ofReal_ne_top)
        rwa [mul_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun n => bot_le) fun n => ?_
      unfold Homogenization.HighContrast.sEnergyOn
      rw [hrestr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hM] with x hx
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change vecDot (F n x) (matVecMul (symmPart (a.field x)) (F n x)) ≤ _
      rw [P1.vecDot_symmPart_self]
      simp only [vecDot, matVecMul, vecNormSq, Fin.sum_univ_two]
      have key : ∀ i j, F n x i * (a.field x i j * F n x j) ≤
          M * (|F n x i| * |F n x j|) := by
        intro i j
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (hx i j) (by positivity)
      have h00 := key 0 0
      have h01 := key 0 1
      have h10 := key 1 0
      have h11 := key 1 1
      have hsq := mul_nonneg hM0 (sq_nonneg (|F n x 0| - |F n x 1|))
      rw [← abs_mul_abs_self (F n x 0), ← abs_mul_abs_self (F n x 1)]
      nlinarith
    have h := h1.add h2
    rw [add_zero] at h
    exact h
  · -- the skew flux part
    obtain ⟨M, hM0, hM⟩ := P1.exists_entry_bound a hEm hEb
    set G : ℕ → ℝ := fun n => ∑ i, ∫ x in E, F n x i ^ 2 with hG
    have hG0 : Tendsto G atTop (𝓝 0) := by
      have h : ∀ i, Tendsto (fun n => ∫ x in E, F n x i ^ 2) atTop (𝓝 0) := by
        intro i
        have h := P1.tendsto_integral_sq_of_tendsto_eLpNorm (μ := volume.restrict E)
          (f := fun n x => F n x i) (g := fun _ => 0) (fun n => hF2 n i) MemLp.zero
          (by simp only [sub_zero]; exact hlimD i)
        simpa using h
      have h' := (h 0).add (h 1)
      rw [add_zero] at h'
      simpa only [hG, Fin.sum_univ_two] using h'
    -- the constant of the pairing
    set B : ℕ → ℝ := fun n => 2 * M * √(lam⁻¹) * √2 * √(G n) with hB
    have hBlim : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 0) := by
      have h := (hG0.sqrt).const_mul (2 * M * √(lam⁻¹) * √2)
      rw [Real.sqrt_zero, mul_zero] at h
      have h' := ENNReal.tendsto_ofReal h
      rw [ENNReal.ofReal_zero] at h'
      exact h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBlim
      (fun n => bot_le) fun n => ?_
    refine iSup_le fun ⟨φ, hφ, hnorm⟩ => ?_
    have hD : ∀ i, MemLp (fun x => grad φ x i) 2 (volume.restrict E) :=
      P1.memLp_grad_of_contDiff hφ.contDiff hφ.hasCompactSupport _
    have hkF : MemLp (fun x => matVecMul (skewPart (a.field x)) (F n x)) 2
        (volume.restrict E) := by
      refine memLp_pi_iff.2 fun i => ?_
      have hm : AEStronglyMeasurable (fun x => matVecMul (skewPart (a.field x)) (F n x) i)
          (volume.restrict E) := by
        simp only [matVecMul, skewPart, Fin.sum_univ_two]
        have hc := P1.aestronglyMeasurable_coeff_entry a (volume.restrict E)
          Measure.restrict_le_self
        have hk : ∀ j, AEStronglyMeasurable
            (fun x => (a.field x i j - a.field x j i) / 2) (volume.restrict E) := fun j =>
          (((hc i j).sub (hc j i)).aemeasurable.div_const 2).aestronglyMeasurable
        exact ((hk 0).mul (hF2 n 0).aestronglyMeasurable).add
          ((hk 1).mul (hF2 n 1).aestronglyMeasurable)
      have hsum : MemLp (fun x => M * (‖F n x 0‖ + ‖F n x 1‖)) 2 (volume.restrict E) :=
        ((hF2 n 0).norm.add (hF2 n 1).norm).const_mul M
      refine MemLp.of_le hsum hm ?_
      filter_upwards [hM] with x hx
      have hk : ∀ j, ‖skewPart (a.field x) i j * F n x j‖ ≤ M * ‖F n x j‖ := by
        intro j
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 := abs_le.1 (hx i j)
        have h2 := abs_le.1 (hx j i)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> simp only [skewPart] <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [Real.norm_of_nonneg (mul_nonneg hM0 (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      simp only [matVecMul, Fin.sum_univ_two, mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hk 0) (hk 1))
    have hint : Integrable (fun x => vecDot (grad φ x)
        (matVecMul (skewPart (a.field x)) (F n x))) (volume.restrict E) :=
      P1.integrable_vecDot (memLp_pi_iff.2 hD) hkF
    -- the energy of the test function
    have hen : ∫ x in E, vecNormSq (grad φ x) ≤ lam⁻¹ := by
      have h1 : Homogenization.HighContrast.sEnergyOn a.field V
          (Homogenization.HighContrast.smoothGrad φ) ≤ 1 := le_trans le_add_self hnorm
      have h2 := Homogenization.HighContrast.lintegral_ofReal_vecNormSq_le_sEnergyOn_restrict
        (V := V) (b := a.field) (lam := lam) (Lam := Lam) (by rw [hrestr]; exact hell)
        (Homogenization.HighContrast.smoothGrad φ)
      have h3 := h2.trans h1
      rw [hrestr] at h3
      have hi : Integrable (fun x => vecNormSq (grad φ x)) (volume.restrict E) := by
        exact P1.integrable_vecDot (f := grad φ) (g := grad φ) (memLp_pi_iff.2 hD)
          (memLp_pi_iff.2 hD)
      have h4 : ∫⁻ x in E, ENNReal.ofReal
            (Homogenization.vecNormSq (Homogenization.HighContrast.smoothGrad φ x)) =
          ENNReal.ofReal (∫ x in E, vecNormSq (grad φ x)) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x => Homogenization.vecNormSq_nonneg _)).symm
      rw [h4, ← ENNReal.ofReal_mul hlam.le, ENNReal.ofReal_le_one] at h3
      rw [← one_div, le_div_iff₀ hlam, mul_comm]
      exact h3
    have hpair : ∫ x in E, vecDot (grad φ x) (matVecMul (skewPart (a.field x)) (F n x)) ≤ B n := by
      have hsq : ∀ (f : Vec 2 → ℝ), MemLp f 2 (volume.restrict E) →
          ∀ (g : Vec 2 → ℝ), MemLp g 2 (volume.restrict E) →
            ∫ x in E, |f x| * |g x| ≤ √(∫ x in E, f x ^ 2) * √(∫ x in E, g x ^ 2) := by
        intro f hf g hg
        have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict E) (f := f) (g := g)
          (p := 2) (q := 2) Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
        simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h
      have hgi : ∀ i, √(∫ x in E, grad φ x i ^ 2) ≤ √(lam⁻¹) := by
        intro i
        refine Real.sqrt_le_sqrt (le_trans ?_ hen)
        refine integral_mono (hD i).integrable_sq (P1.integrable_vecDot (f := grad φ) (g := grad φ)
          (memLp_pi_iff.2 hD) (memLp_pi_iff.2 hD)) fun x => ?_
        exact Homogenization.sq_apply_le_vecNormSq (grad φ x) i
      have hbound : ∫ x in E, vecDot (grad φ x) (matVecMul (skewPart (a.field x)) (F n x)) ≤
          ∫ x in E, ∑ i, ∑ j, M * (|grad φ x i| * |F n x j|) := by
        refine integral_mono_ae hint ?_ ?_
        · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            ((hD i).norm.integrable_mul (hF2 n j).norm).const_mul M
        filter_upwards [hM] with x hx
        unfold vecDot matVecMul
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, mul_left_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := abs_le.1 (hx i j)
        have h2 := abs_le.1 (hx j i)
        rw [abs_le]
        constructor <;> simp only [skewPart] <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hsplit : ∫ x in E, ∑ i, ∑ j, M * (|grad φ x i| * |F n x j|) =
          ∑ i, ∑ j, M * ∫ x in E, |grad φ x i| * |F n x j| := by
        have hi : ∀ i j, Integrable (fun x => M * (|grad φ x i| * |F n x j|))
            (volume.restrict E) := fun i j =>
          ((hD i).norm.integrable_mul (hF2 n j).norm).const_mul M
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hi i j]
        simp only [integral_const_mul]
      have hterm : ∀ i j, M * ∫ x in E, |grad φ x i| * |F n x j| ≤
          M * (√(lam⁻¹) * √(∫ x in E, F n x j ^ 2)) := by
        intro i j
        refine mul_le_mul_of_nonneg_left ((hsq _ (hD i) _ (hF2 n j)).trans ?_) hM0
        exact mul_le_mul_of_nonneg_right (hgi i) (Real.sqrt_nonneg _)
      refine hbound.trans (hsplit.le.trans ?_)
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
      have hroot : √(∫ x in E, F n x 0 ^ 2) + √(∫ x in E, F n x 1 ^ 2) ≤ √2 * √(G n) := by
        have h0 : 0 ≤ ∫ x in E, F n x 0 ^ 2 := integral_nonneg fun x => sq_nonneg _
        have h1 : 0 ≤ ∫ x in E, F n x 1 ^ 2 := integral_nonneg fun x => sq_nonneg _
        rw [← Real.sqrt_mul zero_le_two]
        refine Real.le_sqrt_of_sq_le ?_
        simp only [hG, Fin.sum_univ_two]
        nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1,
          sq_nonneg (√(∫ x in E, F n x 0 ^ 2) - √(∫ x in E, F n x 1 ^ 2))]
      have hc : 0 ≤ 2 * M * √(lam⁻¹) := by positivity
      have h := mul_le_mul_of_nonneg_left hroot hc
      simp only [Fin.sum_univ_two, hB]
      linarith
    unfold Homogenization.HighContrast.skewFluxPairing
    have hint' : IntegrableOn (fun x => Homogenization.vecDot
        (Homogenization.HighContrast.smoothGrad φ x)
        (Homogenization.matVecMul (Homogenization.skewPart (a.field x)) (F n x))) V volume := by
      unfold IntegrableOn
      rw [hrestr]
      exact hint
    rw [ite_eq_left hint']
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrestr]
    exact hpair

end

end HDHC.Plane
