module

public import HDHC.Defs.Foundation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sobolev functions and solenoidal fields under `x ↦ c + r x`

Helpers for `HDHC.ResponseDilation.Stmt`. For `r > 0` and `V = T⁻¹ U`, `T x = c + r x`: the pullback
`r⁻¹ u ∘ T` maps `H¹(U)` to `H¹(V)` and `H¹₀(U)` to `H¹₀(V)`, and `F ∘ T` keeps zero divergence and
zero normal trace. Averages are invariant.
-/

public section

open MeasureTheory Filter

namespace HDHC.F1

variable {d : ℕ} {U V : Set (Vec d)} {c : Vec d} {r : ℝ}

private noncomputable def affineHomeo (c : Vec d) (hr : r ≠ 0) : Vec d ≃ₜ Vec d :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft c)

private theorem measurableEmbedding_affine (c : Vec d) (hr : r ≠ 0) :
    MeasurableEmbedding fun x : Vec d => c + r • x :=
  (affineHomeo c hr).measurableEmbedding

private theorem map_restrict_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) :
    (volume.restrict V).map (fun x => c + r • x) =
      ENNReal.ofReal (r ^ d)⁻¹ • volume.restrict U := by
  have h : (volume : Measure (Vec d)).map (fun x => c + r • x) =
      ENNReal.ofReal (r ^ d)⁻¹ • volume := by
    have h1 : (fun x : Vec d => c + r • x) = (fun y => c + y) ∘ fun x => r • x := rfl
    rw [h1, ← Measure.map_map (measurable_const_add c) (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr.ne', Measure.map_smul, map_add_left_eq_self,
      Module.finrank_fin_fun, abs_of_pos (inv_pos.2 (pow_pos hr d))]
    exact (measurable_const_add c).aemeasurable
  rw [hV, ← (measurableEmbedding_affine c hr.ne').restrict_map, h, Measure.restrict_smul]

private theorem memLp_comp_affine {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun x => f (c + r • x)) 2 (volume.restrict V) := by
  have h : MemLp f 2 ((volume.restrict V).map fun x => c + r • x) := by
    rw [map_restrict_affine hr hV]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (measurableEmbedding_affine c hr.ne').measurable.aemeasurable

private theorem tendsto_eLpNorm_comp_affine {f : ℕ → Vec d → ℝ} (hr : 0 < r)
    (hV : V = (fun x => c + r • x) ⁻¹' U)
    (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict U)) atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n (c + r • x)) 2 (volume.restrict V)) atTop
      (nhds 0) := by
  have hk : ENNReal.ofReal (r ^ d)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hr d))).ne'
  have h : ∀ n, eLpNorm (fun x => f n (c + r • x)) 2 (volume.restrict V) =
      ENNReal.ofReal (r ^ d)⁻¹ ^ (1 / (2 : ENNReal)).toReal *
        eLpNorm (f n) 2 (volume.restrict U) := fun n => by
    refine ((measurableEmbedding_affine c hr.ne').eLpNorm_map_measure (g := f n) (p := 2)
      (μ := volume.restrict V)).symm.trans ?_
    rw [map_restrict_affine hr hV, eLpNorm_smul_measure_of_ne_zero hk, smul_eq_mul]
  simp only [h]
  have h2 := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal (r ^ d)⁻¹ ^ (1 / (2 : ENNReal)).toReal) hf (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top))
  rwa [mul_zero] at h2

private theorem setIntegral_comp_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (g : Vec d → ℝ) :
    ∫ x in V, g (c + r • x) = (r ^ d)⁻¹ * ∫ x in U, g x := by
  rw [← (measurableEmbedding_affine c hr.ne').integral_map, map_restrict_affine hr hV,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hr.le d)),
    smul_eq_mul]

theorem volumeAverage_comp_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (g : Vec d → ℝ) :
    volumeAverage V (fun x => g (c + r • x)) = volumeAverage U g := by
  have hk : (0 : ℝ) < (r ^ d)⁻¹ := inv_pos.2 (pow_pos hr d)
  have hvol : (volume V).toReal = (r ^ d)⁻¹ * (volume U).toReal := by
    have h := congrArg (fun μ : Measure (Vec d) => μ Set.univ) (map_restrict_affine hr hV)
    simp only [Measure.map_apply (measurableEmbedding_affine c hr.ne').measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply,
      smul_eq_mul] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le]
  rw [volumeAverage, volumeAverage, hvol, setIntegral_comp_affine hr hV, mul_inv,
    mul_mul_mul_comm, inv_mul_cancel₀ hk.ne', one_mul]

private theorem fderiv_comp_affine {f : Vec d → ℝ} (hf : Differentiable ℝ f) (c : Vec d)
    (r : ℝ) (x v : Vec d) :
    fderiv ℝ (fun y => f (c + r • y)) x v = r * fderiv ℝ f (c + r • x) v := by
  have h1 : HasFDerivAt (fun y : Vec d => c + r • y) (r • ContinuousLinearMap.id ℝ (Vec d)) x :=
    ((hasFDerivAt_id x).const_smul r).const_add c
  have h2 : HasFDerivAt (fun y => f (c + r • y))
      ((fderiv ℝ f (c + r • x)).comp (r • ContinuousLinearMap.id ℝ (Vec d))) x :=
    (hf _).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  simp

private theorem affine_inverse (hr : r ≠ 0) (x : Vec d) :
    c + r • (-(r⁻¹ • c) + r⁻¹ • x) = x := by
  rw [smul_add, smul_neg, smul_inv_smul₀ hr, smul_inv_smul₀ hr, add_neg_cancel_left]

private theorem inverse_affine (hr : r ≠ 0) (x : Vec d) :
    -(r⁻¹ • c) + r⁻¹ • (c + r • x) = x := by
  rw [smul_add, inv_smul_smul₀ hr, neg_add_cancel_left]

/-- The preimage relation of the inverse map `x ↦ r⁻¹ (x - c)`. -/
theorem preimage_inverse (hr : r ≠ 0) (hV : V = (fun x => c + r • x) ⁻¹' U) :
    U = (fun x => -(r⁻¹ • c) + r⁻¹ • x) ⁻¹' V := by
  ext x
  rw [hV]
  simp only [Set.mem_preimage, affine_inverse hr]

/-- The pullback `r⁻¹ u ∘ T` of `u ∈ H¹(U)`. -/
noncomputable def pullH1 (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U) (u : H1Function U) :
    H1Function V where
  toFun x := r⁻¹ * u.toFun (c + r • x)
  grad x := u.grad (c + r • x)
  memL2 := (memLp_comp_affine hr hV u.memL2).const_mul r⁻¹
  gradMemL2 i := memLp_comp_affine hr hV (u.gradMemL2 i)
  hasWeakGradient i φ h1 h2 h3 := by
    have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    set ψ : Vec d → ℝ := fun y => φ (-(r⁻¹ • c) + r⁻¹ • y) with hψ
    have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      h1.comp (contDiff_const.add (contDiff_id.const_smul r⁻¹))
    have hψc : HasCompactSupport ψ := h2.comp_homeomorph (affineHomeo (-(r⁻¹ • c)) hr')
    have hψU : tsupport ψ ⊆ U := by
      have e : tsupport ψ = (fun y => -(r⁻¹ • c) + r⁻¹ • y) ⁻¹' tsupport φ :=
        tsupport_comp_eq_preimage φ (affineHomeo (-(r⁻¹ • c)) hr')
      rw [e]
      intro y hy
      have h := h3 hy
      rw [hV, Set.mem_preimage, affine_inverse hr.ne'] at h
      exact h
    have hD : ∀ x, fderiv ℝ φ x (Pi.single i 1) = r * fderiv ℝ ψ (c + r • x) (Pi.single i 1) := by
      intro x
      rw [hψ, fderiv_comp_affine (h1.differentiable (by simp)), inverse_affine hr.ne',
        ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have h := u.hasWeakGradient i ψ hψs hψc hψU
    have e1 : (fun x => r⁻¹ * u.toFun (c + r • x) * fderiv ℝ φ x (Pi.single i 1)) =
        fun x => u.toFun (c + r • x) * fderiv ℝ ψ (c + r • x) (Pi.single i 1) := by
      funext x
      rw [hD, mul_mul_mul_comm, inv_mul_cancel₀ hr.ne', one_mul]
    have e2 : (fun x => u.grad (c + r • x) i * φ x) =
        fun x => u.grad (c + r • x) i * ψ (c + r • x) := by
      funext x
      simp only [hψ, inverse_affine hr.ne']
    rw [e1, e2, setIntegral_comp_affine hr hV (fun y => u.toFun y * fderiv ℝ ψ y (Pi.single i 1)),
      setIntegral_comp_affine hr hV (fun y => u.grad y i * ψ y), h, mul_neg]

@[simp] theorem pullH1_grad (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (u : H1Function U) (x : Vec d) : (pullH1 hr hV u).grad x = u.grad (c + r • x) := (rfl)

/-- The pullback `r⁻¹ u ∘ T` of `u ∈ H¹₀(U)`. -/
noncomputable def pullH10 (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (u : H10Function U) : H10Function V where
  toH1Function := pullH1 hr hV u.toH1Function
  approx n x := r⁻¹ * u.approx n (c + r • x)
  approx_smooth n := contDiff_const.mul
    ((u.approx_smooth n).comp (contDiff_const.add (contDiff_id.const_smul r)))
  approx_hasCompactSupport n :=
    ((u.approx_hasCompactSupport n).comp_homeomorph (affineHomeo c hr.ne')).mul_left
  approx_support_subset n := by
    have e : tsupport (fun x => u.approx n (c + r • x)) =
        (fun x => c + r • x) ⁻¹' tsupport (u.approx n) :=
      tsupport_comp_eq_preimage (u.approx n) (affineHomeo c hr.ne')
    refine (tsupport_mul_subset_right (f := fun _ => r⁻¹)).trans ?_
    rw [e, hV]
    exact Set.preimage_mono (u.approx_support_subset n)
  tendsto_approx := by
    have h := ENNReal.Tendsto.const_mul (a := ‖r⁻¹‖ₑ)
      (tendsto_eLpNorm_comp_affine hr hV u.tendsto_approx) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [← eLpNorm_const_smul]
    refine congrArg (fun k => eLpNorm k 2 _) (funext fun x => ?_)
    exact mul_sub r⁻¹ _ _
  tendsto_approx_grad i := by
    refine (tendsto_eLpNorm_comp_affine hr hV (u.tendsto_approx_grad i)).congr fun n => ?_
    refine congrArg (fun k => eLpNorm k 2 _) (funext fun x => ?_)
    have hd : Differentiable ℝ (u.approx n) := (u.approx_smooth n).differentiable (by simp)
    have hd' : DifferentiableAt ℝ (fun y => u.approx n (c + r • y)) x :=
      (hd _).comp x ((differentiableAt_id.const_smul r).const_add c)
    rw [fderiv_const_mul hd', _root_.smul_apply, fderiv_comp_affine hd,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rfl

@[simp] theorem pullH10_grad (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (u : H10Function U) (x : Vec d) : (pullH10 hr hV u).grad x = u.grad (c + r • x) := (rfl)

theorem solenoidal_comp_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    {F : Vec d → Vec d} (hF : IsSolenoidalZeroNormalTrace U F) :
    IsSolenoidalZeroNormalTrace V fun x => F (c + r • x) where
  memL2 := memLp_comp_affine hr hV hF.memL2
  orthogonal φ := by
    have h := hF.orthogonal (pullH1 (inv_pos.2 hr) (preimage_inverse hr.ne' hV) φ)
    have e : (fun x => vecDot (F (c + r • x)) (φ.grad x)) = fun x =>
        vecDot (F (c + r • x)) (φ.grad (-(r⁻¹ • c) + r⁻¹ • (c + r • x))) := by
      funext x
      rw [inverse_affine hr.ne']
    rw [e, setIntegral_comp_affine hr hV
      (fun y => vecDot (F y) (φ.grad (-(r⁻¹ • c) + r⁻¹ • y)))]
    simp only [pullH1_grad] at h
    rw [h, mul_zero]

/-- `A(U)[b]` for `a` is `A(T⁻¹ U)[b]` for `a ∘ T`. -/
theorem responseForm_comp_affine (hr : 0 < r) (hV : V = (fun x => c + r • x) ⁻¹' U)
    (a : CoeffField d) (b : BlockVec d) :
    responseForm U a b = responseForm V (fun x => a (c + r • x)) b := by
  refine congrArg sInf (Set.ext fun m => ⟨?_, ?_⟩)
  · rintro ⟨u, F, hF, rfl⟩
    refine ⟨pullH10 hr hV u, _, solenoidal_comp_affine hr hV hF, ?_⟩
    simp only [pullH10_grad]
    exact (volumeAverage_comp_affine hr hV
      (fun y => pairEnergy (a y) (b.1 + u.grad y, b.2 + F y))).symm
  · rintro ⟨v, G, hG, rfl⟩
    have hr' : 0 < r⁻¹ := inv_pos.2 hr
    have hU := preimage_inverse hr.ne' hV
    refine ⟨pullH10 hr' hU v, _, solenoidal_comp_affine hr' hU hG, ?_⟩
    simp only [pullH10_grad]
    refine Eq.trans ?_ (volumeAverage_comp_affine hr hV (fun y =>
      pairEnergy (a y) (b.1 + v.grad (-(r⁻¹ • c) + r⁻¹ • y),
        b.2 + G (-(r⁻¹ • c) + r⁻¹ • y))))
    simp only [inverse_affine hr.ne']

end HDHC.F1
