import HDHCPlane.Proofs.Kernel.HeatPotential
import HDHCPlane.Proofs.Kernel.ApproxIdentity
import HDHCPlane.Proofs.Kernel.AverageBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Smoothing potentials

Helpers for Lemma `l:osc`: the increments of `f_e * g_{s²}` in the scale `s` and in the point `x`
are bounded by integrals of the averages `V_r`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace HDHC.Plane.P8

variable {q : Mat 2} {Λ r s t : ℝ} {f : Potential}

theorem abs_vecDot_le (u v : Vec 2) : |vecDot u v| ≤ vecLen u * vecLen v := by
  rw [vecLen, vecLen, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.abs_le_sqrt (Homogenization.sq_vecDot_le_vecNormSq_mul_vecNormSq u v)

theorem vecLen_matVecMul_le (A : Mat 2) (e : Vec 2) :
    vecLen (matVecMul A e) ≤ opNorm A * vecLen e := by
  have h : ∀ v : Vec 2, vecLen v = ‖WithLp.toLp 2 v‖ := by
    intro v
    rw [vecLen, EuclideanSpace.norm_eq]
    simp [vecNormSq, vecDot, sq]
  rw [h, h]
  have e1 : WithLp.toLp 2 (matVecMul A e) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A (WithLp.toLp 2 e) := by
    rw [Matrix.toEuclideanCLM_toLp]
    rfl
  rw [e1]
  exact ContinuousLinearMap.le_opNorm _ _

theorem opNorm_nonneg' (A : Mat 2) : 0 ≤ opNorm A := norm_nonneg _

/-! ## The averages as gradients -/

theorem grad_heat_val (hq : IsShape q Λ) (hf : HasGrowth q f) (hr : 0 < r) (y : Vec 2)
    (j i : Fin 2) : grad (heat q (r ^ 2) (f.val i)) y j = heatGrad q r f y j i :=
  (HeatPotential.proof Λ q f hq hf i).2.2.2.1 r hr y j

theorem contDiffOn_heat_val (hq : IsShape q Λ) (hf : HasGrowth q f) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec 2 => heat q p.1 (f.val i) p.2) (Ioi 0 ×ˢ univ) :=
  (HeatPotential.proof Λ q f hq hf i).2.1

/-- `f_e * g_t` is smooth in `(t, x)`. -/
theorem contDiffOn_heat_valAt (hq : IsShape q Λ) (hf : HasGrowth q f) (e : Vec 2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec 2 => heat q p.1 (f.valAt e) p.2) (Ioi 0 ×ˢ univ) := by
  have h : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec 2)),
      heat q p.1 (f.valAt e) p.2 = ∑ i, e i * heat q p.1 (f.val i) p.2 := fun p hp =>
    P7.heat_valAt hq hf hp.1 e p.2
  refine ContDiffOn.congr ?_ h
  exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (contDiffOn_heat_val hq hf i)

theorem contDiff_heat_valAt (hq : IsShape q Λ) (hf : HasGrowth q f) (e : Vec 2) (ht : 0 < t) :
    ContDiff ℝ ∞ (heat q t (f.valAt e)) := by
  have h := contDiffOn_heat_valAt hq hf e
  rw [← contDiffOn_univ]
  have h2 := h.comp (s := univ) (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) t).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩
  exact h2

/-- The averages `V_r(w)` depend continuously on the radius. -/
theorem continuousOn_heatGrad_radius (hq : IsShape q Λ) (hf : HasGrowth q f) (w : Vec 2)
    (j i : Fin 2) : ContinuousOn (fun r => heatGrad q r f w j i) (Ioi 0) := by
  set H : ℝ × Vec 2 → ℝ := fun p => heat q p.1 (f.val i) p.2 with hH
  have hC : ContDiffOn ℝ ∞ H (Ioi 0 ×ˢ univ) := contDiffOn_heat_val hq hf i
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec 2))) := isOpen_Ioi.prod isOpen_univ
  have hd := hC.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hcomp : ContinuousOn (fun r : ℝ => fderiv ℝ H (r ^ 2, w)
      ((0 : ℝ), (Pi.single j 1 : Vec 2))) (Ioi 0) := by
    refine (hd.comp (s := Ioi 0) (f := fun r : ℝ => (r ^ 2, w)) (by fun_prop) ?_).clm_apply
      continuousOn_const
    exact fun r hr => ⟨mem_Ioi.2 (pow_pos (mem_Ioi.1 hr) 2), mem_univ w⟩
  refine hcomp.congr fun r hr => ?_
  have hr2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  change heatGrad q r f w j i = _
  rw [← grad_heat_val hq hf hr w j i]
  have h1 : HasFDerivAt H (fderiv ℝ H (r ^ 2, w)) (r ^ 2, w) :=
    ((hC.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨mem_Ioi.2 hr2, mem_univ w⟩)).hasFDerivAt
  have h2 := h1.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) (r ^ 2) w)
  have e : H ∘ (fun x => (r ^ 2, x)) = heat q (r ^ 2) (f.val i) := rfl
  rw [e] at h2
  rw [grad, h2.fderiv]
  rfl

theorem continuous_heatGrad_point (hq : IsShape q Λ) (hf : HasGrowth q f) (hr : 0 < r)
    (j i : Fin 2) : Continuous fun w => heatGrad q r f w j i := by
  have h : ContDiff ℝ ∞ (heat q (r ^ 2) (f.val i)) := by
    have h := contDiffOn_heat_val hq hf i
    rw [← contDiffOn_univ]
    exact h.comp (s := univ) (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (r ^ 2)).contDiffOn
      fun x _ => ⟨pow_pos hr 2, mem_univ x⟩
  have e : (fun w => heatGrad q r f w j i) =
      fun w => fderiv ℝ (heat q (r ^ 2) (f.val i)) w (Pi.single j 1) := by
    funext w
    exact (grad_heat_val hq hf hr w j i).symm
  rw [e]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The averages `V_r` are moderate, so Gaussian convolutions apply to them again. -/
theorem moderate_heatGrad (hq : IsShape q Λ) (hf : HasGrowth q f) (hr : 0 < r) (j i : Fin 2) :
    P7.Moderate fun w => heatGrad q r f w j i := by
  have hc := continuous_heatGrad_point hq hf hr j i
  refine ⟨hc.aestronglyMeasurable, fun a ha => ?_⟩
  set t' : ℝ := 1 / (2 * a) with ht'
  have ht'0 : 0 < t' := by positivity
  have hd := P7.det_pos' hq
  set k : ℝ := 4 * Real.pi * t' ^ 1 * q.det with hk
  have hk0 : 0 < k := by positivity
  have hs : √t' ^ 2 = t' := Real.sq_sqrt ht'0.le
  have hint : Integrable fun z => gauss q t' (0 - z) * heatGrad q r f z j i := by
    have h := ((HeatPotential.proof Λ q f hq hf i).2.2.2.2.2.1 r (√t') hr
      (Real.sqrt_pos.2 ht'0) 0 j).1
    rwa [hs] at h
  refine (hint.norm.const_mul k).mono'
    (hc.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun z => ?_)
  have h1 : Real.exp (-(a * ‖z‖ ^ 2)) ≤ k * gauss q t' (0 - z) := by
    have e : k * gauss q t' (0 - z) = Real.exp (-(gaugeSq q z) / (4 * t')) := by
      rw [gauss, zero_sub, P7.gaugeSq_neg, hk, pow_one, ← mul_assoc, mul_inv_cancel₀, one_mul]
      positivity
    rw [e, Real.exp_le_exp]
    have h2 := P7.gaugeSq_le_norm hq z
    have e2 : -(gaugeSq q z) / (4 * t') = -(a * gaugeSq q z / 2) := by
      rw [ht']
      field_simp
      ring
    rw [e2]
    nlinarith
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (P7.gauss_nonneg hq ht'0 _)]
  calc ‖heatGrad q r f z j i‖ * Real.exp (-(a * ‖z‖ ^ 2))
      ≤ ‖heatGrad q r f z j i‖ * (k * gauss q t' (0 - z)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = k * (gauss q t' (0 - z) * ‖heatGrad q r f z j i‖) := by ring

/-! ## The derivative in the scale -/

/-- `∂_j ∂_l (f_i * g_{s²}) = ∫ ∂_j g_{s²/2}(x - w) V_{s/√2}(w)_{li} dw`. -/
theorem hess_heat_val (hq : IsShape q Λ) (hf : HasGrowth q f) (hs : 0 < s) (x : Vec 2)
    (j l i : Fin 2) :
    hess (heat q (s ^ 2) (f.val i)) x j l =
      ∫ w, grad (gauss q (s ^ 2 / 2)) (x - w) j * heatGrad q (s / √2) f w l i := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hr : 0 < s / √2 := div_pos hs h2
  have hr2 : (s / √2) ^ 2 = s ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
  have hsum : √((s / √2) ^ 2 + (s / √2) ^ 2) = s := by
    rw [hr2, add_halves, Real.sqrt_sq hs.le]
  have e : (fun z => grad (heat q (s ^ 2) (f.val i)) z l) =
      heat q (s ^ 2 / 2) fun w => heatGrad q (s / √2) f w l i := by
    funext z
    rw [grad_heat_val hq hf hs z l i]
    have h := ((HeatPotential.proof Λ q f hq hf i).2.2.2.2.2.1 (s / √2) (s / √2) hr hr z l).2
    rw [hsum, hr2] at h
    exact h
  change grad (fun z => grad (heat q (s ^ 2) (f.val i)) z l) x j = _
  rw [e]
  exact P7.grad_heat hq (moderate_heatGrad hq hf hr l i) (by positivity) x j

/-- The kernel `|𝐪² ∇g_{s²/2}|`. -/
noncomputable def kern (q : Mat 2) (s : ℝ) (z : Vec 2) : ℝ :=
  vecLen (matVecMul (q * q) (grad (gauss q (s ^ 2 / 2)) z))

theorem kern_nonneg (q : Mat 2) (s : ℝ) (z : Vec 2) : 0 ≤ kern q s z := Real.sqrt_nonneg _

/-- The derivative of `f_e * g_{s²}(x)` in `s`. -/
theorem enorm_deriv_heat_valAt_le (hq : IsShape q Λ) (hf : HasGrowth q f) (hs : 0 < s)
    (e x : Vec 2) :
    ‖deriv (fun σ => heat q (σ ^ 2) (f.valAt e) x) s‖ₑ ≤
      ∫⁻ w, ENNReal.ofReal (2 * s * vecLen e) *
        (ENNReal.ofReal (kern q s (x - w)) *
          ENNReal.ofReal (opNorm (heatGrad q (s / √2) f w))) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hr : 0 < s / √2 := div_pos hs h2
  have hs2 : (0 : ℝ) < s ^ 2 / 2 := by positivity
  set V : Vec 2 → Mat 2 := fun w => heatGrad q (s / √2) f w with hV
  set G : Vec 2 → Vec 2 := fun w => grad (gauss q (s ^ 2 / 2)) (x - w) with hG
  have hint : ∀ j l i : Fin 2, Integrable fun w => G w j * V w l i := fun j l i =>
    P7.integrable_grad_mul hq (moderate_heatGrad hq hf hr l i) hs2 x j
  have hderiv : ∀ i : Fin 2, HasDerivAt (fun σ => heat q (σ ^ 2) (f.val i) x)
      ((∑ j, ∑ l, (q * q) j l * ∫ w, G w j * V w l i) * (2 * s)) s := by
    intro i
    have h1 := (HeatPotential.proof Λ q f hq hf i).2.2.1 (s ^ 2) (pow_pos hs 2) x
    have h3 := HasDerivAt.comp (h₂ := fun τ => heat q τ (f.val i) x) (h := fun σ : ℝ => σ ^ 2) s
      h1 (hasDerivAt_pow 2 s)
    simp only [hess_heat_val hq hf hs x _ _ i] at h3
    have e2 : ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s := by norm_num
    rw [e2] at h3
    exact h3
  have hF : HasDerivAt (fun σ => heat q (σ ^ 2) (f.valAt e) x)
      (∑ i, e i * ((∑ j, ∑ l, (q * q) j l * ∫ w, G w j * V w l i) * (2 * s))) s := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hderiv i).const_mul (e i)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs] with σ hσ
    exact P7.heat_valAt hq hf (pow_pos hσ 2) e x
  have hsym : ∀ j l : Fin 2, (q * q) j l = (q * q) l j := by
    intro j l
    have hq10 : q 1 0 = q 0 1 := P7.symm_apply hq 1 0
    fin_cases j <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq10, mul_comm]
  have hI : ∑ i, e i * ((∑ j, ∑ l, (q * q) j l * ∫ w, G w j * V w l i) * (2 * s)) =
      ∫ w, 2 * s * vecDot (matVecMul (q * q) (G w)) (matVecMul (V w) e) := by
    have hterm : ∀ i j l : Fin 2, Integrable fun w => (q * q) j l * (G w j * V w l i) * e i :=
      fun i j l => ((hint j l i).const_mul _).mul_const _
    have e1 : (fun w => vecDot (matVecMul (q * q) (G w)) (matVecMul (V w) e)) =
        fun w => ∑ i, ∑ j, ∑ l, (q * q) j l * (G w j * V w l i) * e i := by
      funext w
      simp only [vecDot, matVecMul, Fin.sum_univ_two, hsym 1 0]
      ring
    rw [integral_const_mul, e1, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hterm i j l,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e3 : ∫ w, ∑ j, ∑ l, (q * q) j l * (G w j * V w l i) * e i =
        ∑ j, ∑ l, (q * q) j l * (∫ w, G w j * V w l i) * e i := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hterm i j l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => hterm i j l]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_mul_const, integral_const_mul]
    rw [e3]
    simp only [Fin.sum_univ_two]
    ring
  rw [hF.deriv, hI]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  have h0 : 0 ≤ 2 * s * vecLen e := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  change ‖2 * s * vecDot (matVecMul (q * q) (G w)) (matVecMul (V w) e)‖ₑ ≤ _
  rw [← ENNReal.ofReal_mul (kern_nonneg _ _ _), ← ENNReal.ofReal_mul h0,
    Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), mul_assoc (2 * s)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_vecDot_le _ _).trans ?_
  change kern q s (x - w) * vecLen (matVecMul (V w) e) ≤
    vecLen e * (kern q s (x - w) * opNorm (V w))
  rw [mul_left_comm, mul_comm (vecLen e) (opNorm _)]
  exact mul_le_mul_of_nonneg_left (vecLen_matVecMul_le _ _) (kern_nonneg _ _ _)

/-- The increment of `f_e * g_{s²}(x)` between two scales. -/
theorem enorm_heat_scale_sub_le (hq : IsShape q Λ) (hf : HasGrowth q f) (ht : 0 < t)
    {u : ℝ} (htu : t ≤ u) (e x : Vec 2) :
    ‖heat q (u ^ 2) (f.valAt e) x - heat q (t ^ 2) (f.valAt e) x‖ₑ ≤
      ∫⁻ s in Ioc t u, ∫⁻ w, ENNReal.ofReal (2 * s * vecLen e) *
        (ENNReal.ofReal (kern q s (x - w)) *
          ENNReal.ofReal (opNorm (heatGrad q (s / √2) f w))) := by
  have hC : ContDiffOn ℝ 1 (fun σ => heat q (σ ^ 2) (f.valAt e) x) (Icc t u) := by
    have h := (contDiffOn_heat_valAt hq hf e).comp (s := Icc t u)
      (f := fun σ : ℝ => (σ ^ 2, x)) ((contDiff_id.pow 2).prodMk contDiff_const).contDiffOn
      fun σ hσ => ⟨pow_pos (ht.trans_le hσ.1) 2, mem_univ x⟩
    exact h.of_le (by exact_mod_cast le_top)
  refine (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hC htu).trans ?_
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  exact enorm_deriv_heat_valAt_le hq hf (ht.trans hs.1) e x

/-- The increment of `f_e * g_{r²}` between two points. -/
theorem enorm_heat_point_sub_le (hq : IsShape q Λ) (hf : HasGrowth q f) (hr : 0 < r)
    (e x y : Vec 2) :
    ‖heat q (r ^ 2) (f.valAt e) x - heat q (r ^ 2) (f.valAt e) y‖ₑ ≤
      ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (vecLen (x - y) * vecLen e) *
        ENNReal.ofReal (opNorm (heatGrad q r f (y + θ • (x - y)))) := by
  set F := heat q (r ^ 2) (f.valAt e) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_heat_valAt hq hf e (pow_pos hr 2)
  set γ : ℝ → Vec 2 := fun θ => y + θ • (x - y) with hγ
  have hγC : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hC : ContDiff ℝ 1 (F ∘ γ) := (hFs.of_le (by exact_mod_cast le_top)).comp hγC
  have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (a := 0) (b := 1) hC.contDiffOn
    zero_le_one
  have e1 : (F ∘ γ) 1 = F x := by simp [hγ]
  have e0 : (F ∘ γ) 0 = F y := by simp [hγ]
  rw [e1, e0] at h
  refine h.trans ?_
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
  refine setLIntegral_mono' measurableSet_Ioc fun θ _ => ?_
  have hv : 0 ≤ vecLen (x - y) * vecLen e :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_mul hv, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the derivative along the segment
  have hγd : HasDerivAt γ (x - y) θ := by
    have h1 := ((hasDerivAt_id θ).smul_const (x - y)).const_add y
    simpa only [one_smul, id] using h1
  have hFd : HasFDerivAt F (fderiv ℝ F (γ θ)) (γ θ) :=
    ((hFs.differentiable (by simp)) (γ θ)).hasFDerivAt
  have hd := (hFd.comp_hasDerivAt θ hγd).deriv
  set V := heatGrad q r f (γ θ) with hV
  have hgrad : ∀ j : Fin 2, fderiv ℝ F (γ θ) (Pi.single j 1) = matVecMul V e j := by
    intro j
    have h1 : HasFDerivAt F
        (∑ i, e i • fderiv ℝ (heat q (r ^ 2) (f.val i)) (γ θ)) (γ θ) := by
      have h2 : ∀ i : Fin 2, HasFDerivAt (heat q (r ^ 2) (f.val i))
          (fderiv ℝ (heat q (r ^ 2) (f.val i)) (γ θ)) (γ θ) := fun i =>
        (P7.hasFDerivAt_heat hq (P7.moderate_val hq hf i) (pow_pos hr 2)
          (γ θ)).differentiableAt.hasFDerivAt
      have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h2 i).const_smul (e i)
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      exact P7.heat_valAt hq hf (pow_pos hr 2) e z
    rw [h1.fderiv]
    have h4 : ∀ i : Fin 2, fderiv ℝ (heat q (r ^ 2) (f.val i)) (γ θ) (Pi.single j 1) = V j i :=
      fun i => grad_heat_val hq hf hr (γ θ) j i
    simp only [_root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, h4, matVecMul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hlin : fderiv ℝ F (γ θ) (x - y) = vecDot (x - y) (matVecMul V e) := by
    have e2 : x - y = ∑ j, (x - y) j • (Pi.single j 1 : Vec 2) := by
      funext k
      simp [Pi.single_apply]
    conv_lhs => rw [e2]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hgrad, vecDot]
  rw [hd, hlin]
  refine (abs_vecDot_le _ _).trans ?_
  have h5 := mul_le_mul_of_nonneg_left (vecLen_matVecMul_le V e)
    (show 0 ≤ vecLen (x - y) from Real.sqrt_nonneg _)
  exact h5.trans (le_of_eq (by ring))

end HDHC.Plane.P8
