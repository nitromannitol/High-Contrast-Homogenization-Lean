import HDHCPlane.Defs.Local
import HDHCPlane.Proofs.Cube.DualEllipse
import HDHCPlane.Proofs.Kernel.BumpKernel
import HDHCPlane.Proofs.Kernel.GaussMixture
import HDHCPlane.Proofs.Kernel.MixMoment

/-!
# Tools for `Localization.Stmt`: duality with a bump, and the truncated kernel

`l:disc` with the test function `β_s(· - y)`, at the radius `s` or at a larger admissible radius,
and the exchange of the integrals in `K_{r,ϱ} = ∫_{(0, ϱ/4]} β_s μ_r(ds)`.
-/

open MeasureTheory Set

namespace HDHC.Plane.P10

variable {q : Mat 2} {Λ r ϱ s : ℝ}

/-! ## Duality with a bump -/

/-- `l:disc` with `ψ = β_s(· - y)` at a radius `R ≥ s`: both components of `Z_w` are bounded. -/
theorem bump_duality (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Λ : ℝ) (q : Mat 2) (a : CoeffSpace 2) (y : Vec 2) (s R : ℝ), 1 ≤ Λ → IsShape q Λ →
      IsAdmissible γ Λ q a y R → 0 < s → s ≤ R →
      ∀ w : H1Function (ellipse q y (2 * R)), IsWeakSol a.field (ellipse q y (2 * R)) w.grad →
        ∀ j : Fin 2,
          |∫ x, bump q s (x - y) * w.grad x j| ≤
              K * Λ ^ 2 * (R / s) ^ 2 *
                pairNorm a.field (ellipse q y (2 * R)) (solPair a.field w.grad) ∧
            |∫ x, bump q s (x - y) * matVecMul (a.field x) (w.grad x) j| ≤
              K * Λ ^ 2 * (R / s) ^ 2 *
                pairNorm a.field (ellipse q y (2 * R)) (solPair a.field w.grad) := by
  obtain ⟨CD, hCD1, hCD⟩ := DualEllipse.proof γ hγ0 hγ1
  obtain ⟨CB, hCB1, hCB⟩ := BumpKernel.proof
  have hCD0 : 0 ≤ CD := zero_le_one.trans hCD1
  have hCB0 : 0 ≤ CB := zero_le_one.trans hCB1
  refine ⟨2 * CD * CB, by positivity, ?_⟩
  intro Λ q a y s R hΛ hq hadm hs hsR w hw j
  have hR : 0 < R := hs.trans_le hsR
  obtain ⟨hC2, -, -, -, -, hn1, hn2, -⟩ := hCB Λ q hq s hs
  set f : Vec 2 → ℝ := fun x => bump q s (x - y) with hf
  have hfC : ContDiff ℝ 1 f := (hC2.of_le (by norm_num)).comp (contDiff_id.sub contDiff_const)
  have hfc : HasCompactSupport f :=
    (P7.hasCompactSupport_bump hq hs).comp_homeomorph (Homeomorph.subRight y)
  set ψ : H1Function (univ : Set (Vec 2)) :=
    H1Function.ofLib (Homogenization.H1Function.ofContDiff isOpen_univ hfC hfc) with hψ
  have hψf : ψ.toFun = f := rfl
  have hψg : ψ.grad = fun x => grad (bump q s) (x - y) := by
    funext x i
    change (fderiv ℝ f x) (Pi.single i 1) = (fderiv ℝ (bump q s) (x - y)) (Pi.single i 1)
    rw [hf, fderiv_comp_sub]
  have h0 : ∀ x, x ∉ ellipse q y R → f x = 0 := by
    intro x hx
    refine P7.bump_eq_zero hs ?_
    exact (pow_le_pow_left₀ hs.le hsR 2).trans (not_lt.1 hx)
  have hnorm : intNorm univ ψ.toFun = intNorm univ (bump q s) := by
    rw [hψf]
    unfold intNorm
    rw [setIntegral_univ, setIntegral_univ]
    exact congrArg _ (integral_sub_right_eq_self (fun x => bump q s x ^ 2) y)
  have hnorm' : intNormVec univ ψ.grad = intNormVec univ (grad (bump q s)) := by
    rw [hψg]
    unfold intNormVec
    rw [setIntegral_univ, setIntegral_univ]
    exact congrArg _ (integral_sub_right_eq_self (fun x => vecNormSq (grad (bump q s) x)) y)
  set P := pairNorm a.field (ellipse q y (2 * R)) (solPair a.field w.grad) with hP
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have key : ∀ b : BlockVec 2, pairLen b = 1 →
      |∫ x, f x * blockVecDot b (solPair a.field w.grad x)| ≤
        2 * CD * CB * Λ ^ 2 * (R / s) ^ 2 * P := by
    intro b hb
    have h := hCD Λ q a y R hΛ hq hadm w hw ψ b h0
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hψf, h0 x hx, zero_mul]), hb, mul_one, hψf] at h
    rw [hψf] at hnorm
    refine h.trans ?_
    rw [hnorm, hnorm', ← hP]
    have h1 : intNorm univ (bump q s) + R * intNormVec univ (grad (bump q s)) ≤
        CB * s⁻¹ + R * (CB * (s ^ 2)⁻¹) := add_le_add hn1 (mul_le_mul_of_nonneg_left hn2 hR.le)
    have h2 : 1 ≤ R / s := (one_le_div hs).2 hsR
    have h3 : R * (CB * s⁻¹ + R * (CB * (s ^ 2)⁻¹)) ≤ 2 * CB * (R / s) ^ 2 := by
      have e : R * (CB * s⁻¹ + R * (CB * (s ^ 2)⁻¹)) = CB * (R / s + (R / s) ^ 2) := by
        field_simp
      rw [e]
      have h4 : R / s ≤ (R / s) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hCB0]
    calc CD * Λ ^ 2 * R * (intNorm univ (bump q s) + R * intNormVec univ (grad (bump q s))) * P
        ≤ CD * Λ ^ 2 * R * (CB * s⁻¹ + R * (CB * (s ^ 2)⁻¹)) * P := by gcongr
      _ = CD * Λ ^ 2 * (R * (CB * s⁻¹ + R * (CB * (s ^ 2)⁻¹))) * P := by ring
      _ ≤ CD * Λ ^ 2 * (2 * CB * (R / s) ^ 2) * P := by gcongr
      _ = _ := by ring
  have hone : vecNormSq (Pi.single j 1 : Vec 2) = 1 := by
    fin_cases j <;> simp [vecNormSq, vecDot, Fin.sum_univ_two]
  have hzero : vecNormSq (0 : Vec 2) = 0 := by simp [vecNormSq, vecDot]
  have hdot : ∀ v : Vec 2, vecDot (Pi.single j 1) v = v j := fun v => by
    fin_cases j <;> simp [vecDot, Fin.sum_univ_two]
  have hdot0 : ∀ v : Vec 2, vecDot (0 : Vec 2) v = 0 := fun v => by simp [vecDot]
  constructor
  · have h := key (Pi.single j 1, 0) (by simp [pairLen, hone, hzero])
    simp only [blockVecDot, solPair, hdot, hdot0, add_zero] at h
    exact h
  · have h := key (0, Pi.single j 1) (by simp [pairLen, hone, hzero])
    simp only [blockVecDot, solPair, hdot, hdot0, zero_add] at h
    exact h

/-! ## The truncated kernel -/

theorem measurable_bump_prod (q : Mat 2) (y : Vec 2) :
    Measurable fun p : ℝ × Vec 2 => bump q p.1 (p.2 - y) := by
  have h : Measurable fun p : ℝ × Vec 2 => gaugeSq q (p.2 - y) := by
    unfold gaugeSq vecNormSq vecDot matVecMul
    simp only [Pi.sub_apply]
    fun_prop
  unfold bump
  fun_prop

/-- `∫ K_{r,ϱ}(x - y) g(x) dx = ∫_{(0,ϱ/4]} ∫ β_s(x - y) g(x) dx μ_r(ds)` for `g ∈ L¹`. -/
theorem integral_truncKernel_mul (h : IsShape q Λ) (hr : 0 < r) (y : Vec 2) {g : Vec 2 → ℝ}
    (hg : Integrable g) :
    Integrable (fun x => truncKernel q r ϱ (x - y) * g x) ∧
      IntegrableOn (fun s => ∫ x, bump q s (x - y) * g x) (Ioc 0 (ϱ / 4)) (mixLaw r) ∧
      ∫ x, truncKernel q r ϱ (x - y) * g x =
        ∫ s in Ioc 0 (ϱ / 4), (∫ x, bump q s (x - y) * g x) ∂(mixLaw r) := by
  set ν := (mixLaw r).restrict (Ioc 0 (ϱ / 4)) with hν
  set F : ℝ × Vec 2 → ℝ := fun p => bump q p.1 (p.2 - y) * g p.2 with hF
  have hFm : AEStronglyMeasurable F (ν.prod volume) :=
    (measurable_bump_prod q y).aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
  have hb : ∀ s, 0 < s → ∀ x, ‖bump q s (x - y)‖ ≤ 4 / s ^ 2 := fun s hs x => by
    rw [Real.norm_of_nonneg (P7.bump_nonneg h s _)]
    exact P7.bump_le h hs _
  have hpos : ∀ᵐ s ∂ν, 0 < s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hs.1
  have hsec : ∀ s, 0 < s → Integrable fun x => F (s, x) := fun s hs =>
    hg.bdd_mul ((measurable_bump_prod q y).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hb s hs))
  have hmom : Integrable (fun s => 4 / s ^ 2) ν := by
    obtain ⟨C, hC⟩ := GaussMixture.proof.2.2.2
    have h2 := ((hC r hr 2 (by norm_num) (by norm_num)).1).const_mul (4 / r ^ 2)
    refine (h2.mono_measure Measure.restrict_le_self).congr (ae_of_all _ fun s => ?_)
    simp only [Real.rpow_two]
    field_simp
  have hFi : Integrable F (ν.prod volume) := by
    rw [integrable_prod_iff hFm]
    constructor
    · filter_upwards [hpos] with s hs
      exact hsec s hs
    · refine (hmom.mul_const (∫ x, ‖g x‖)).mono' hFm.norm.integral_prod_right' ?_
      filter_upwards [hpos] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul]
      refine integral_mono (hsec s hs).norm (hg.norm.const_mul _) fun x => ?_
      simp only [hF, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb s hs x) (norm_nonneg _)
  have e : (fun x => truncKernel q r ϱ (x - y) * g x) = fun x => ∫ s, F (s, x) ∂ν := by
    funext x
    simp only [hF, truncKernel, integral_mul_const, hν]
  refine ⟨?_, hFi.integral_prod_left, ?_⟩
  · rw [e]
    exact hFi.integral_prod_right
  · rw [e, integral_integral_swap (f := fun s x => F (s, x)) hFi]

/-- The moments of `μ_r` that the localization uses. -/
theorem moment_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ t : ℝ,
    IntegrableOn (fun s => 1 + s / r + (r / s) ^ 2) (Ioc 0 t) (mixLaw r) ∧
      ∫ s in Ioc 0 t, (1 + s / r + (r / s) ^ 2) ∂(mixLaw r) ≤ C := by
  obtain ⟨C, hC⟩ := GaussMixture.proof.2.2.2
  refine ⟨7 + max C 0, by positivity, fun r hr t => ?_⟩
  have h2 := hC r hr 2 (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h2
  have h1 := P7.mixLaw_moment_div hr
  have h01 : Integrable (fun s => 1 + s / r) (mixLaw r) := (integrable_const 1).add h1.1
  have hi : Integrable (fun s => 1 + s / r + (r / s) ^ 2) (mixLaw r) := h01.add h2.1
  refine ⟨hi.integrableOn, ?_⟩
  have hpos : 0 ≤ᵐ[mixLaw r] fun s => 1 + s / r + (r / s) ^ 2 := by
    have h0 : ∀ᵐ s ∂(mixLaw r), 0 < s := by
      rw [ae_iff]
      simp only [not_lt]
      exact P7.mixLaw_Iic_zero hr
    filter_upwards [h0] with s hs
    simp only [Pi.zero_apply]
    positivity
  refine (setIntegral_le_integral hi hpos).trans ?_
  rw [integral_add h01 h2.1, integral_add (integrable_const 1) h1.1, integral_const, probReal_univ,
    one_smul]
  linarith [h1.2, h2.2, le_max_left C 0]

end HDHC.Plane.P10
