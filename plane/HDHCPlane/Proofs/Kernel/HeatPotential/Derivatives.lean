import HDHCPlane.Proofs.Kernel.HeatPotential.Smooth

/-!
# `f * g_t`: absolute convergence, derivatives, heat equation

Helpers for `HeatPotential.Stmt`, for a moderate function `f`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P7

variable {q : Mat 2} {Λ t : ℝ} {f : Vec 2 → ℝ}

theorem ker_one (q : Mat 2) (p : ℝ × Vec 2) : ker q (fun _ => 1) p = gauss q p.1 p.2 := by
  rw [ker, one_mul]

theorem conv_one (q : Mat 2) (f : Vec 2 → ℝ) (t : ℝ) (x : Vec 2) :
    conv q (fun _ => 1) f (t, x) = heat q t f x := by
  simp only [conv, ker_one, heat]

theorem ker_gaussCoef_succ (h : IsShape q Λ) (j : Fin 2) (p : ℝ × Vec 2) :
    ker q (gaussCoef q (Fin.succ j)) p = grad (gauss q p.1) p.2 j := by
  have e : gaussCoef q (Fin.succ j) p = -(invSq q p.2 j) / 2 * p.1⁻¹ := by
    fin_cases j <;> rfl
  rw [ker, e, grad_gauss h]
  ring

theorem integrable_gauss_mul (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (x : Vec 2) :
    Integrable fun z => gauss q t (x - z) * f z := by
  have := integrable_ker_mul h hf (IsCoef.const 1) ht x
  simpa only [ker_one] using this

theorem integrable_grad_mul (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (x : Vec 2)
    (j : Fin 2) : Integrable fun z => grad (gauss q t) (x - z) j * f z := by
  have := integrable_ker_mul h hf (isCoef_gaussCoef q (Fin.succ j)) ht x
  simpa only [ker_gaussCoef_succ h] using this

/-- The derivative of `f * g_t` in `(t, x)`. -/
theorem hasFDerivAt_heat_joint (h : IsShape q Λ) (hf : Moderate f) {p : ℝ × Vec 2}
    (hp : 0 < p.1) :
    HasFDerivAt (conv q (fun _ => 1) f)
      (∑ m, conv q (gaussCoef q m) f p • dirs m) p := by
  refine hasFDerivAt_conv h hf (IsCoef.const 1) (isCoef_gaussCoef q) (fun x hx => ?_) hp
  have e : ker q (fun _ => 1) = fun p => gauss q p.1 p.2 := funext (ker_one q)
  rw [e]
  exact hasFDerivAt_gauss_joint h hx

theorem contDiffOn_heat (h : IsShape q Λ) (hf : Moderate f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec 2 => heat q p.1 f p.2) (Ioi 0 ×ˢ univ) :=
  (contDiffOn_conv h hf (IsCoef.const 1)).congr fun p _ => (conv_one q f p.1 p.2).symm

/-- `∇(f * g_t) = f * ∇g_t`. -/
theorem hasFDerivAt_heat (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (x : Vec 2) :
    HasFDerivAt (heat q t f)
      ((∫ z, grad (gauss q t) (x - z) 0 * f z) • (ContinuousLinearMap.proj 0 : Vec 2 →L[ℝ] ℝ) +
        (∫ z, grad (gauss q t) (x - z) 1 * f z) • ContinuousLinearMap.proj 1) x := by
  have h1 := (hasFDerivAt_heat_joint h hf (p := (t, x)) ht).comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have e : conv q (fun _ => 1) f ∘ (fun y => (t, y)) = heat q t f :=
    funext fun y => conv_one q f t y
  rw [e] at h1
  refine h1.congr_fderiv ?_
  have c (j : Fin 2) : conv q (gaussCoef q (Fin.succ j)) f (t, x) =
      ∫ z, grad (gauss q t) (x - z) j * f z := by
    simp only [conv, ker_gaussCoef_succ h]
  have c0 := c 0
  have c1 := c 1
  change conv q (gaussCoef q 1) f (t, x) = _ at c0
  change conv q (gaussCoef q 2) f (t, x) = _ at c1
  ext v
  simp [Fin.sum_univ_three, dirs, c0, c1]

theorem grad_heat (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (x : Vec 2) (j : Fin 2) :
    grad (heat q t f) x j = ∫ z, grad (gauss q t) (x - z) j * f z := by
  rw [grad, (hasFDerivAt_heat h hf ht x).fderiv]
  fin_cases j <;> simp

/-- `∂_t (f * g_t) = div 𝐪² ∇ (f * g_t)`. -/
theorem hasDerivAt_heat (h : IsShape q Λ) (hf : Moderate f) (ht : 0 < t) (x : Vec 2) :
    HasDerivAt (fun τ => heat q τ f x)
      (∑ j, ∑ l, (q * q) j l * hess (heat q t f) x j l) t := by
  -- the second derivatives of `f * g_t`
  have second (l : Fin 2) : ∃ D : Fin 3 → ℝ × Vec 2 → ℝ,
      (∀ m, IsCoef (D m)) ∧
      (∀ (j : Fin 2) (y : Vec 2), ker q (D (Fin.succ j)) (t, y) = hess (gauss q t) y j l) ∧
      ∀ j : Fin 2, hess (heat q t f) x j l = conv q (D (Fin.succ j)) f (t, x) := by
    set a := gaussCoef q (Fin.succ l) with ha
    have hac : IsCoef a := isCoef_gaussCoef q _
    obtain ⟨a', ha', hda⟩ := exists_deriv_coef hac
    set D : Fin 3 → ℝ × Vec 2 → ℝ := fun m p => a' m p + a p * gaussCoef q m p with hDdef
    have hD : ∀ m, IsCoef (D m) := fun m => (ha' m).add (hac.mul (isCoef_gaussCoef q m))
    have hder : ∀ p : ℝ × Vec 2, 0 < p.1 →
        HasFDerivAt (ker q a) (∑ m, ker q (D m) p • dirs m) p := fun p hp =>
      hasFDerivAt_ker h hp (hda p hp.ne')
    refine ⟨D, hD, fun j y => ?_, fun j => ?_⟩
    · have h1 := (hder (t, y) ht).comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
      have e : ker q a ∘ (fun z => (t, z)) = fun z => grad (gauss q t) z l :=
        funext fun z => ker_gaussCoef_succ h l (t, z)
      rw [e] at h1
      change _ = grad (fun z => grad (gauss q t) z l) y j
      rw [grad, h1.fderiv]
      fin_cases j <;> simp [Fin.sum_univ_three, dirs]
    · have h1 := (hasFDerivAt_conv h hf hac hD hder (p := (t, x)) ht).comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
      have e : conv q a f ∘ (fun y => (t, y)) = fun y => grad (heat q t f) y l :=
        funext fun y => by
          rw [grad_heat h hf ht]
          exact integral_congr_ae (ae_of_all _ fun z => by
            simp only [ha, ker_gaussCoef_succ h])
      rw [e] at h1
      change grad (fun y => grad (heat q t f) y l) x j = _
      rw [grad, h1.fderiv]
      fin_cases j <;> simp [Fin.sum_univ_three, dirs]
  choose D hD hker hhess using second
  have h1 := (hasFDerivAt_heat_joint h hf (p := (t, x)) ht).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have e : conv q (fun _ => 1) f ∘ (fun τ => (id τ, x)) = fun τ => heat q τ f x :=
    funext fun τ => conv_one q f τ x
  rw [e] at h1
  refine h1.congr_deriv ?_
  have c0 : (∑ m, conv q (gaussCoef q m) f (t, x) • dirs m) ((1 : ℝ), (0 : Vec 2)) =
      conv q (gaussCoef q 0) f (t, x) := by
    simp [Fin.sum_univ_three, dirs]
  rw [c0]
  have hint (j l : Fin 2) : Integrable fun z =>
      (q * q) j l * (ker q (D l (Fin.succ j)) (t, x - z) * f z) :=
    (integrable_ker_mul h hf (hD l _) ht x).const_mul _
  simp only [hhess, conv, ← integral_const_mul]
  have e2 : ∀ j : Fin 2, (∑ l, ∫ z, (q * q) j l * (ker q (D l (Fin.succ j)) (t, x - z) * f z)) =
      ∫ z, ∑ l, (q * q) j l * (ker q (D l (Fin.succ j)) (t, x - z) * f z) := fun j =>
    (integral_finsetSum _ fun l _ => hint j l).symm
  rw [Finset.sum_congr rfl fun j _ => e2 j,
    ← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint j l]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have heq : ker q (gaussCoef q 0) (t, x - z) =
      ∑ j, ∑ l, (q * q) j l * hess (gauss q t) (x - z) j l := by
    change (-t⁻¹ + gaugeSq q (x - z) / 4 * (t⁻¹ * t⁻¹)) * gauss q t (x - z) = _
    rw [← (hasDerivAt_gauss_time ht.ne' q (x - z)).unique
      (hasDerivAt_gauss_heat h ht.ne' (x - z))]
    ring
  simp only [heq, hker, Finset.sum_mul, mul_assoc]

end HDHC.Plane.P7
