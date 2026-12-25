import HDHCPlane.Proofs.Boundary.InteriorTerm.Kernel
import HDHCPlane.Proofs.Boundary.BoundaryTerms.Tail
import HDHCPlane.Defs.Boundary

/-!
# Derivatives of the layer average `x ↦ (u * g_{t(x)²})(x)`

For `s ≤ t ≤ 2 s` on a cell, the first and second derivatives are bounded by `Λ^m ∫ g_{14 s²}(n - z)
|∇(u * g_{s²/2})(z)| dz`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

open P7

variable {q : Mat 2} {Λ r s : ℝ} {u : Vec 2 → ℝ}

theorem continuous_grad_heat (h : IsShape q Λ) (hu : Moderate u) (hr : 0 < r) (j : Fin 2) :
    Continuous fun z => grad (heat q r u) z j := by
  have h1 := contDiffOn_heat h hu
  have h2 : ContDiff ℝ ∞ (heat q r u) :=
    h1.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x => ⟨hr, mem_univ _⟩
  exact (h2.continuous_fderiv (by simp)).clm_apply continuous_const

/-- `∇(u * g_r)` can be convolved with every Gaussian. -/
theorem moderate_grad_heat (h : IsShape q Λ) (hu : Moderate u) (hr : 0 < r) (j : Fin 2) :
    Moderate fun z => grad (heat q r u) z j := by
  have hc := continuous_grad_heat h hu hr j
  have hd := det_pos' h
  refine ⟨hc.aestronglyMeasurable, fun a ha => ?_⟩
  set τ : ℝ := 1 / (2 * a) with hτ
  have hτ0 : 0 < τ := by positivity
  have hi : Integrable fun z => gauss q τ (0 - z) * grad (heat q r u) z j := by
    refine (grad_semigroup h hu hr hτ0 0 j).1.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [grad_heat h hu hr]
  set c := (4 * Real.pi * τ * q.det)⁻¹ with hc0
  have hc1 : 0 < c := by positivity
  refine (hi.norm.const_mul c⁻¹).mono'
    (hc.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun z => ?_)
  have hg : c * Real.exp (-(a * ‖z‖ ^ 2)) ≤ gauss q τ (0 - z) := by
    rw [zero_sub, gauss_neg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc1.le
    have h1 := gaugeSq_le_norm h z
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have e : a * ‖z‖ ^ 2 * (4 * τ) = 2 * ‖z‖ ^ 2 := by
      rw [hτ]
      field_simp
      ring
    rw [e]
    exact h1
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (gauss_nonneg h hτ0 _), le_inv_mul_iff₀ hc1]
  calc c * (‖grad (heat q r u) z j‖ * Real.exp (-(a * ‖z‖ ^ 2)))
      = (c * Real.exp (-(a * ‖z‖ ^ 2))) * ‖grad (heat q r u) z j‖ := by ring
    _ ≤ gauss q τ (0 - z) * ‖grad (heat q r u) z j‖ :=
        mul_le_mul_of_nonneg_right hg (norm_nonneg _)

/-- `∇(u * g_{r + τ}) = (∇(u * g_r)) * g_τ`. -/
theorem grad_heat_add (h : IsShape q Λ) (hu : Moderate u) (hr : 0 < r) {τ : ℝ} (hτ : 0 < τ)
    (x : Vec 2) (j : Fin 2) :
    grad (heat q (r + τ) u) x j = heatD q (fun z => grad (heat q r u) z j) [] (τ, x) := by
  change _ = conv q (fun _ => 1) (fun z => grad (heat q r u) z j) (τ, x)
  rw [conv_one, grad_heat h hu (add_pos hr hτ), (grad_semigroup h hu hr hτ x j).2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [grad_heat h hu hr]

/-- `g_{2τ}(x - z) ≤ 28 g_{14 s²}(n - z)` for `x` in the cell of `n` and `s²/2 ≤ τ ≤ 7 s²/2`. -/
theorem gauss_le_cell (h : IsShape q Λ) (hs : 2 ≤ s) {τ : ℝ} (h1 : s ^ 2 / 2 ≤ τ)
    (h2 : τ ≤ 7 * s ^ 2 / 2) {x n : Vec 2} (hx : gaugeSq q (x - n) ≤ 1) (z : Vec 2) :
    gauss q (2 * τ) (x - z) ≤ 28 * gauss q (14 * s ^ 2) (n - z) := by
  have hs2 : 4 ≤ s ^ 2 := by nlinarith
  have hτ : 0 < τ := by linarith
  have hd := det_pos' h
  refine (gauss_shift_le h (mul_pos two_pos hτ) hx z).trans ?_
  have he : Real.exp (1 / (4 * (2 * τ))) ≤ 2 := by
    have h3 : 1 / (4 * (2 * τ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine (Real.exp_le_exp.2 h3).trans ?_
    have h4 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 16) (by norm_num) (by norm_num)
    exact h4.trans (by norm_num)
  have hg : gauss q (2 * (2 * τ)) (n - z) ≤ 7 * gauss q (14 * s ^ 2) (n - z) := by
    unfold gauss
    have hγ := gaugeSq_nonneg q (n - z)
    have hexp : Real.exp (-(gaugeSq q (n - z)) / (4 * (2 * (2 * τ)))) ≤
        Real.exp (-(gaugeSq q (n - z)) / (4 * (14 * s ^ 2))) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hγ (by positivity) (by linarith)
    have hpre : (4 * Real.pi * (2 * (2 * τ)) * q.det)⁻¹ ≤
        7 * (4 * Real.pi * (14 * s ^ 2) * q.det)⁻¹ := by
      have e : 7 * (4 * Real.pi * (14 * s ^ 2) * q.det)⁻¹ =
          (4 * Real.pi * (2 * s ^ 2) * q.det)⁻¹ := by
        field_simp
        ring
      rw [e]
      have h5 : 2 * s ^ 2 ≤ 2 * (2 * τ) := by linarith
      have h6 : 0 < 4 * Real.pi * (2 * s ^ 2) * q.det := by positivity
      exact inv_anti₀ h6 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h5 (by positivity)) hd.le)
    refine (mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
    ring
  have h0 := gauss_nonneg h (mul_pos two_pos (mul_pos two_pos hτ)) (n - z)
  calc 2 * Real.exp (1 / (4 * (2 * τ))) * gauss q (2 * (2 * τ)) (n - z)
      ≤ 2 * 2 * (7 * gauss q (14 * s ^ 2) (n - z)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two) hg h0 (by norm_num)
    _ = 28 * gauss q (14 * s ^ 2) (n - z) := by ring

theorem abs_sum_sq_le (h : IsShape q Λ) {f : Fin 2 → Fin 2 → ℝ} {B : ℝ}
    (hf : ∀ a b, |f a b| ≤ B) : |∑ a, ∑ b, (q * q) a b * f a b| ≤ 4 * (2 * Λ ^ 2) * B := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_lambda h)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0 0)
  have hq : ∀ i j, |q i j| ≤ Λ := by
    intro i j
    have h1 := h.le (Pi.single j 1)
    have h2 := vecNormSq_mulVec_le h (Pi.single j 1)
    have e : vecNormSq (Pi.single j 1 : Vec 2) = 1 := by
      fin_cases j <;> simp [vecNormSq, vecDot]
    rw [e, mul_one] at h2
    have h3 : matVecMul q (Pi.single j 1) i = q i j := by
      simp [matVecMul, Pi.single_apply]
    have h4 : q i j ^ 2 ≤ Λ ^ 2 := by
      refine le_trans ?_ h2
      rw [vecNormSq_two]
      rw [← h3]
      fin_cases i <;> simp [sq_nonneg]
    exact abs_le_of_sq_le_sq h4 hΛ
  have hqq : ∀ a b, |(q * q) a b| ≤ 2 * Λ ^ 2 := by
    intro a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hq a 0) (hq 0 b) (abs_nonneg _) hΛ
    have h2 := mul_le_mul (hq a 1) (hq 1 b) (abs_nonneg _) hΛ
    nlinarith
  have key : ∀ a b, |(q * q) a b * f a b| ≤ 2 * Λ ^ 2 * B := fun a b => by
    rw [abs_mul]
    exact mul_le_mul (hqq a b) (hf a b) (abs_nonneg _) (by positivity)
  simp only [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
  have := add_le_add (add_le_add (key 0 0) (key 0 1)) (add_le_add (key 1 0) (key 1 1))
  refine this.trans (le_of_eq ?_)
  ring

/-- The bounds for `∇f` and `∇²f`, `f(x) = (u * g_{t(x)²})(x)`. -/
theorem exists_layer_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ u : Vec 2 → ℝ, Moderate u →
      ∀ t : Vec 2 → ℝ, ContDiff ℝ ∞ t → (∀ x, 2 ≤ t x) → ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ x i, |grad t x i| ≤ 1) → (∀ x i j, |hess t x i j| ≤ C₀) →
      ∀ s : ℝ, 2 ≤ s → ∀ x n : Vec 2, s ≤ t x → t x ≤ 2 * s → gaugeSq q (x - n) ≤ 1 →
      ∀ Y : ℝ, (∀ j, ∫ z, gauss q (14 * s ^ 2) (n - z) *
          |grad (heat q (s ^ 2 / 2) u) z j| ≤ Y) →
        (∀ j, |grad (layerAverage q t u) x j| ≤ K * Λ ^ 2 * Y) ∧
          ∀ k j, |grad (fun y => grad (layerAverage q t u) y j) x k| ≤
            K * (1 + C₀) * Λ ^ 4 * Y := by
  obtain ⟨C0, h00, hC0⟩ := exists_abs_heatD_le 0
  obtain ⟨C1, h10, hC1⟩ := exists_abs_heatD_le 1
  obtain ⟨C2, h20, hC2⟩ := exists_abs_heatD_le 2
  obtain ⟨C3, h30, hC3⟩ := exists_abs_heatD_le 3
  set Cs := 28 * (C0 + C1 + C2 + C3) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨100000 * Cs, by positivity, ?_⟩
  intro Λ q h u hu t ht ht2 C₀ hC₀ hg hH s hs x n hsx hxs hx Y hY
  have hΛ1 : 1 ≤ Λ := one_le_lambda h
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hs0 : 0 < s := by linarith
  have hr : 0 < s ^ 2 / 2 := by positivity
  set G : Fin 2 → Vec 2 → ℝ := fun j z => grad (heat q (s ^ 2 / 2) u) z j with hG
  have mG : ∀ j, Moderate (G j) := fun j => moderate_grad_heat h hu hr j
  set σ : Vec 2 → ℝ := fun y => t y ^ 2 - s ^ 2 / 2 with hσ
  have hsx2 : s ^ 2 ≤ t x ^ 2 := pow_le_pow_left₀ hs0.le hsx 2
  have hxs2 : t x ^ 2 ≤ 4 * s ^ 2 := by
    have := pow_le_pow_left₀ (hs0.le.trans hsx) hxs 2
    nlinarith
  have hσ1 : s ^ 2 / 2 ≤ σ x := by simp only [hσ]; linarith
  have hσ2 : σ x ≤ 7 * s ^ 2 / 2 := by simp only [hσ]; linarith
  have hσ0 : 0 < σ x := hr.trans_le hσ1
  -- the bound for all derivatives of `G_j * g_{σ x}` at `x`
  set M := Cs * Y with hM
  have hY0 : 0 ≤ Y := (integral_nonneg fun z =>
    mul_nonneg (gauss_nonneg h (by positivity) _) (abs_nonneg _)).trans (hY 0)
  have hM0 : 0 ≤ M := mul_nonneg hCs0 hY0
  set δ : ℝ := 2 / s with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have bound : ∀ (j : Fin 2) (l : List (Fin 2)), l.length ≤ 3 →
      |heatD q (G j) l (σ x, x)| ≤ M * δ ^ l.length := by
    intro j l hl
    have gen : ∀ (n' : ℕ) (C : ℝ), l.length = n' → 0 ≤ C → 28 * C ≤ Cs →
        (|heatD q (G j) l (σ x, x)| ≤
          C * σ x ^ (-((n' : ℝ) / 2)) * ∫ z, gauss q (2 * σ x) (x - z) * |G j z|) →
        |heatD q (G j) l (σ x, x)| ≤ M * δ ^ l.length := by
      intro n' C hn hC hCC hb
      have hpow : σ x ^ (-((n' : ℝ) / 2)) ≤ δ ^ n' := by
        have e : σ x ^ (-((n' : ℝ) / 2)) = (√(σ x))⁻¹ ^ n' := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hσ0.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hσ0.le]
          congr 1
          ring
        rw [e]
        refine pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) ?_ _
        have h1 : s / 2 ≤ √(σ x) := by
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith
        have e2 : δ = (s / 2)⁻¹ := by rw [hδ, inv_div]
        rw [e2]
        exact inv_anti₀ (by positivity) h1
      have hint : ∫ z, gauss q (2 * σ x) (x - z) * |G j z| ≤ 28 * Y := by
        have i1 := integrable_gauss_mul h (moderate_abs (mG j)) (mul_pos two_pos hσ0) x
        have i2 := integrable_gauss_mul h (moderate_abs (mG j))
          (show 0 < 14 * s ^ 2 by positivity) n
        refine (integral_mono i1 (i2.const_mul 28) fun z => ?_).trans ?_
        · dsimp only
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (gauss_le_cell h hs hσ1 hσ2 hx z) (abs_nonneg _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hY j) (by norm_num)
      have hI0 : 0 ≤ ∫ z, gauss q (2 * σ x) (x - z) * |G j z| := integral_nonneg fun z =>
        mul_nonneg (gauss_nonneg h (mul_pos two_pos hσ0) _) (abs_nonneg _)
      refine hb.trans ?_
      rw [hn]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hint hI0 (by positivity)).trans ?_
      have h1 : C * δ ^ n' * (28 * Y) = (28 * C * Y) * δ ^ n' := by ring
      rw [h1, hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hY0) (pow_nonneg hδ0 _)
    have h4 : l.length = 0 ∨ l.length = 1 ∨ l.length = 2 ∨ l.length = 3 := by omega
    rcases h4 with e | e | e | e
    · exact gen 0 C0 e h00 (by linarith) (hC0 Λ q h _ (mG j) l e _ hσ0 x)
    · exact gen 1 C1 e h10 (by linarith) (hC1 Λ q h _ (mG j) l e _ hσ0 x)
    · exact gen 2 C2 e h20 (by linarith) (hC2 Λ q h _ (mG j) l e _ hσ0 x)
    · exact gen 3 C3 e h30 (by linarith) (hC3 Λ q h _ (mG j) l e _ hσ0 x)
  -- the gradient near `x`
  set A : Fin 2 → Vec 2 → ℝ := fun j y => heatD q (G j) [] (σ y, y) with hA
  set B : Vec 2 → ℝ := fun y => ∑ a, ∑ b, (q * q) a b * heatD q (G b) [a] (σ y, y) with hB
  set Cf : Fin 2 → Vec 2 → ℝ := fun j y => 2 * t y * grad t y j with hCf
  have htd : Differentiable ℝ t := ht.differentiable (by simp)
  have hσd : Differentiable ℝ σ := fun y => ((htd y).pow 2).sub_const _
  have hgd : ∀ j, Differentiable ℝ fun y => grad t y j := fun j =>
    ((ht.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  have gradσ : ∀ y k, grad σ y k = 2 * t y * grad t y k := by
    intro y k
    have d := ((htd y).hasFDerivAt.pow 2).sub_const (s ^ 2 / 2)
    change fderiv ℝ σ y (Pi.single k 1) = _
    rw [show fderiv ℝ σ y = _ from d.fderiv]
    simp [grad]
  have near : ∀ y, 0 < σ y → ∀ j, grad (layerAverage q t u) y j = A j y + B y * Cf j y := by
    intro y hy j
    have hy2 : 0 < t y ^ 2 := pow_pos (by linarith [ht2 y]) 2
    have hy3 : t y ^ 2 = s ^ 2 / 2 + σ y := by simp only [hσ]; ring
    have d := hasFDerivAt_heatD_comp h hu [] (σ := fun y => t y ^ 2) (x := y)
      ((htd y).pow 2) hy2
    have e0 : layerAverage q t u = fun y => heatD q u [] (t y ^ 2, y) :=
      funext fun z => (conv_one q u (t z ^ 2) z).symm
    have e1 : ∀ k, heatD q u [k] (t y ^ 2, y) = heatD q (G k) [] (σ y, y) := by
      intro k
      have : heatD q u [k] (t y ^ 2, y) = grad (heat q (t y ^ 2) u) y k := by
        have : (fun z => conv q (fun _ => 1) u (t y ^ 2, z)) = heat q (t y ^ 2) u :=
          funext fun z => conv_one q u _ z
        change grad (fun z => conv q (fun _ => 1) u (t y ^ 2, z)) y k = _
        rw [this]
      rw [this, hy3]
      exact grad_heat_add h hu hr hy y k
    have e2 : ∀ a b, heatD q u ([] ++ [a, b]) (t y ^ 2, y) = heatD q (G b) [a] (σ y, y) := by
      intro a b
      change grad (fun z => grad (fun w => conv q (fun _ => 1) u (t y ^ 2, w)) z b) y a =
        grad (fun z => conv q (fun _ => 1) (G b) (σ y, z)) y a
      have : (fun z => grad (fun w => conv q (fun _ => 1) u (t y ^ 2, w)) z b) =
          fun z => conv q (fun _ => 1) (G b) (σ y, z) := by
        funext z
        have : (fun w => conv q (fun _ => 1) u (t y ^ 2, w)) = heat q (t y ^ 2) u :=
          funext fun w => conv_one q u _ w
        rw [this, hy3]
        exact grad_heat_add h hu hr hy z b
      rw [this]
    have e3 : grad (fun y => t y ^ 2) y j = 2 * t y * grad t y j := by
      have d := (htd y).hasFDerivAt.pow 2
      change fderiv ℝ (fun y => t y ^ 2) y (Pi.single j 1) = _
      rw [show fderiv ℝ (fun y => t y ^ 2) y = _ from d.fderiv]
      simp [grad]
    rw [e0, d.2 j]
    simp only [e2, e1, e3, hA, hB, hCf]
    ring
  have hev : ∀ j, (fun y => grad (layerAverage q t u) y j) =ᶠ[nhds x]
      fun y => A j y + B y * Cf j y := by
    intro j
    have hc : Continuous σ := hσd.continuous
    filter_upwards [hc.continuousAt.eventually_const_lt hσ0] with y hy
    exact near y hy j
  have htx : |t x| ≤ 2 * s := by rwa [abs_of_nonneg (hs0.le.trans hsx)]
  have hCfb : ∀ j, |Cf j x| ≤ 4 * s := by
    intro j
    simp only [hCf]
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul htx (hg x j) (abs_nonneg _) (by positivity)
    linarith
  have hBb : |B x| ≤ 4 * (2 * Λ ^ 2) * (M * δ) := by
    refine abs_sum_sq_le h fun a b => ?_
    have := bound b [a] (by simp)
    simpa using this
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
  have hΛ4 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hs0]; exact hs
  have hδs : δ * s = 2 := by rw [hδ]; field_simp
  have hMY : 100000 * Cs * Y = 100000 * M := by rw [hM]; ring
  constructor
  · intro j
    rw [near x hσ0 j]
    have h1 : |A j x| ≤ M := by simpa using bound j [] (by simp)
    have h2 : |B x * Cf j x| ≤ 64 * Λ ^ 2 * M := by
      rw [abs_mul]
      refine (mul_le_mul hBb (hCfb j) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have e : 4 * (2 * Λ ^ 2) * (M * δ) * (4 * s) = 32 * Λ ^ 2 * M * (δ * s) := by ring
      rw [e, hδs]
      ring
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have e : 100000 * Cs * Λ ^ 2 * Y = 100000 * (Λ ^ 2 * M) := by rw [hM]; ring
    rw [e]
    have h3 : M ≤ Λ ^ 2 * M := le_mul_of_one_le_left hM0 hΛ2
    have h4 : 0 ≤ Λ ^ 2 * M := mul_nonneg (sq_nonneg _) hM0
    linarith
  · intro k j
    have dA := hasFDerivAt_heatD_comp h (mG j) [] (σ := σ) (x := x) (hσd x) hσ0
    have dB : ∀ a b : Fin 2, DifferentiableAt ℝ (fun y => heatD q (G b) [a] (σ y, y)) x ∧
        ∀ k, grad (fun y => heatD q (G b) [a] (σ y, y)) x k =
          (∑ c, ∑ d, (q * q) c d * heatD q (G b) ([a] ++ [c, d]) (σ x, x)) * grad σ x k +
            heatD q (G b) (k :: [a]) (σ x, x) := fun a b =>
      hasFDerivAt_heatD_comp h (mG b) [a] (hσd x) hσ0
    have dBt : HasFDerivAt B (∑ a, ∑ b, (q * q) a b •
        fderiv ℝ (fun y => heatD q (G b) [a] (σ y, y)) x) x := by
      refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
      exact (dB a b).1.hasFDerivAt.const_mul _
    have dC : HasFDerivAt (Cf j)
        ((2 * t x) • fderiv ℝ (fun y => grad t y j) x +
          grad t x j • ((2 : ℝ) • fderiv ℝ t x)) x :=
      ((htd x).hasFDerivAt.const_mul 2).mul (hgd j x).hasFDerivAt
    have dAt : HasFDerivAt (A j) (fderiv ℝ (A j) x) x := dA.1.hasFDerivAt
    have d := dAt.add (dBt.mul dC)
    have e : grad (fun y => grad (layerAverage q t u) y j) x k =
        grad (A j) x k +
          (B x * (2 * (t x * hess t x k j + grad t x k * grad t x j)) +
            Cf j x * ∑ a, ∑ b, (q * q) a b *
              grad (fun y => heatD q (G b) [a] (σ y, y)) x k) := by
      change fderiv ℝ (fun y => grad (layerAverage q t u) y j) x (Pi.single k 1) = _
      rw [(hev j).fderiv_eq, show fderiv ℝ (fun y => A j y + B y * Cf j y) x = _ from d.fderiv]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, grad, hess, Matrix.of_apply, hCf]
      ring
    rw [e]
    have hσk : |grad σ x k| ≤ 4 * s := by
      rw [gradσ x k]
      exact hCfb k
    have b1 : |grad (A j) x k| ≤ M + 64 * Λ ^ 2 * M := by
      have e1 : grad (A j) x k = _ := dA.2 k
      rw [e1]
      have h1 : |∑ a, ∑ b, (q * q) a b * heatD q (G j) ([] ++ [a, b]) (σ x, x)| ≤
          4 * (2 * Λ ^ 2) * (M * δ ^ 2) :=
        abs_sum_sq_le h fun a b => by simpa using bound j [a, b] (by simp)
      have h2 : |heatD q (G j) [k] (σ x, x)| ≤ M * δ := by simpa using bound j [k] (by simp)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, add_comm]
      refine add_le_add (h2.trans (mul_le_of_le_one_right hM0 hδ1)) ?_
      refine (mul_le_mul h1 hσk (abs_nonneg _) (by positivity)).trans ?_
      have e2 : 4 * (2 * Λ ^ 2) * (M * δ ^ 2) * (4 * s) = 32 * Λ ^ 2 * M * δ * (δ * s) := by
        ring
      rw [e2, hδs]
      have := mul_le_of_le_one_right (show 0 ≤ 64 * Λ ^ 2 * M by positivity) hδ1
      linarith
    have b2 : |B x * (2 * (t x * hess t x k j + grad t x k * grad t x j))| ≤
        64 * Λ ^ 2 * M * (1 + C₀) := by
      have h1 : |t x * hess t x k j + grad t x k * grad t x j| ≤ 2 * s * C₀ + 1 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul htx (hH x k j) (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact (mul_le_mul (hg x k) (hg x j) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
      rw [abs_mul, abs_mul, abs_two]
      refine (mul_le_mul hBb (mul_le_mul_of_nonneg_left h1 zero_le_two) (by positivity)
        (by positivity)).trans ?_
      have e2 : 4 * (2 * Λ ^ 2) * (M * δ) * (2 * (2 * s * C₀ + 1)) =
          Λ ^ 2 * M * (32 * C₀ * (δ * s) + 16 * δ) := by ring
      rw [e2, hδs]
      have h3 : 32 * C₀ * 2 + 16 * δ ≤ 64 * (1 + C₀) := by linarith
      refine (mul_le_mul_of_nonneg_left h3 (show 0 ≤ Λ ^ 2 * M by positivity)).trans
        (le_of_eq ?_)
      ring
    have b3 : |Cf j x * ∑ a, ∑ b, (q * q) a b *
        grad (fun y => heatD q (G b) [a] (σ y, y)) x k| ≤
        256 * Λ ^ 2 * M + 8192 * Λ ^ 4 * M := by
      have h1 : ∀ a b : Fin 2, |grad (fun y => heatD q (G b) [a] (σ y, y)) x k| ≤
          M * δ ^ 2 + 64 * Λ ^ 2 * M * δ ^ 2 := by
        intro a b
        rw [(dB a b).2 k]
        have h2 : |∑ c, ∑ d, (q * q) c d * heatD q (G b) ([a] ++ [c, d]) (σ x, x)| ≤
            4 * (2 * Λ ^ 2) * (M * δ ^ 3) :=
          abs_sum_sq_le h fun c d => by simpa using bound b [a, c, d] (by simp)
        have h3 : |heatD q (G b) (k :: [a]) (σ x, x)| ≤ M * δ ^ 2 := by
          simpa using bound b [k, a] (by simp)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, add_comm]
        refine add_le_add h3 ?_
        refine (mul_le_mul h2 hσk (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
        have e3 : 4 * (2 * Λ ^ 2) * (M * δ ^ 3) * (4 * s) =
            32 * Λ ^ 2 * M * δ ^ 2 * (δ * s) := by ring
        rw [e3, hδs]
        ring
      have h4 := abs_sum_sq_le h (f := fun a b =>
        grad (fun y => heatD q (G b) [a] (σ y, y)) x k) h1
      rw [abs_mul]
      refine (mul_le_mul (hCfb j) h4 (abs_nonneg _) (by positivity)).trans ?_
      have e2 : 4 * s * (4 * (2 * Λ ^ 2) * (M * δ ^ 2 + 64 * Λ ^ 2 * M * δ ^ 2)) =
          (32 * Λ ^ 2 * M + 2048 * Λ ^ 4 * M) * δ * (δ * s) := by ring
      rw [e2, hδs]
      have := mul_le_of_le_one_right
        (show 0 ≤ (32 * Λ ^ 2 * M + 2048 * Λ ^ 4 * M) * 2 by positivity) hδ1
      have h5 : 0 ≤ Λ ^ 2 * M := by positivity
      have h6 : 0 ≤ Λ ^ 4 * M := by positivity
      linarith
    refine (abs_add_le _ _).trans ((add_le_add b1 ((abs_add_le _ _).trans
      (add_le_add b2 b3))).trans ?_)
    have e2 : 100000 * Cs * (1 + C₀) * Λ ^ 4 * Y = 100000 * ((1 + C₀) * (Λ ^ 4 * M)) := by
      rw [hM]; ring
    rw [e2]
    have h1 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ1
    have m1 : M ≤ Λ ^ 4 * M := le_mul_of_one_le_left hM0 h1
    have m2 : Λ ^ 2 * M ≤ Λ ^ 4 * M := mul_le_mul_of_nonneg_right hΛ4 hM0
    have m3 : 0 ≤ Λ ^ 4 * M := by positivity
    have m4 : 0 ≤ C₀ * (Λ ^ 4 * M) := mul_nonneg hC₀ m3
    have m5 : C₀ * (Λ ^ 2 * M) ≤ C₀ * (Λ ^ 4 * M) := mul_le_mul_of_nonneg_left m2 hC₀
    linarith

end HDHC.Plane.P12
