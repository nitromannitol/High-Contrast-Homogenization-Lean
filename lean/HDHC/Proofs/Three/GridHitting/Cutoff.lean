module

public import HDHC.Defs.Compact.Minimum
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# A smooth cutoff and its finite differences

Helpers for `GridHitting.Stmt`: the cutoff `g₀`, equal to one on `B(0,2)` and zero off `B(0,3)`, the
bounds of its derivatives, and Taylor bounds for central differences.
-/

public section

open MeasureTheory Matrix Set
open scoped ContDiff

namespace HDHC.GridHit

variable {d : ℕ}

/-- The cutoff `g₀`. -/
@[expose] noncomputable def cut (w : Vec d) : ℝ := Real.smoothTransition ((9 - vecNormSq w) / 5)

/-- The gradient of `g₀`. -/
@[expose] noncomputable def cutGrad (w : Vec d) : Vec d := fun j => fderiv ℝ cut w (Pi.single j 1)

theorem contDiff_vecNormSq : ContDiff ℝ ∞ fun w : Vec d => vecNormSq w := by
  simp only [vecNormSq, vecDot]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

theorem contDiff_cut : ContDiff ℝ ∞ (cut (d := d)) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_vecNormSq).div_const 5)

theorem cut_eq_one {w : Vec d} (h : vecNormSq w ≤ 4) : cut w = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem cut_eq_zero {w : Vec d} (h : 9 ≤ vecNormSq w) : cut w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [div_le_iff₀ (by norm_num)]
    linarith)

theorem abs_apply_le_of_sq {w : Vec d} {R : ℝ} (hR : 0 ≤ R) (h : vecNormSq w ≤ R ^ 2)
    (i : Fin d) : |w i| ≤ R := by
  refine abs_le_of_sq_le_sq (le_trans ?_ h) hR
  rw [sq]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem hasCompactSupport_cut : HasCompactSupport (cut (d := d)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 3) fun w hw => ?_
  refine cut_eq_zero ?_
  by_contra h
  rw [not_le] at h
  refine hw ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  exact fun i => abs_apply_le_of_sq (by norm_num) (by linarith) i

theorem contDiff_cutGrad : ContDiff ℝ ∞ (cutGrad (d := d)) :=
  contDiff_pi.2 fun _ =>
    (contDiff_cut.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_cutGrad : HasCompactSupport (cutGrad (d := d)) := by
  refine (hasCompactSupport_cut.fderiv ℝ).comp_left
    (g := fun (L : Vec d →L[ℝ] ℝ) (j : Fin d) => L (Pi.single j 1)) ?_
  funext j
  rfl

theorem cutGrad_eq_zero {w : Vec d} (h : vecNormSq w < 4 ∨ 9 < vecNormSq w) :
    cutGrad w = 0 := by
  have hc : Continuous fun w : Vec d => vecNormSq w := contDiff_vecNormSq.continuous
  have h0 : ∃ c : ℝ, cut =ᶠ[nhds w] fun _ => c := by
    rcases h with h | h
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with v hv
      exact cut_eq_one (le_of_lt hv)
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with v hv
      exact cut_eq_zero (le_of_lt hv)
  obtain ⟨c, h0⟩ := h0
  funext j
  simp [cutGrad, h0.fderiv_eq]

/-! ## Directional derivatives -/

/-- The derivative of `f` in the direction `e`. -/
@[expose] noncomputable def dir (e : Vec d) (f : Vec d → ℝ) : Vec d → ℝ := fun u => fderiv ℝ f u e

theorem contDiff_dir {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (e : Vec d) :
    ContDiff ℝ ∞ (dir e f) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_dir {f : Vec d → ℝ} (hf : HasCompactSupport f) (e : Vec d) :
    HasCompactSupport (dir e f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L e) rfl

theorem hasDerivAt_line {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (w e : Vec d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (w + t • e)) (dir e f (w + t • e)) t := by
  have h : HasDerivAt (fun t : ℝ => w + t • e) e t := by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add w
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h

theorem sum_single (v : Vec d) : ∑ i, v i • Pi.single (M := fun _ => ℝ) i 1 = v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

theorem dir_eq_sum (e : Vec d) (f : Vec d → ℝ) (u : Vec d) :
    dir e f u = ∑ i, e i * dir (Pi.single i 1) f u := by
  conv_lhs => rw [← sum_single e]
  simp only [dir, map_sum, map_smul, smul_eq_mul]

private theorem dir_sum_mul {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → Vec d → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (e u : Vec d) :
    dir e (fun u => ∑ i ∈ s, c i * f i u) u = ∑ i ∈ s, c i * dir e (f i) u := by
  have h : HasFDerivAt (fun u => ∑ i ∈ s, c i * f i u) (∑ i ∈ s, c i • fderiv ℝ (f i) u) u :=
    HasFDerivAt.fun_sum fun i _ => (((hf i).differentiable (by simp) u).hasFDerivAt).const_mul _
  simp only [dir, h.fderiv, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]

private theorem exists_abs_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ u, |f u| ≤ C := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf.continuous
  exact ⟨max C 0, le_max_right _ _, fun u => (hC u).trans (le_max_left _ _)⟩

private theorem abs_sum_mul_le {a : Vec d} {f : Fin d → ℝ} {C : ℝ}
    (h : ∀ i, |f i| ≤ C) : |∑ i, a i * f i| ≤ d * C * ‖a‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖a‖ * C) fun i _ => ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)
  rw [abs_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm a i) (h i) (abs_nonneg _) (norm_nonneg _)

/-- A smooth compactly supported function has bounded derivatives. -/
theorem exists_dir_bound {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ (a u : Vec d), |dir a f u| ≤ C * ‖a‖ := by
  have h := fun i => exists_abs_le (contDiff_dir hf (Pi.single i 1))
    (hasCompactSupport_dir hs (Pi.single i 1))
  choose C hC0 hC using h
  refine ⟨d * ∑ i, C i, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hC0 i),
    fun a u => ?_⟩
  rw [dir_eq_sum]
  exact abs_sum_mul_le fun i =>
    (hC i u).trans (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i))

theorem exists_dir_bound₂ {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ (a b u : Vec d), |dir a (dir b f) u| ≤ C * ‖a‖ * ‖b‖ := by
  have h := fun i => exists_dir_bound (contDiff_dir hf (Pi.single i 1))
    (hasCompactSupport_dir hs (Pi.single i 1))
  choose C hC0 hC using h
  refine ⟨d * ∑ i, C i, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hC0 i),
    fun a b u => ?_⟩
  have e : dir b f = fun u => ∑ i, b i * dir (Pi.single i 1) f u := by
    funext u
    exact dir_eq_sum b f u
  rw [e, dir_sum_mul _ _ _ fun i => contDiff_dir hf _]
  refine (abs_sum_mul_le (C := (∑ i, C i) * ‖a‖) fun i => ?_).trans_eq (by ring)
  exact (hC i a u).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)) (norm_nonneg _))

theorem exists_dir_bound₃ {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ (a b c u : Vec d),
      |dir a (dir b (dir c f)) u| ≤ C * ‖a‖ * ‖b‖ * ‖c‖ := by
  have h := fun i => exists_dir_bound₂ (contDiff_dir hf (Pi.single i 1))
    (hasCompactSupport_dir hs (Pi.single i 1))
  choose C hC0 hC using h
  refine ⟨d * ∑ i, C i, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hC0 i),
    fun a b c u => ?_⟩
  have e : dir c f = fun u => ∑ i, c i * dir (Pi.single i 1) f u := by
    funext u
    exact dir_eq_sum c f u
  have e' : dir b (dir c f) = fun u => ∑ i, c i * dir b (dir (Pi.single i 1) f) u := by
    funext u
    rw [e, dir_sum_mul _ _ _ fun i => contDiff_dir hf _]
  rw [e', dir_sum_mul _ _ _ fun i => contDiff_dir (contDiff_dir hf _) _]
  refine (abs_sum_mul_le (C := (∑ i, C i) * ‖a‖ * ‖b‖) fun i => ?_).trans_eq (by ring)
  refine (hC i a b u).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)) (norm_nonneg _)) (norm_nonneg _)

/-- All derivatives of the components of `∇g₀` are bounded. -/
theorem exists_cutGrad_bounds (d : ℕ) : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
    ∀ k (w : Vec d), ‖iteratedFDeriv ℝ k (cutGrad (d := d)) w‖ ≤ M k := by
  have h : ∀ k : ℕ, ∃ C, ∀ w : Vec d, ‖iteratedFDeriv ℝ k (cutGrad (d := d)) w‖ ≤ C := fun k =>
    (hasCompactSupport_cutGrad.iteratedFDeriv k).exists_bound_of_continuous
      (contDiff_cutGrad.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using h
  exact ⟨fun k => max (C k) 0, fun k => le_max_right _ _,
    fun k w => (hC k w).trans (le_max_left _ _)⟩

/-! ## Taylor bounds -/

private theorem abs_le_of_deriv {φ φ' : ℝ → ℝ} (h : ∀ t, HasDerivAt φ (φ' t) t) (h0 : φ 0 = 0)
    {B x : ℝ} (hB : ∀ t ∈ uIcc 0 x, |φ' t| ≤ B) : |φ x| ≤ B * |x| := by
  have h1 := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h t).hasDerivWithinAt) hB left_mem_uIcc right_mem_uIcc
  rwa [h0, sub_zero, sub_zero] at h1

private theorem abs_le_of_mem_uIcc {x t r : ℝ} (hx : |x| ≤ r) (ht : t ∈ uIcc 0 x) : |t| ≤ r := by
  have h := abs_sub_left_of_mem_uIcc ht
  rw [sub_zero, sub_zero] at h
  exact h.trans hx

/-- The central difference. -/
theorem abs_central_le {f₀ f₁ f₂ f₃ : ℝ → ℝ} (h0 : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h1 : ∀ t, HasDerivAt f₁ (f₂ t) t) (h2 : ∀ t, HasDerivAt f₂ (f₃ t) t) {B : ℝ}
    (h3 : ∀ t, |f₃ t| ≤ B) : |(f₀ 1 - f₀ (-1)) / 2 - f₁ 0| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h3 0)
  have r2 : ∀ x : ℝ, |x| ≤ 1 → |f₂ x - f₂ 0| ≤ B := fun x hx => by
    refine (abs_le_of_deriv (φ := fun t => f₂ t - f₂ 0) (fun t => (h2 t).sub_const _)
      (sub_self _) fun t _ => h3 t).trans ?_
    exact mul_le_of_le_one_right hB hx
  have r1 : ∀ x : ℝ, |x| ≤ 1 → |f₁ x - f₁ 0 - f₂ 0 * x| ≤ B := fun x hx => by
    have hd : ∀ t, HasDerivAt (fun t => f₁ t - f₁ 0 - f₂ 0 * t) (f₂ t - f₂ 0) t := fun t => by
      simpa using ((h1 t).sub_const (f₁ 0)).fun_sub ((hasDerivAt_id' t).const_mul (f₂ 0))
    refine (abs_le_of_deriv hd (by simp) fun t ht => r2 t (abs_le_of_mem_uIcc hx ht)).trans ?_
    exact mul_le_of_le_one_right hB hx
  have r0 : ∀ x : ℝ, |x| ≤ 1 → |f₀ x - f₀ 0 - f₁ 0 * x - f₂ 0 * (x ^ 2 / 2)| ≤ B := fun x hx => by
    have hd : ∀ t, HasDerivAt (fun t => f₀ t - f₀ 0 - f₁ 0 * t - f₂ 0 * (t ^ 2 / 2))
        (f₁ t - f₁ 0 - f₂ 0 * t) t := fun t => by
      have h4 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      simpa using (((h0 t).sub_const (f₀ 0)).fun_sub
        ((hasDerivAt_id' t).const_mul (f₁ 0))).fun_sub (h4.const_mul (f₂ 0))
    refine (abs_le_of_deriv hd (by simp) fun t ht => r1 t (abs_le_of_mem_uIcc hx ht)).trans ?_
    exact mul_le_of_le_one_right hB hx
  have a := abs_le.1 (r0 1 (by norm_num))
  have b := abs_le.1 (r0 (-1) (by norm_num))
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The mean of the two ends and the middle. -/
theorem abs_midpoint_le {h₀ h₁ h₂ : ℝ → ℝ} (e0 : ∀ t, HasDerivAt h₀ (h₁ t) t)
    (e1 : ∀ t, HasDerivAt h₁ (h₂ t) t) {B : ℝ} (e2 : ∀ t, |h₂ t| ≤ B) :
    |(h₀ 0 + h₀ 1) / 2 - h₀ (1 / 2)| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (e2 0)
  have r1 : ∀ x : ℝ, |x| ≤ 1 → |h₁ (x + 1 / 2) - h₁ (1 / 2)| ≤ B := fun x hx => by
    have hd : ∀ t, HasDerivAt (fun t => h₁ (t + 1 / 2) - h₁ (1 / 2)) (h₂ (t + 1 / 2)) t :=
      fun t => ((e1 _).comp_add_const t (1 / 2)).sub_const _
    refine (abs_le_of_deriv hd (by simp) fun t _ => e2 _).trans ?_
    exact mul_le_of_le_one_right hB hx
  have r0 : ∀ x : ℝ, |x| ≤ 1 → |h₀ (x + 1 / 2) - h₀ (1 / 2) - h₁ (1 / 2) * x| ≤ B := fun x hx => by
    have hd : ∀ t, HasDerivAt (fun t => h₀ (t + 1 / 2) - h₀ (1 / 2) - h₁ (1 / 2) * t)
        (h₁ (t + 1 / 2) - h₁ (1 / 2)) t := fun t => by
      simpa using (((e0 _).comp_add_const t (1 / 2)).sub_const (h₀ (1 / 2))).fun_sub
        ((hasDerivAt_id' t).const_mul (h₁ (1 / 2)))
    refine (abs_le_of_deriv hd (by simp) fun t ht => r1 t (abs_le_of_mem_uIcc hx ht)).trans ?_
    exact mul_le_of_le_one_right hB hx
  have a := abs_le.1 (r0 (1 / 2) (by norm_num [abs_of_pos]))
  have b := abs_le.1 (r0 (-(1 / 2)) (by norm_num [abs_of_pos]))
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at a
  rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num] at b
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end HDHC.GridHit
