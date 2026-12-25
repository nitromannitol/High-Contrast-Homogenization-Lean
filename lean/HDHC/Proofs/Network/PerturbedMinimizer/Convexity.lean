module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Function

/-!
# Two inequalities of convex calculus

Helpers for `PerturbedMinimizer.Stmt`: the quadratic bound for a function with a Lipschitz gradient,
and the quadratic growth of a function `F` for which `F - c/2 |·|²` is convex.
-/

public section

namespace HDHC.N1

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `ψ` has the gradient `g` with Lipschitz constant `L`, then
`ψ w - ψ v - ⟨g v, w - v⟩ ≤ L/2 |w - v|²`. -/
theorem le_add_of_gradient_lipschitz {ψ : E → ℝ} {g : E → E} {L : ℝ}
    (hψ : ∀ a, HasGradientAt ψ (g a) a) (hg : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖) (v w : E) :
    ψ w ≤ ψ v + inner ℝ (g v) (w - v) + L / 2 * ‖w - v‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ t, φ t = ψ (v + t • (w - v)) -
      t * inner ℝ (g v) (w - v) - L / 2 * ‖w - v‖ ^ 2 * t ^ 2 := ⟨_, fun _ => rfl⟩
  have hd : ∀ t : ℝ, HasDerivAt φ (inner ℝ (g (v + t • (w - v))) (w - v) -
      inner ℝ (g v) (w - v) - L * ‖w - v‖ ^ 2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => v + s • (w - v)) (w - v) t := by
      simpa using ((hasDerivAt_id t).smul_const (w - v)).const_add v
    have h2 := (hψ (v + t • (w - v))).hasFDerivAt.comp_hasDerivAt t h1
    rw [toDual_apply_apply] at h2
    have h3 := (h2.sub ((hasDerivAt_id t).mul_const (inner ℝ (g v) (w - v)))).sub
      ((hasDerivAt_pow 2 t).const_mul (L / 2 * ‖w - v‖ ^ 2))
    rw [funext hφ]
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have h1 := real_inner_le_norm (g (v + t • (w - v)) - g v) (w - v)
    have h2 := hg (v + t • (w - v)) v
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h2
    rw [inner_sub_left] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (w - v))
    linear_combination h1 + h3
  have h := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  rw [hφ, hφ] at h
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  linear_combination h

/-- The same bound from below. -/
theorem add_le_of_gradient_lipschitz {ψ : E → ℝ} {g : E → E} {L : ℝ}
    (hψ : ∀ a, HasGradientAt ψ (g a) a) (hg : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖) (v w : E) :
    ψ v + inner ℝ (g v) (w - v) - L / 2 * ‖w - v‖ ^ 2 ≤ ψ w := by
  have hn : ∀ a, HasGradientAt (fun x => -ψ x) (-g a) a := fun a => by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hψ a).hasFDerivAt.neg
  have h := le_add_of_gradient_lipschitz (L := L) hn
    (fun a b => by rw [neg_sub_neg, norm_sub_rev]; exact hg a b) v w
  rw [inner_neg_left] at h
  linear_combination h

omit [CompleteSpace E] in
/-- If `F - c/2 |·|²` is convex and `F` is at least `F v + t s` at the point `v + t (w - v)` for all
small `t > 0`, then `F v + s + c/2 |w - v|² ≤ F w`. -/
theorem growth_of_convexOn {F : E → ℝ} {c s : ℝ}
    (hF : ConvexOn ℝ Set.univ (fun u => F u - c / 2 * ‖u‖ ^ 2)) (v w : E)
    (h : ∀ t : ℝ, 0 < t → t < 1 → F v + t * s ≤ F ((1 - t) • v + t • w)) :
    F v + s + c / 2 * ‖w - v‖ ^ 2 ≤ F w := by
  have key : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
      F v + s + (1 - t) * (c / 2 * ‖w - v‖ ^ 2) ≤ F w := by
    intro t ht
    have h1 := hF.2 (Set.mem_univ v) (Set.mem_univ w) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have h2 : ‖(1 - t) • v + t • w‖ ^ 2
        = (1 - t) * ‖v‖ ^ 2 + t * ‖w‖ ^ 2 - t * (1 - t) * ‖w - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
        inner_smul_right, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le),
        Real.norm_of_nonneg ht.1.le, real_inner_comm w v]
      simp only [conj_trivial]
      ring
    simp only [smul_eq_mul, h2] at h1
    have h3 := h t ht.1 ht.2
    refine le_of_mul_le_mul_left ?_ ht.1
    linear_combination h1 + h3
  have hlim : Filter.Tendsto (fun t : ℝ => F v + s + (1 - t) * (c / 2 * ‖w - v‖ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F v + s + (1 - 0) * (c / 2 * ‖w - v‖ ^ 2))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, one_mul] at hlim
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) key)

end HDHC.N1
