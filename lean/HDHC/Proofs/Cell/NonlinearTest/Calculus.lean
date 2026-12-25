module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Helpers for `NonlinearTest`: two facts on gradients

The Taylor bound at the initial point for an `L`-Lipschitz gradient, and the growth of a function
whose gradient is bounded by `B (M + |a|)`.
-/

public section

namespace HDHC.NonlinearTestAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem abs_taylor_le {Φ : E → ℝ} {G : E → E} (hΦ : ∀ a, HasGradientAt Φ (G a) a) {L : ℝ}
    (hL : ∀ a b, ‖G a - G b‖ ≤ L * ‖a - b‖) (a b : E) :
    |Φ b - Φ a - inner ℝ (G a) (b - a)| ≤ L / 2 * ‖b - a‖ ^ 2 := by
  set h := b - a with hh
  set f : ℝ → ℝ := fun t => Φ (a + t • h) - Φ a - t * inner ℝ (G a) h with hf
  have hd : ∀ t, HasDerivAt f (inner ℝ (G (a + t • h) - G a) h) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => a + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add a
    have h2 := (hΦ (a + t • h)).hasFDerivAt.comp_hasDerivAt t h1
    rw [InnerProductSpace.toDual_apply_apply] at h2
    have h3 := (h2.sub_const (Φ a)).sub ((hasDerivAt_id t).mul_const (inner ℝ (G a) h))
    rw [one_mul] at h3
    rw [inner_sub_left]
    exact h3
  have hB : ∀ t : ℝ, HasDerivAt (fun t => L / 2 * ‖h‖ ^ 2 * t ^ 2) (L * ‖h‖ ^ 2 * t) t :=
    fun t => by
      have h1 := (hasDerivAt_pow 2 t).const_mul (L / 2 * ‖h‖ ^ 2)
      refine h1.congr_deriv ?_
      push_cast
      ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := f) (f' := fun t => inner ℝ (G (a + t • h) - G a) h)
    (B := fun t => L / 2 * ‖h‖ ^ 2 * t ^ 2) (B' := fun t => L * ‖h‖ ^ 2 * t)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    (by simp [hf]) hB (fun t ht => by
      have h1 := hL (a + t • h) a
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h1
      refine (norm_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg h)).trans_eq ?_
      ring) (Set.right_mem_Icc.2 zero_le_one)
  have e : f 1 = Φ b - Φ a - inner ℝ (G a) h := by
    simp only [hf, one_smul, one_mul, hh, add_sub_cancel]
  rw [e, Real.norm_eq_abs] at key
  refine key.trans_eq ?_
  ring

theorem abs_sub_le_of_gradient_growth {Φ : E → ℝ} {G : E → E} (hΦ : ∀ a, HasGradientAt Φ (G a) a)
    {B M : ℝ} (hB : 0 ≤ B) (hG : ∀ a, ‖G a‖ ≤ B * (M + ‖a‖)) (a b : E) :
    |Φ a - Φ b| ≤ B * (M + ‖a‖ + ‖b‖) * ‖a - b‖ := by
  have h := (convex_segment b a).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Φ)
    (f' := fun c => InnerProductSpace.toDual ℝ E (G c)) (C := B * (M + ‖a‖ + ‖b‖))
    (fun c _ => (hΦ c).hasFDerivAt.hasFDerivWithinAt) (fun c hc => by
      rw [LinearIsometryEquiv.norm_map]
      refine (hG c).trans (mul_le_mul_of_nonneg_left ?_ hB)
      have h1 := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := E))).le_on_segment
        (Set.mem_univ b) (Set.mem_univ a) hc
      have h2 : max ‖b‖ ‖a‖ ≤ ‖a‖ + ‖b‖ :=
        max_le (le_add_of_nonneg_left (norm_nonneg a)) (le_add_of_nonneg_right (norm_nonneg b))
      linarith)
    (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
  rwa [Real.norm_eq_abs] at h

end HDHC.NonlinearTestAux
