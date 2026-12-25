module

public import HDHC.Statements.Network.PerturbedMinimizer
import HDHC.Proofs.Network.PerturbedMinimizer.Convexity
import Mathlib.Analysis.Convex.Continuous

/-!
# Proof of `PerturbedMinimizer.Stmt`

Target: `PerturbedMinimizer.Stmt`. The function `F u = H u + a · u + Ψ y u` is such that `F - 3/8
|u|²` is convex, and it is coercive. All estimates for its minimizer follow from the quadratic
growth of `F` and the quadratic bounds for `Ψ`; no subgradient of `H` is used.
-/

public section

namespace HDHC

variable {m : ℕ} {H : Volt m → ℝ}

/-- A function `H` with `H - |·|²/2` convex has a lower bound `c - C |u|`. -/
private theorem exists_lower_bound
    (hH : ConvexOn ℝ Set.univ (fun u => H u - ‖u‖ ^ 2 / 2)) :
    ∃ c C : ℝ, ∀ u : Volt m, c + ‖u‖ ^ 2 / 2 - C * ‖u‖ ≤ H u := by
  obtain ⟨h, hh⟩ : ∃ h : Volt m → ℝ, ∀ u, h u = H u - ‖u‖ ^ 2 / 2 := ⟨_, fun _ => rfl⟩
  have hconv : ConvexOn ℝ Set.univ h := by rw [funext hh]; exact hH
  have hcont : Continuous h :=
    continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Volt m) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  have h0 : h z ≤ h 0 := hz (Metric.mem_closedBall_self zero_le_one)
  refine ⟨h z, h 0 - h z, fun u => ?_⟩
  have key : h z - (h 0 - h z) * ‖u‖ ≤ h u := by
    rcases le_or_gt ‖u‖ 1 with hu | hu
    · have h1 : h z ≤ h u := hz (mem_closedBall_zero_iff.2 hu)
      have h2 := mul_nonneg (sub_nonneg.2 h0) (norm_nonneg u)
      linarith
    · have hu0 : 0 < ‖u‖ := zero_lt_one.trans hu
      have h1 : h z ≤ h (‖u‖⁻¹ • u) := hz <| mem_closedBall_zero_iff.2 <| by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
      have h2 := hconv.2 (Set.mem_univ 0) (Set.mem_univ u)
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hu.le)) (inv_nonneg.2 hu0.le) (sub_add_cancel 1 _)
      rw [smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hu0.le
      have h4 : ‖u‖ * ((1 - ‖u‖⁻¹) * h 0 + ‖u‖⁻¹ * h u) = (‖u‖ - 1) * h 0 + h u := by
        field_simp
      linear_combination h3 + h4 + h0
  rw [hh u] at key
  linear_combination key

variable {Ψ : Volt m → ℝ} {g : Volt m → Volt m}

/-- The function `F` has a minimizer, with quadratic growth around it. -/
private theorem exists_minimizer
    (hH : ConvexOn ℝ Set.univ (fun u => H u - ‖u‖ ^ 2 / 2))
    (hΨ : ∀ a, HasGradientAt Ψ (g a) a) (hg : ∀ a b, ‖g a - g b‖ ≤ 1 / 4 * ‖a - b‖)
    (a : Volt m) :
    ∃ u : Volt m, ∀ w, H u + inner ℝ a u + Ψ u + 3 / 8 * ‖w - u‖ ^ 2
      ≤ H w + inner ℝ a w + Ψ w := by
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun x => (hΨ x).continuousAt
  have hHc : Continuous H := by
    have h1 : Continuous fun u => H u - ‖u‖ ^ 2 / 2 :=
      continuousOn_univ.1 (hH.continuousOn isOpen_univ)
    have h2 := h1.add (show Continuous fun u : Volt m => ‖u‖ ^ 2 / 2 by fun_prop)
    simpa only [Pi.add_def, sub_add_cancel] using h2
  obtain ⟨F, hF⟩ : ∃ F : Volt m → ℝ, ∀ u, F u = H u + inner ℝ a u + Ψ u := ⟨_, fun _ => rfl⟩
  have hFc : Continuous F := by
    rw [funext hF]
    exact (hHc.add (continuous_const.inner continuous_id)).add hΨc
  -- coercivity
  obtain ⟨c, C, hlow⟩ := exists_lower_bound hH
  have hcoer : Filter.Tendsto F (Filter.cocompact (Volt m)) Filter.atTop := by
    have hq : Filter.Tendsto (fun r : ℝ => c + Ψ 0 + r * (3 / 8 * r - (C + ‖a‖ + ‖g 0‖)))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atTop_mul_atTop₀ ?_)
      simp only [sub_eq_add_neg]
      exact Filter.tendsto_atTop_add_const_right _ _
        (Filter.tendsto_id.const_mul_atTop (by norm_num))
    refine Filter.tendsto_atTop_mono (fun u => ?_) (hq.comp tendsto_norm_cocompact_atTop)
    have h1 := N1.add_le_of_gradient_lipschitz hΨ hg 0 u
    rw [sub_zero] at h1
    have h2 := neg_le_of_abs_le (abs_real_inner_le_norm a u)
    have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (g 0) u)
    have h4 := hlow u
    simp only [Function.comp, hF]
    linear_combination h1 + h2 + h3 + h4
  obtain ⟨u, hu⟩ := hFc.exists_forall_le hcoer
  refine ⟨u, fun w => ?_⟩
  -- quadratic growth
  have hK : ConvexOn ℝ Set.univ (fun x => F x - 3 / 4 / 2 * ‖x‖ ^ 2) := by
    have h1 : ConvexOn ℝ Set.univ (fun x => Ψ x + ‖x‖ ^ 2 / 8) := by
      refine ⟨convex_univ, fun x _ z _ s t hs ht hst => ?_⟩
      have key : ∀ v w : Volt m, Ψ v + ‖v‖ ^ 2 / 8 + inner ℝ (g v + (4 : ℝ)⁻¹ • v) (w - v)
          ≤ Ψ w + ‖w‖ ^ 2 / 8 := by
        intro v w
        have h := N1.add_le_of_gradient_lipschitz hΨ hg v w
        rw [norm_sub_sq_real] at h
        rw [inner_add_left, real_inner_smul_left, inner_sub_right v, real_inner_self_eq_norm_sq,
          real_inner_comm w v]
        linear_combination h
      obtain ⟨p, hp⟩ : ∃ p, p = s • x + t • z := ⟨_, rfl⟩
      have hx := mul_le_mul_of_nonneg_left (key p x) hs
      have hz := mul_le_mul_of_nonneg_left (key p z) ht
      have h0 : s • (x - p) + t • (z - p) = 0 := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul, hp, sub_self]
      have h2 := congrArg (inner ℝ (g p + (4 : ℝ)⁻¹ • p)) h0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right] at h2
      simp only [smul_eq_mul, ← hp]
      linear_combination hx + hz - h2 - (Ψ p + ‖p‖ ^ 2 / 8) * hst
    have h2 := (hH.add ((innerₛₗ ℝ a).convexOn convex_univ)).add h1
    refine h2.congr fun x _ => ?_
    simp only [Pi.add_apply, innerₛₗ_apply_apply, hF]
    ring
  have h := N1.growth_of_convexOn (s := 0) hK u w fun t _ _ => by
    rw [mul_zero, add_zero]
    exact hu _
  rw [add_zero, hF, hF] at h
  linear_combination h

/-- The last clause: a point where `-(a + g v)` is a subgradient of `H` minimizes `F`. -/
private theorem growth_of_subgradient
    (hH : ConvexOn ℝ Set.univ (fun u => H u - ‖u‖ ^ 2 / 2))
    (hΨ : ∀ a, HasGradientAt Ψ (g a) a) (hg : ∀ a b, ‖g a - g b‖ ≤ 1 / 4 * ‖a - b‖)
    (a v : Volt m) (hv : ∀ w, H v - inner ℝ (a + g v) (w - v) ≤ H w) (w : Volt m) :
    H v + inner ℝ a v + Ψ v + 3 / 8 * ‖w - v‖ ^ 2 ≤ H w + inner ℝ a w + Ψ w := by
  have hK : ConvexOn ℝ Set.univ (fun u => H u - 1 / 2 * ‖u‖ ^ 2) := by
    refine hH.congr fun x _ => ?_
    ring
  have h1 := N1.growth_of_convexOn (s := -inner ℝ (a + g v) (w - v)) hK v w fun t _ _ => by
    have h := hv ((1 - t) • v + t • w)
    have e : (1 - t) • v + t • w - v = t • (w - v) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [e, real_inner_smul_right] at h
    linear_combination h
  have h2 := N1.add_le_of_gradient_lipschitz hΨ hg v w
  rw [inner_add_left, inner_sub_right a] at h1
  linear_combination h1 + h2

theorem PerturbedMinimizer.proof : PerturbedMinimizer.Stmt := by
  intro m H hH Y Ψ g hΨ hg
  choose u hu using fun y a => exists_minimizer hH (hΨ y) (hg y) a
  obtain ⟨φ, hφ⟩ : ∃ φ : Y → Volt m → ℝ,
      ∀ y a, φ y a = H (u y a) + inner ℝ a (u y a) + Ψ y (u y a) := ⟨_, fun _ _ => rfl⟩
  have huniq : ∀ y a w, w ≠ u y a → φ y a < H w + inner ℝ a w + Ψ y w := by
    intro y a w hw
    have h1 := hu y a w
    have h2 : 0 < ‖w - u y a‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
    rw [hφ]
    nlinarith
  have hlip : ∀ y a b, ‖u y a - u y b‖ ≤ 2 * ‖a - b‖ := by
    intro y a b
    have h1 := hu y a (u y b)
    have h2 := hu y b (u y a)
    rw [norm_sub_rev] at h1
    have h3 := real_inner_le_norm (a - b) (u y b - u y a)
    rw [norm_sub_rev (u y b)] at h3
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at h3
    have h4 : 3 / 4 * ‖u y a - u y b‖ ^ 2 ≤ ‖a - b‖ * ‖u y a - u y b‖ := by
      linear_combination h1 + h2 + h3
    nlinarith [norm_nonneg (u y a - u y b), norm_nonneg (a - b)]
  refine ⟨u, φ, hφ, huniq, hlip, fun y a => ?_, fun x y a => ?_, fun y a v hv => ?_⟩
  · rw [hasGradientAt_iff_isLittleO]
    have hO : (fun b => φ y b - φ y a - inner ℝ (u y a) (b - a))
        =O[nhds a] fun b => ‖b - a‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun b => ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_le]
      have h1 := hu y b (u y a)
      have h2 := hu y a (u y b)
      have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (b - a) (u y b - u y a))
      have h4 := mul_le_mul_of_nonneg_left (hlip y b a) (norm_nonneg (b - a))
      rw [inner_sub_left, inner_sub_right, inner_sub_right] at h3
      rw [hφ, hφ, real_inner_comm (b - a), inner_sub_left]
      have h5 := sq_nonneg ‖u y a - u y b‖
      have h6 := sq_nonneg ‖u y b - u y a‖
      have h7 := sq_nonneg ‖b - a‖
      constructor
      · linear_combination h2 + h3 + h4 + 3 / 8 * h6
      · linear_combination h1 + 3 / 8 * h5 + 2 * h7
    exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two |>.comp_tendsto
      (tendsto_sub_nhds_zero_iff.2 Filter.tendsto_id))
  · have h1 := hu y a (u x a)
    have h2 := hu x a (u y a)
    rw [norm_sub_rev] at h2
    have h3 := N1.add_le_of_gradient_lipschitz (hΨ x) (hg x) (u y a) (u x a)
    have h4 := N1.le_add_of_gradient_lipschitz (hΨ y) (hg y) (u y a) (u x a)
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (g x (u y a) - g y (u y a))
      (u x a - u y a))
    rw [inner_sub_left] at h5
    have h6 : 1 / 2 * ‖u x a - u y a‖ ^ 2
        ≤ ‖g x (u y a) - g y (u y a)‖ * ‖u x a - u y a‖ := by
      linear_combination h1 + h2 + h3 + h4 + h5
    nlinarith [norm_nonneg (u x a - u y a), norm_nonneg (g x (u y a) - g y (u y a))]
  · by_contra h
    have h1 := growth_of_subgradient hH (hΨ y) (hg y) a v hv (u y a)
    have h2 := huniq y a v (Ne.symm h)
    have h3 := sq_nonneg ‖u y a - v‖
    rw [hφ] at h2
    linarith

end HDHC
