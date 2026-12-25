import HDHCPlane.Statements.Boundary.Cutoffs
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The cut-off functions exist: proof of `Cutoffs.Stmt`

`t` is the mollification of `max 2 dist` at scale `1/2`, and `η` is the mollification at scale `1/4`
of `min 1 (max 0 (2 (dist - 3/4)))`.
-/

open MeasureTheory
open scoped ContDiff Convolution

namespace HDHC.Plane

namespace P12

/-- The mollification `∫ φ(y) h(x - y) dy`. -/
noncomputable def moll (φ h : Vec 2 → ℝ) (x : Vec 2) : ℝ := ∫ y, φ y * h (x - y)

theorem moll_eq_convolution (φ h : Vec 2 → ℝ) :
    moll φ h = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := rfl

theorem integrable_moll {φ h : Vec 2 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hh : Continuous h) (x : Vec 2) : Integrable fun y => φ y * h (x - y) :=
  (hφ.mul (hh.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hc.mul_right

theorem contDiff_moll {φ h : Vec 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hh : Continuous h) : ContDiff ℝ ∞ (moll φ h) := by
  rw [moll_eq_convolution]
  exact hc.contDiff_convolution_left _ hφ hh.locallyIntegrable

/-- The derivative of the mollification falls on the kernel. -/
theorem fderiv_moll_apply {φ h : Vec 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hh : Continuous h) (x v : Vec 2) :
    fderiv ℝ (moll φ h) x v = moll (fun y => fderiv ℝ φ y v) h x := by
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) (hφ.of_le (by simp)) hh.locallyIntegrable x
  rw [moll_eq_convolution, h1.fderiv]
  have h2 := (hc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).precompL (Vec 2)) (μ := volume)
    (hφ.continuous_fderiv (by simp)) hh.locallyIntegrable x
  rw [convolution_def, ContinuousLinearMap.integral_apply h2]
  rfl

theorem abs_moll_sub_le {φ h : Vec 2 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hh : Continuous h) {K : ℝ} (hK : ∀ x y, |h x - h y| ≤ K * ‖x - y‖) (x x' : Vec 2) :
    |moll φ h x - moll φ h x'| ≤ (∫ y, |φ y|) * (K * ‖x - x'‖) := by
  have h1 := integrable_moll hφ hc hh x
  have h2 := integrable_moll hφ hc hh x'
  have h3 : Integrable fun y => |φ y| := (hφ.integrable_of_hasCompactSupport hc).abs
  rw [moll, moll, ← integral_sub h1 h2, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h3.mul_const _) (ae_of_all _ fun y => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((hK _ _).trans (le_of_eq ?_)) (abs_nonneg _)
  rw [sub_sub_sub_cancel_right]

theorem abs_fderiv_moll_le {φ h : Vec 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hh : Continuous h) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x y, |h x - h y| ≤ K * ‖x - y‖)
    (x v : Vec 2) : |fderiv ℝ (moll φ h) x v| ≤ (∫ y, |φ y|) * K * ‖v‖ := by
  have hI : 0 ≤ ∫ y, |φ y| := integral_nonneg fun _ => abs_nonneg _
  have h1 : LipschitzWith (Real.toNNReal ((∫ y, |φ y|) * K)) (moll φ h) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hI hK0), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
      mul_assoc]
    exact abs_moll_sub_le hφ.continuous hc hh hK a b
  have h2 := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) h1
  rw [Real.coe_toNNReal _ (mul_nonneg hI hK0)] at h2
  rw [← Real.norm_eq_abs]
  exact (fderiv ℝ (moll φ h) x).le_of_opNorm_le h2 v

/-- A matrix with entries bounded by `b` has operator norm at most `2 b`. -/
theorem opNorm_le_two_mul {M : Mat 2} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |M i j| ≤ b) :
    opNorm M ≤ 2 * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hM : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M v‖ ^ 2 =
      (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 1 0 * v 0 + M 1 1 * v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have row : ∀ i, (M i 0 * v 0 + M i 1 * v 1) ^ 2 ≤ 2 * b ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    intro i
    have h0 : M i 0 ^ 2 ≤ b ^ 2 := sq_le_sq' (neg_le_of_abs_le (h i 0)) (le_of_abs_le (h i 0))
    have h1 : M i 1 ^ 2 ≤ b ^ 2 := sq_le_sq' (neg_le_of_abs_le (h i 1)) (le_of_abs_le (h i 1))
    have hcs : (M i 0 * v 0 + M i 1 * v 1) ^ 2 ≤
        (M i 0 ^ 2 + M i 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (M i 0 * v 1 - M i 1 * v 0)]
    refine hcs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [mul_pow, hv, hM]
  have := add_le_add (row 0) (row 1)
  linarith

theorem vecLen_grad_le_of_abs_fderiv_le {f : Vec 2 → ℝ} {x : Vec 2} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, |fderiv ℝ f x v| ≤ B * ‖v‖) : vecLen (grad f x) ≤ B := by
  set g := grad f x with hg
  have h1 : fderiv ℝ f x g = vecNormSq g := by
    have e : g = g 0 • Pi.single 0 1 + g 1 • Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, smul_eq_mul]
    rfl
  have h2 : ‖g‖ ≤ vecLen g := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun j => g j * g j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h3 : vecNormSq g ≤ B * vecLen g := by
    rw [← h1]
    exact (le_abs_self _).trans ((h g).trans (mul_le_mul_of_nonneg_left h2 hB))
  have h4 : vecLen g ^ 2 = vecNormSq g := Real.sq_sqrt (vecNormSq_nonneg g)
  rcases (show 0 ≤ vecLen g from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hB
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq, h4]
    exact h3

/-- The entries of the second derivative of a mollified Lipschitz function. -/
theorem abs_hess_moll_le {φ h : Vec 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hh : Continuous h) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x y, |h x - h y| ≤ K * ‖x - y‖)
    (x : Vec 2) (i j : Fin 2) :
    |hess (moll φ h) x i j| ≤ (∫ y, |fderiv ℝ φ y (Pi.single j 1)|) * K := by
  have e : (fun z => grad (moll φ h) z j) =
      moll (fun y => fderiv ℝ φ y (Pi.single j 1)) h :=
    funext fun z => fderiv_moll_apply hφ hc hh z _
  have hφ' : ContDiff ℝ ∞ fun y => fderiv ℝ φ y (Pi.single j 1) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have := abs_fderiv_moll_le hφ' (hc.fderiv_apply ℝ (Pi.single j 1)) hh hK0 hK x
    (Pi.single i 1)
  rw [hess, Matrix.of_apply, e, grad]
  refine this.trans (le_of_eq ?_)
  have : ‖(Pi.single i 1 : Vec 2)‖ = 1 := by rw [Pi.norm_single, norm_one]
  rw [this, mul_one]

/-! ## The mollifiers -/

/-- A bump of support in the square `‖y‖ < R`, of integral one. -/
noncomputable def bumpOf (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Vec 2) :=
  ⟨R / 2, R, by positivity, by linarith⟩

variable {R : ℝ} (hR : 0 < R)

noncomputable def moll₀ : Vec 2 → ℝ := (bumpOf R hR).normed volume

theorem contDiff_moll₀ : ContDiff ℝ ∞ (moll₀ hR) := (bumpOf R hR).contDiff_normed

theorem hasCompactSupport_moll₀ : HasCompactSupport (moll₀ hR) :=
  (bumpOf R hR).hasCompactSupport_normed

theorem moll₀_nonneg (y : Vec 2) : 0 ≤ moll₀ hR y := (bumpOf R hR).nonneg_normed y

theorem integral_moll₀ : ∫ y, moll₀ hR y = 1 := (bumpOf R hR).integral_normed

theorem integral_abs_moll₀ : ∫ y, |moll₀ hR y| = 1 := by
  simp only [abs_of_nonneg (moll₀_nonneg hR _)]
  exact integral_moll₀ hR

theorem norm_lt_of_moll₀_ne_zero {y : Vec 2} (hy : moll₀ hR y ≠ 0) : ‖y‖ < R := by
  have h : y ∈ Function.support ((bumpOf R hR).normed volume) := hy
  rw [(bumpOf R hR).support_normed_eq, mem_ball_zero_iff] at h
  exact h

/-- Bounds of `h` on the square of side `2 R` about `x` pass to the mollification. -/
theorem le_moll₀ {h : Vec 2 → ℝ} (hh : Continuous h) {x : Vec 2} {c : ℝ}
    (hc : ∀ y, ‖y‖ < R → c ≤ h (x - y)) : c ≤ moll (moll₀ hR) h x := by
  have h1 : c = ∫ y, moll₀ hR y * c := by rw [integral_mul_const, integral_moll₀, one_mul]
  rw [h1]
  refine integral_mono
    (((contDiff_moll₀ hR).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_moll₀ hR)).mul_const c)
    (integrable_moll (contDiff_moll₀ hR).continuous (hasCompactSupport_moll₀ hR) hh x)
    fun y => ?_
  by_cases hy : moll₀ hR y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (hc y (norm_lt_of_moll₀_ne_zero hR hy)) (moll₀_nonneg hR y)

theorem moll₀_le {h : Vec 2 → ℝ} (hh : Continuous h) {x : Vec 2} {c : ℝ}
    (hc : ∀ y, ‖y‖ < R → h (x - y) ≤ c) : moll (moll₀ hR) h x ≤ c := by
  have h1 : c = ∫ y, moll₀ hR y * c := by rw [integral_mul_const, integral_moll₀, one_mul]
  rw [h1]
  refine integral_mono
    (integrable_moll (contDiff_moll₀ hR).continuous (hasCompactSupport_moll₀ hR) hh x)
    (((contDiff_moll₀ hR).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_moll₀ hR)).mul_const c)
    fun y => ?_
  by_cases hy : moll₀ hR y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (hc y (norm_lt_of_moll₀_ne_zero hR hy)) (moll₀_nonneg hR y)

/-! ## The distance to the boundary -/

theorem abs_bdryDist_sub_le (L : ℕ) (x y : Vec 2) : |bdryDist L x - bdryDist L y| ≤ ‖x - y‖ := by
  unfold bdryDist
  rw [max_comm, max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_norm_sub_norm_le x y

theorem continuous_bdryDist (L : ℕ) : Continuous (bdryDist L) := by
  unfold bdryDist
  fun_prop

theorem abs_bdryDist_shift_le (L : ℕ) (x y : Vec 2) :
    |bdryDist L (x - y) - bdryDist L x| ≤ ‖y‖ := by
  refine (abs_bdryDist_sub_le L _ _).trans (le_of_eq ?_)
  rw [sub_sub_cancel_left, norm_neg]

end P12

open P12 in
/-- The functions `t` and `η` exist. -/
theorem Cutoffs.proof : Cutoffs.Stmt := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  set D : (R : ℝ) → 0 < R → Fin 2 → ℝ := fun R hR j =>
    ∫ y, |fderiv ℝ (moll₀ hR) y (Pi.single j 1)| with hD
  have hD0 : ∀ R hR j, 0 ≤ D R hR j := fun R hR j => integral_nonneg fun _ => abs_nonneg _
  set A : ℝ := D _ h2 0 + D _ h2 1 with hA
  set B : ℝ := D _ h4 0 + D _ h4 1 with hB
  have hA0 : 0 ≤ A := add_nonneg (hD0 _ h2 0) (hD0 _ h2 1)
  have hB0 : 0 ≤ B := add_nonneg (hD0 _ h4 0) (hD0 _ h4 1)
  refine ⟨1 + 2 * A + (2 + 4 * B), by linarith, fun L _ => ?_⟩
  set h₁ : Vec 2 → ℝ := fun x => max 2 (bdryDist L x) with hh₁
  set h₂ : Vec 2 → ℝ := fun x => min 1 (max 0 (2 * (bdryDist L x - 3 / 4))) with hh₂
  have c₁ : Continuous h₁ := continuous_const.max (continuous_bdryDist L)
  have c₂ : Continuous h₂ :=
    continuous_const.min (continuous_const.max
      (continuous_const.mul ((continuous_bdryDist L).sub continuous_const)))
  have l₁ : ∀ x y, |h₁ x - h₁ y| ≤ 1 * ‖x - y‖ := by
    intro x y
    rw [one_mul]
    refine le_trans ?_ (abs_bdryDist_sub_le L x y)
    simp only [hh₁, max_comm (2 : ℝ)]
    exact abs_max_sub_max_le_abs _ _ _
  have l₂ : ∀ x y, |h₂ x - h₂ y| ≤ 2 * ‖x - y‖ := by
    intro x y
    have k1 : |h₂ x - h₂ y| ≤ |2 * (bdryDist L x - 3 / 4) - 2 * (bdryDist L y - 3 / 4)| := by
      simp only [hh₂]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), max_comm (0 : ℝ),
        max_comm (0 : ℝ)]
      exact abs_max_sub_max_le_abs _ _ _
    have k2 : 2 * (bdryDist L x - 3 / 4) - 2 * (bdryDist L y - 3 / 4) =
        2 * (bdryDist L x - bdryDist L y) := by ring
    rw [k2, abs_mul, abs_two] at k1
    exact k1.trans (mul_le_mul_of_nonneg_left (abs_bdryDist_sub_le L x y) zero_le_two)
  set t := moll (moll₀ h2) h₁ with ht
  set η := moll (moll₀ h4) h₂ with hη
  refine ⟨t, η, ?_⟩
  have s₁ := contDiff_moll₀ h2
  have s₂ := contDiff_moll₀ h4
  have k₁ := hasCompactSupport_moll₀ h2
  have k₂ := hasCompactSupport_moll₀ h4
  have near : ∀ {R : ℝ} {x y : Vec 2}, ‖y‖ < R →
      bdryDist L x - R ≤ bdryDist L (x - y) ∧ bdryDist L (x - y) ≤ bdryDist L x + R := by
    intro R x y hy
    have := abs_le.1 ((abs_bdryDist_shift_le L x y).trans hy.le)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have grad_t : ∀ x, vecLen (grad t x) ≤ 1 := by
    intro x
    refine vecLen_grad_le_of_abs_fderiv_le zero_le_one fun v => ?_
    have := abs_fderiv_moll_le s₁ k₁ c₁ zero_le_one l₁ x v
    rwa [integral_abs_moll₀, one_mul] at this
  have hess_t : ∀ x, opNorm (hess t x) ≤ 2 * A := by
    intro x
    refine opNorm_le_two_mul hA0 fun i j => ?_
    refine (abs_hess_moll_le s₁ k₁ c₁ zero_le_one l₁ x i j).trans ?_
    rw [mul_one]
    change D _ h2 j ≤ A
    fin_cases j
    · exact le_add_of_nonneg_right (hD0 _ h2 1)
    · exact le_add_of_nonneg_left (hD0 _ h2 0)
  have grad_η : ∀ x, vecLen (grad η x) ≤ 2 := by
    intro x
    refine vecLen_grad_le_of_abs_fderiv_le zero_le_two fun v => ?_
    have := abs_fderiv_moll_le s₂ k₂ c₂ zero_le_two l₂ x v
    rwa [integral_abs_moll₀, one_mul] at this
  have hess_η : ∀ x, opNorm (hess η x) ≤ 4 * B := by
    intro x
    have e : 4 * B = 2 * (2 * B) := by ring
    rw [e]
    refine opNorm_le_two_mul (by positivity) fun i j => ?_
    refine (abs_hess_moll_le s₂ k₂ c₂ zero_le_two l₂ x i j).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    change D _ h4 j ≤ B
    fin_cases j
    · exact le_add_of_nonneg_right (hD0 _ h4 1)
    · exact le_add_of_nonneg_left (hD0 _ h4 0)
  refine
    { contDiff_t := contDiff_moll s₁ k₁ c₁
      two_le := fun x => le_moll₀ h2 c₁ fun y _ => le_max_left _ _
      grad_t_le := grad_t
      hess_t_le := fun x => (hess_t x).trans (by linarith)
      t_eq_two := fun x hx => ?_
      le_t := fun x => ?_
      contDiff_η := contDiff_moll s₂ k₂ c₂
      η_nonneg := fun x => le_moll₀ h4 c₂ fun y _ => le_min zero_le_one (le_max_left _ _)
      η_le_one := fun x => moll₀_le h4 c₂ fun y _ => min_le_left _ _
      η_eq_one := fun x hx => ?_
      η_eq_zero := fun x hx => ?_
      deriv_η_le := fun x => (add_le_add (grad_η x) (hess_η x)).trans (by linarith) }
  · refine le_antisymm (moll₀_le h2 c₁ fun y hy => ?_)
      (le_moll₀ h2 c₁ fun y _ => le_max_left _ _)
    exact max_le le_rfl (by linarith [(near (x := x) hy).2])
  · exact le_moll₀ h2 c₁ fun y hy => le_trans (near hy).1 (le_max_right _ _)
  · refine le_antisymm (moll₀_le h4 c₂ fun y _ => min_le_left _ _)
      (le_moll₀ h4 c₂ fun y hy => le_min le_rfl (le_max_of_le_right ?_))
    linarith [(near (x := x) hy).1]
  · refine le_antisymm (moll₀_le h4 c₂ fun y hy => ?_)
      (le_moll₀ h4 c₂ fun y _ => le_min zero_le_one (le_max_left _ _))
    refine (min_le_right _ _).trans (max_le le_rfl ?_)
    linarith [(near (x := x) hy).2]

end HDHC.Plane
