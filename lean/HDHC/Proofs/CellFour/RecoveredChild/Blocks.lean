module

public import HDHC.Defs.Network.Class
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Voltages with two blocks, and multiplication by multiplier values

Helpers for `RecoveredChild.Stmt`.
-/

@[expose] public section

namespace HDHC

namespace RecoveredChild

noncomputable section

variable {p q : ℕ}

/-- The voltage with the blocks `a` and `b`. -/
def join (a : Volt p) (b : Volt q) : Volt (p + q) := WithLp.toLp 2 (Fin.append a b)

/-- The first block. -/
def fst (v : Volt (p + q)) : Volt p := WithLp.toLp 2 fun i => v (Fin.castAdd q i)

/-- The second block. -/
def snd (v : Volt (p + q)) : Volt q := WithLp.toLp 2 fun i => v (Fin.natAdd p i)

@[simp] theorem fst_join (a : Volt p) (b : Volt q) : fst (join a b) = a := by ext; simp [fst, join]

@[simp] theorem snd_join (a : Volt p) (b : Volt q) : snd (join a b) = b := by ext; simp [snd, join]

theorem inner_split (u v : Volt (p + q)) :
    inner ℝ u v = inner ℝ (fst u) (fst v) + inner ℝ (snd u) (snd v) := by
  simp [PiLp.inner_apply, Fin.sum_univ_add, fst, snd]

theorem norm_split (u : Volt (p + q)) : ‖u‖ ^ 2 = ‖fst u‖ ^ 2 + ‖snd u‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, fst, snd]

@[simp] theorem fst_sub (u v : Volt (p + q)) : fst (u - v) = fst u - fst v := by ext; simp [fst]

@[simp] theorem snd_sub (u v : Volt (p + q)) : snd (u - v) = snd u - snd v := by ext; simp [snd]

@[simp] theorem fst_add (u v : Volt (p + q)) : fst (u + v) = fst u + fst v := by ext; simp [fst]

@[simp] theorem snd_add (u v : Volt (p + q)) : snd (u + v) = snd u + snd v := by ext; simp [snd]

theorem ext_split {u v : Volt (p + q)} (h1 : fst u = fst v) (h2 : snd u = snd v) : u = v := by
  have : ‖u - v‖ ^ 2 = 0 := by rw [norm_split]; simp [h1, h2]
  exact sub_eq_zero.1 (norm_eq_zero.1 (by simpa using this))

theorem norm_fst_le (u : Volt (p + q)) : ‖fst u‖ ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_split u]; linarith [sq_nonneg ‖snd u‖]

theorem norm_snd_le (u : Volt (p + q)) : ‖snd u‖ ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_split u]; linarith [sq_nonneg ‖fst u‖]

theorem norm_le_add (u : Volt (p + q)) : ‖u‖ ≤ ‖fst u‖ + ‖snd u‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_split u]; nlinarith [mul_nonneg (norm_nonneg (fst u)) (norm_nonneg (snd u))]

/-- The first block, as a continuous linear map. -/
def fstL : Volt (p + q) →L[ℝ] Volt p := LinearMap.toContinuousLinearMap
  { toFun := fst, map_add' := fst_add, map_smul' := fun c u => by ext; simp [fst] }

/-- The second block, as a continuous linear map. -/
def sndL : Volt (p + q) →L[ℝ] Volt q := LinearMap.toContinuousLinearMap
  { toFun := snd, map_add' := snd_add, map_smul' := fun c u => by ext; simp [snd] }

/-- The inclusion of the first block. -/
def inlL : Volt p →L[ℝ] Volt (p + q) := LinearMap.toContinuousLinearMap
  { toFun := fun a => join a 0
    map_add' := fun u v => ext_split (by simp) (by simp)
    map_smul' := fun c u => ext_split (by ext; simp [fst, join]) (by ext; simp [snd, join]) }

/-- Multiplication by the values of the multipliers. -/
def mulV (m : Fin q → ℝ) (v : Volt q) : Volt q := WithLp.toLp 2 fun i => m i * v i

theorem mulV_sub (m : Fin q → ℝ) (v w : Volt q) : mulV m v - mulV m w = mulV m (v - w) := by
  ext i; simp [mulV, mul_sub]

theorem mulV_sub_left (m m' : Fin q → ℝ) (v : Volt q) :
    mulV m v - mulV m' v = mulV (fun i => m i - m' i) v := by
  ext i; simp [mulV, sub_mul]

theorem norm_mulV_le {m : Fin q → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |m i| ≤ r) (v : Volt q) :
    ‖mulV m v‖ ≤ r * ‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mulV, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.1 (h i)).1])
    (abs_le.1 (h i)).2) (sq_nonneg _)

theorem hasGradientAt_mulV (m : Fin q → ℝ) (v : Volt q) :
    HasGradientAt (fun v : Volt q => 1 / 2 * ∑ i, m i * v i ^ 2) (mulV m v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : ∀ i, HasFDerivAt (fun v : Volt q => v i) (EuclideanSpace.proj i : Volt q →L[ℝ] ℝ) v :=
    fun i => (EuclideanSpace.proj i : Volt q →L[ℝ] ℝ).hasFDerivAt
  have := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((h i).pow 2).const_mul (m i)).const_mul (1 / 2)
  refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [smul_apply, sum_apply, PiLp.proj_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, mulV, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end

end RecoveredChild

end HDHC
