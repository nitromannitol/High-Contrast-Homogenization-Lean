module

public import HDHC.Proofs.CellFour.RecoveredVoltages.Blocks
public import HDHC.Defs.Network.Basic
import HDHC.Defs.Network.Facts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The root mean square over the terminals

Helper for `RecoveredVoltages.Stmt`: the area norm divided by the total weight `2 d` of the
terminals, for the absorption of Step 5 of `c:p4.1i`.
-/

@[expose] public section

namespace HDHC

namespace RecoveredVoltages

noncomputable section

variable {d n : ℕ}

/-- `(ω / 2 d)^{1/2}`. -/
def weight (d n : ℕ) : ℝ := √(contactArea d n / (2 * d))

/-- The root mean square of a function on the terminals. -/
def rms (f : Terminal d n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 fun x => weight d n * f x : Reals (Terminal d n))‖

theorem rms_nonneg (f : Terminal d n → ℝ) : 0 ≤ rms f := norm_nonneg _

theorem weight_nonneg : 0 ≤ weight d n := Real.sqrt_nonneg _

theorem weight_sq : weight d n ^ 2 = contactArea d n / (2 * d) :=
  Real.sq_sqrt (div_nonneg (contactArea_pos d n).le (by positivity))

theorem rms_sq (f : Terminal d n → ℝ) :
    rms f ^ 2 = (2 * (d : ℝ))⁻¹ * ∑ x, contactArea d n * f x ^ 2 := by
  rw [rms, norm_sq_reals, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_pow, weight_sq]; ring

theorem rms_const (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) : rms (fun _ : Terminal d n => a) = a := by
  refine (sq_eq_sq₀ (rms_nonneg _) ha).1 ?_
  have : (d : ℝ) ≠ 0 := by positivity
  rw [rms_sq, ← Finset.sum_mul, sum_contactArea, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero this), one_mul]

theorem rms_le (hd : 1 ≤ d) {f g : Terminal d n → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ a + c * g x) :
    rms f ≤ a + c * rms g := by
  have e : (WithLp.toLp 2 fun x => weight d n * (a + c * g x) : Reals (Terminal d n)) =
      WithLp.toLp 2 (fun _ => weight d n * a) +
        c • WithLp.toLp 2 (fun x => weight d n * g x) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine (norm_reals_le (fun x => mul_nonneg weight_nonneg (hf x))
    fun x => mul_le_mul_of_nonneg_left (h x) weight_nonneg).trans ?_
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact le_of_eq (congrArg₂ (· + ·) (rms_const hd ha) rfl)

/-- The mean of a vector function whose norm is at most `a + 2 g`. -/
theorem norm_areaMean_le_rms {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hd : 1 ≤ d) {h : Terminal d n → V} {g : Terminal d n → ℝ} {a : ℝ}
    (hle : ∀ x, ‖h x‖ ≤ a + 2 * g x) : ‖areaMean h‖ ≤ a + 2 * rms g := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (WithLp.toLp 2 fun _ : Terminal d n => weight d n : Reals (Terminal d n)) =
      WithLp.toLp 2 fun x : Terminal d n => weight d n * (fun _ => (1 : ℝ)) x := by
    simp only [mul_one]
  have hcs : (2 * (d : ℝ))⁻¹ * ∑ x, contactArea d n * g x ≤ rms g := by
    have h2 := real_inner_le_norm
      (WithLp.toLp 2 fun _ : Terminal d n => weight d n : Reals (Terminal d n))
      (WithLp.toLp 2 fun x => weight d n * g x)
    rw [h1] at h2
    change _ ≤ rms (fun _ : Terminal d n => (1 : ℝ)) * rms g at h2
    rw [rms_const hd zero_le_one, one_mul, PiLp.inner_apply] at h2
    refine le_of_eq_of_le ?_ h2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    rw [mul_right_comm, ← sq, weight_sq]; ring
  have e : (2 * (d : ℝ))⁻¹ * ∑ x : Terminal d n, contactArea d n * (a + 2 * g x) =
      a + 2 * ((2 * (d : ℝ))⁻¹ * ∑ x, contactArea d n * g x) := by
    have : ∀ x : Terminal d n, contactArea d n * (a + 2 * g x) =
        contactArea d n * a + 2 * (contactArea d n * g x) := fun x => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_contactArea]
    field_simp
  refine (norm_areaMean_le h).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hle x) (contactArea_pos d n).le) (by positivity)) ?_
  rw [e]
  linarith

/-- The root mean square of the norm is at most the square root of the area norm. -/
theorem rms_norm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hd : 1 ≤ d)
    {f : Terminal d n → V} {X : ℝ} (hX : 0 ≤ X) (hf : areaNormSq f ≤ X ^ 2) :
    rms (fun x => ‖f x‖) ≤ X := by
  refine le_of_sq_le_sq ?_ hX
  rw [rms_sq]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (2 * (d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 := mul_le_mul h1 hf (areaNormSq_nonneg f) zero_le_one
  rwa [one_mul] at h2

end

end RecoveredVoltages

end HDHC
