module

public import HDHC.Proofs.LowerBound.Integrals
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# The test function

Target: `HDHC.LowerBound.Stmt`. `F(x) = zeta(x_1) (1 - 4 (x_2 + L/2))_+`. A bounded Lipschitz
function is in `H¹` of every cube, with its line derivatives as weak gradient (Rademacher). So `F`
is an admissible test for a field with zero divergence and zero normal trace.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace HDHC.LowerBound

variable {d : ℕ}

/-- A bounded Lipschitz function as an element of `H¹` of a cube. -/
noncomputable def H1OfLipschitz (Q : Cube d) {f : Vec d → ℝ} {C : NNReal} (hf : LipschitzWith C f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : H1Function Q.toSet where
  toFun := f
  grad := fun x j => lineDeriv ℝ f x (Pi.single j 1)
  memL2 := by
    have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
    exact MemLp.of_bound hf.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  gradMemL2 := fun j => by
    have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
    exact MemLp.of_bound (measurable_lineDeriv hf.continuous).aestronglyMeasurable
      (C * ‖(Pi.single j 1 : Vec d)‖)
      (Eventually.of_forall fun x => norm_lineDeriv_le_of_lipschitz ℝ hf)
  hasWeakGradient := fun j ψ h1 h2 h3 => by
    obtain ⟨D, hD⟩ := h1.lipschitzWith_of_hasCompactSupport h2 (by simp)
    have hψ : ∀ x, x ∉ Q.toSet → ψ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)
    have hψ' : ∀ x, x ∉ Q.toSet → fderiv ℝ ψ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (h3 (tsupport_fderiv_subset ℝ h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψ' x hx, zero_apply, mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hψ x hx, mul_zero],
      hf.integral_lineDeriv_mul_eq hD h2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h : lineDeriv ℝ ψ x (-Pi.single j 1) = -(fderiv ℝ ψ x) (Pi.single j 1) := by
      rw [(h1.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    simp only [h]
    ring

/-- The product `tent(x_i) ramp(x_k)`. -/
noncomputable def testFun (c : ℝ) (i k : Fin d) (x : Vec d) : ℝ := tent (x i) * ramp c (x k)

theorem norm_testFun_le (c : ℝ) (i k : Fin d) (x : Vec d) : ‖testFun c i k x‖ ≤ 4 := by
  rw [Real.norm_eq_abs, testFun, abs_of_nonneg (mul_nonneg (tent_nonneg _) (ramp_nonneg _ _))]
  calc tent (x i) * ramp c (x k) ≤ 4 * 1 :=
        mul_le_mul (tent_le _) (ramp_le_one _ _) (ramp_nonneg _ _) (by norm_num)
    _ = 4 := mul_one _

theorem lipschitzWith_testFun (c : ℝ) (i k : Fin d) : LipschitzWith 32 (testFun c i k) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hi := lipschitzWith_tent.dist_le_mul (x i) (y i)
  have hk := (lipschitzWith_ramp c).dist_le_mul (x k) (y k)
  have hxi := dist_le_pi_dist x y i
  have hxk := dist_le_pi_dist x y k
  rw [Real.dist_eq] at hi hk
  norm_num only [NNReal.coe_ofNat] at hi hk ⊢
  rw [Real.dist_eq, testFun, testFun,
    show tent (x i) * ramp c (x k) - tent (y i) * ramp c (y k) =
      (tent (x i) - tent (y i)) * ramp c (x k) + tent (y i) * (ramp c (x k) - ramp c (y k)) by
      ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (ramp_nonneg c (x k)), abs_of_nonneg (tent_nonneg (y i))]
  have h1 : |tent (x i) - tent (y i)| * ramp c (x k) ≤ 16 * dist x y * 1 :=
    mul_le_mul (hi.trans (mul_le_mul_of_nonneg_left hxi (by norm_num))) (ramp_le_one _ _)
      (ramp_nonneg _ _) (by positivity)
  have h2 : tent (y i) * |ramp c (x k) - ramp c (y k)| ≤ 4 * (4 * dist x y) :=
    mul_le_mul (tent_le _) (hk.trans (mul_le_mul_of_nonneg_left hxk (by norm_num)))
      (abs_nonneg _) (by norm_num)
  linarith

/-- The test function of the paper as an element of `H¹(Q)`. -/
noncomputable def testH1 (Q : Cube d) (c : ℝ) (i k : Fin d) : H1Function Q.toSet :=
  H1OfLipschitz Q (lipschitzWith_testFun c i k) (norm_testFun_le c i k)

/-! ## Its gradient -/

theorem testH1_grad_first (Q : Cube d) (c : ℝ) {i k : Fin d} (hik : i ≠ k) (x : Vec d) :
    (testH1 Q c i k).grad x i = deriv tent (x i) * ramp c (x k) := by
  change deriv (fun t : ℝ => testFun c i k (x + t • Pi.single i 1)) 0 = _
  have h : (fun t : ℝ => testFun c i k (x + t • Pi.single i 1)) =
      fun t => tent (x i + t) * ramp c (x k) := by
    funext t
    simp [testFun, hik.symm]
  rw [h, deriv_mul_const_field, deriv_comp_const_add, add_zero]

theorem testH1_grad_second (Q : Cube d) (c : ℝ) {i k : Fin d} (hik : i ≠ k) (x : Vec d) :
    (testH1 Q c i k).grad x k = tent (x i) * deriv (ramp c) (x k) := by
  change deriv (fun t : ℝ => testFun c i k (x + t • Pi.single k 1)) 0 = _
  have h : (fun t : ℝ => testFun c i k (x + t • Pi.single k 1)) =
      fun t => tent (x i) * ramp c (x k + t) := by
    funext t
    simp [testFun, hik]
  rw [h, deriv_const_mul_field, deriv_comp_const_add, add_zero]

theorem testH1_grad_other (Q : Cube d) (c : ℝ) {i k j : Fin d} (hji : j ≠ i) (hjk : j ≠ k)
    (x : Vec d) : (testH1 Q c i k).grad x j = 0 := by
  change deriv (fun t : ℝ => testFun c i k (x + t • Pi.single j 1)) 0 = _
  have h : (fun t : ℝ => testFun c i k (x + t • Pi.single j 1)) = fun _ => testFun c i k x := by
    funext t
    simp [testFun, hji.symm, hjk.symm]
  rw [h, deriv_const]

end HDHC.LowerBound
