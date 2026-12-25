module

public import HDHC.Proofs.Compact.LocalMeasurement.Multilinear
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Integration by parts for the skew part

Helper of `LocalMeasurement.Stmt` (node C17a). For a Lipschitz function `W` with compact support,
a smooth `η` and a skew matrix `K`: `∫ W (K ∇η) · ∇W = 0`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ContDiff NNReal

namespace HDHC.K11

variable {d : ℕ}

theorem sum_skew_mul_symm {K S : Mat d} (hK : Kᵀ = -K) (hS : Sᵀ = S) :
    ∑ i, ∑ j, K i j * S i j = 0 := by
  have h1 : ∀ i j, K j i = -K i j := fun i j => by
    have := congrFun (congrFun hK i) j
    simpa only [transpose_apply, Matrix.neg_apply] using this
  have h2 : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hS i) j
    simpa only [transpose_apply] using this
  have h3 : ∑ i, ∑ j, K i j * S i j = -∑ i, ∑ j, K i j * S i j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h1, h2, neg_mul]
  linarith

/-- The vector field `K ∇η` has divergence zero. -/
theorem sum_fderiv_skew_grad {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) {K : Mat d} (hK : Kᵀ = -K)
    (y : Vec d) :
    ∑ i, fderiv ℝ (fun y => (K *ᵥ vecGrad η y) i) y (Pi.single i 1) = 0 := by
  set S : Mat d := Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ η) y (Pi.single i 1) (Pi.single j 1) with hS
  have hdη : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (m := ∞) (by exact_mod_cast le_top)
  have hsym : Sᵀ = S := by
    ext i j
    have h := (hη.contDiffAt (x := y)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact h (Pi.single j 1) (Pi.single i 1)
  have h1 : ∀ i, fderiv ℝ (fun y => (K *ᵥ vecGrad η y) i) y (Pi.single i 1) =
      ∑ j, K i j * S i j := by
    intro i
    have h2 : (fun y => (K *ᵥ vecGrad η y) i) =
        fun y => ∑ j, K i j * fderiv ℝ η y (Pi.single j 1) := rfl
    have h3 : ∀ j, HasFDerivAt (fun y => fderiv ℝ η y (Pi.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Vec d)).comp
          (fderiv ℝ (fderiv ℝ η) y)) y := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Vec d)).hasFDerivAt.comp y
        (hdη.differentiable (by simp) y).hasFDerivAt
    have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
      (h3 j).const_mul (K i j)
    rw [h2, h4.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  simp only [h1]
  exact sum_skew_mul_symm hK hsym

theorem integral_mul_skew_lineDeriv {W η : Vec d → ℝ} {C : ℝ≥0} (hW : LipschitzWith C W)
    (hWc : HasCompactSupport W) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {K : Mat d}
    (hK : Kᵀ = -K) :
    ∫ y, W y * ∑ i, (K *ᵥ vecGrad η y) i * lineDeriv ℝ W y (Pi.single i 1) = 0 := by
  set g : Fin d → Vec d → ℝ := fun i y => (K *ᵥ vecGrad η y) i with hg
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    contDiff_pi.1 (contDiff_mulVec_vecGrad hη K) i
  have hgc : ∀ i, HasCompactSupport (g i) := by
    intro i
    refine HasCompactSupport.intro hηc fun y hy => ?_
    have h0 : fderiv ℝ η y = 0 := by
      have h1 : η =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      rw [h1.fderiv_eq]
      simp
    have h2 : vecGrad η y = 0 := by
      funext j
      simp [vecGrad, h0]
    simp [hg, h2]
  obtain ⟨M, hM⟩ := hWc.exists_bound_of_continuous hW.continuous
  have hF : LipschitzWith (M.toNNReal * C + M.toNNReal * C) fun y => W y * W y := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a)
    have h1 := hW.dist_le_mul a b
    rw [Real.dist_eq] at h1 ⊢
    push_cast
    rw [Real.coe_toNNReal M hM0]
    have h2 : W a * W a - W b * W b = W a * (W a - W b) + W b * (W a - W b) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul (hM a) h1 (abs_nonneg _) hM0)
      (mul_le_mul (hM b) h1 (abs_nonneg _) hM0)
  have hFc : HasCompactSupport fun y => W y * W y := hWc.mul_right
  have hint : ∀ i, Integrable fun y => lineDeriv ℝ (fun y => W y * W y) y (Pi.single i 1) * g i y :=
    by
    intro i
    have h1 := (hgs i).continuous.integrable_of_hasCompactSupport (μ := volume) (hgc i)
    exact h1.bdd_mul (hF.memLp_lineDeriv (Pi.single i 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => norm_lineDeriv_le_of_lipschitz ℝ hF)
  have h1 : ∀ᵐ y ∂(volume : Measure (Vec d)),
      W y * ∑ i, g i y * lineDeriv ℝ W y (Pi.single i 1) =
        1 / 2 * ∑ i, lineDeriv ℝ (fun y => W y * W y) y (Pi.single i 1) * g i y := by
    have h2 : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ i : Fin d,
        LineDifferentiableAt ℝ W y (Pi.single i 1) :=
      ae_all_iff.2 fun i => hW.ae_lineDifferentiableAt (Pi.single i 1)
    filter_upwards [h2] with y hy
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := (hy i).hasLineDerivAt
    have h4 : HasLineDerivAt ℝ (fun y => W y * W y)
        (lineDeriv ℝ W y (Pi.single i 1) * W y + W y * lineDeriv ℝ W y (Pi.single i 1)) y
        (Pi.single i 1) := by
      have h5 := HasDerivAt.mul h3 h3
      simp only [zero_smul, add_zero] at h5
      exact h5
    rw [h4.lineDeriv]
    ring
  rw [integral_congr_ae h1, integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  have h6 : ∀ i, ∫ y, lineDeriv ℝ (fun y => W y * W y) y (Pi.single i 1) * g i y =
      -∫ y, fderiv ℝ (g i) y (Pi.single i 1) * (W y * W y) := by
    intro i
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hgc i) (hgs i) (by simp)
    rw [hF.integral_lineDeriv_mul_eq hD (hgc i), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have h7 := ((hgs i).differentiable (by simp) y).lineDeriv_eq_fderiv (v := -Pi.single i 1)
    dsimp only
    rw [h7, map_neg, neg_mul]
  simp only [h6]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum]
  swap
  · intro i _
    have hc : Continuous fun y => fderiv ℝ (g i) y (Pi.single i 1) * (W y * W y) :=
      (((hgs i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (hW.continuous.mul hW.continuous)
    exact hc.integrable_of_hasCompactSupport hFc.mul_left
  have h8 : (fun y => ∑ i, fderiv ℝ (g i) y (Pi.single i 1) * (W y * W y)) = fun _ => 0 := by
    funext y
    rw [← Finset.sum_mul, sum_fderiv_skew_grad hη hK, zero_mul]
  rw [h8, integral_zero, neg_zero, mul_zero]

end HDHC.K11
