module

public import HDHC.Defs.Foundation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# `H ∇u` is solenoidal with zero normal trace, for a constant skew matrix `H`

Helpers for `HDHC.ResponseRescaling.Stmt`. The argument follows `HighContrastHomogenization`,
`HCPoly/Entry/Response/Core/OptimizerMeanIdentity.lean:426`
(`isSolenoidalZeroNormalTraceOn_matVecMul_of_skew`): the smooth case by symmetry of the second
derivatives, then density in `H¹₀`.
-/

public section

open MeasureTheory Filter

namespace HDHC.F1

variable {d : ℕ} {U : Set (Vec d)}

/-- Passing to the limit in one factor of an `L²` pairing. -/
private theorem tendsto_integral_mul_of_L2 {μ : Measure (Vec d)} {f : ℕ → Vec d → ℝ}
    {g h : Vec d → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, f n x * h x ∂μ) atTop (nhds (∫ x, g x * h x ∂μ)) := by
  refine tendsto_integral_of_L1' _
    (Eventually.of_forall fun n => (hf n).integrable_mul hh) ?_
  have hbd : ∀ n, eLpNorm ((fun x => f n x * h x) - fun x => g x * h x) 1 μ ≤
      eLpNorm (fun x => f n x - g x) 2 μ * eLpNorm h 2 μ := fun n => by
    have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hh.aestronglyMeasurable
      ((hf n).sub hg).aestronglyMeasurable
    rw [mul_comm]
    refine le_of_eq_of_le (congrArg (fun k => eLpNorm k 1 μ) ?_) h1
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) hbd
  simpa using ENNReal.Tendsto.mul_const hlim (Or.inr hh.eLpNorm_ne_top)

/-- The symmetry `∫ ∂_j ψ ∂_i φ = ∫ ∂_i ψ ∂_j φ` for a smooth test `ψ` and `φ ∈ H¹(U)`. -/
private theorem integral_fderiv_mul_grad_comm (φ : H1Function U) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (i j : Fin d) :
    ∫ x in U, fderiv ℝ ψ x (Pi.single j 1) * φ.grad x i =
      ∫ x in U, fderiv ℝ ψ x (Pi.single i 1) * φ.grad x j := by
  have hD : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ ψ x (Pi.single k 1) := fun k =>
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h : ∀ k l : Fin d, ∫ x in U, φ.toFun x *
        fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single k 1)) x (Pi.single l 1) =
      -∫ x in U, φ.grad x l * fderiv ℝ ψ x (Pi.single k 1) := fun k l =>
    φ.hasWeakGradient l _ (hD k) (hψc.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hψU)
  have hsymm : ∀ x, fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single j 1) := by
    intro x
    have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      ((hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).differentiableAt
    have h2 : IsSymmSndFDerivAt ℝ ψ x :=
      hψ.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using h2 (Pi.single i 1) (Pi.single j 1)
  have h1 := h j i
  simp only [hsymm] at h1
  rw [h i j, neg_inj] at h1
  simpa only [mul_comm] using h1.symm

/-- The same symmetry for `u ∈ H¹₀(U)`, by density. -/
private theorem integral_grad_mul_grad_comm (u : H10Function U) (φ : H1Function U)
    (i j : Fin d) :
    ∫ x in U, u.grad x j * φ.grad x i = ∫ x in U, u.grad x i * φ.grad x j := by
  have hc : ∀ (n : ℕ) (k : Fin d), MemLp (fun x => fderiv ℝ (u.approx n) x (Pi.single k 1)) 2
      (volume.restrict U) := fun n k => (Continuous.memLp_of_hasCompactSupport
    (((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const)
    ((u.approx_hasCompactSupport n).fderiv_apply ℝ _)).restrict U
  have hlim : ∀ k l : Fin d,
      Tendsto (fun n => ∫ x in U, fderiv ℝ (u.approx n) x (Pi.single k 1) * φ.grad x l) atTop
        (nhds (∫ x in U, u.grad x k * φ.grad x l)) := fun k l =>
    tendsto_integral_mul_of_L2 (fun n => hc n k) (u.gradMemL2 k) (φ.gradMemL2 l)
      (u.tendsto_approx_grad k)
  refine tendsto_nhds_unique (hlim j i) ((hlim i j).congr fun n => ?_)
  exact (integral_fderiv_mul_grad_comm φ (u.approx_smooth n) (u.approx_hasCompactSupport n)
    (u.approx_support_subset n) i j).symm

/-- `H ∇u` is solenoidal with zero normal trace for `u ∈ H¹₀(U)` and a constant skew `H`. -/
theorem isSolenoidalZeroNormalTrace_skew_grad {H : Mat d} (hH : IsSkewMat H)
    (u : H10Function U) :
    IsSolenoidalZeroNormalTrace U fun x => matVecMul H (u.grad x) where
  memL2 := MemLp.of_eval fun i =>
    memLp_finsetSum _ fun j _ => (u.gradMemL2 j).const_mul (H i j)
  orthogonal φ := by
    have hint : ∀ i j : Fin d,
        Integrable (fun x => H i j * (u.grad x j * φ.grad x i)) (volume.restrict U) :=
      fun i j => ((u.gradMemL2 j).integrable_mul (φ.gradMemL2 i)).const_mul _
    have hsum : ∫ x in U, vecDot (matVecMul H (u.grad x)) (φ.grad x) =
        ∑ i, ∑ j, H i j * ∫ x in U, u.grad x j * φ.grad x i := by
      have e : (fun x => vecDot (matVecMul H (u.grad x)) (φ.grad x)) =
          fun x => ∑ i, ∑ j, H i j * (u.grad x j * φ.grad x i) := by
        funext x
        simp only [vecDot, matVecMul, Finset.sum_mul, mul_assoc]
      rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint i j]
      simp only [integral_const_mul]
    have hskew : ∀ i j : Fin d, H j i = -H i j := fun i j => by
      have h := congrFun (congrFun hH i) j
      simpa using h
    have hneg : (∑ i, ∑ j, H i j * ∫ x in U, u.grad x j * φ.grad x i) =
        -∑ i, ∑ j, H i j * ∫ x in U, u.grad x j * φ.grad x i := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hskew i j, integral_grad_mul_grad_comm u φ j i, neg_mul]
    rw [hsum]
    linarith only [hneg]

end HDHC.F1
