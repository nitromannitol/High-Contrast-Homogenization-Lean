import HDHCPlane.Defs.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# A constant skew matrix does not change the equation

For `H` skew and constant, `div (H ∇u) = 0`, and `div (H e) = 0`. This is used for
`HDHC.Plane.InputRescaling.Stmt`. The first lemma is that of
`HDHC/Proofs/Foundation/ResponseRescaling/Skew.lean`, here for a function that has weak derivatives
on `U` and a gradient that is square integrable on compact subsets only.
-/

open MeasureTheory Matrix

namespace HDHC.Plane

variable {d : ℕ} {U : Set (Vec d)}

private theorem integrable_fderiv_mul {ψ : Vec d → ℝ} (hψ : IsLocalTest U ψ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (tsupport ψ))) (i : Fin d) :
    Integrable (fun x => f x * fderiv ℝ ψ x (Pi.single i 1)) := by
  have hK : IsCompact (tsupport ψ) := hψ.hasCompactSupport
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hD : MemLp (fun x => fderiv ℝ ψ x (Pi.single i 1)) 2 (volume.restrict (tsupport ψ)) :=
    (Continuous.memLp_of_hasCompactSupport
      ((hψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψ.hasCompactSupport.fderiv_apply ℝ _)).restrict _
  have h : IntegrableOn (fun x => f x * fderiv ℝ ψ x (Pi.single i 1)) (tsupport ψ) :=
    hf.integrable_mul hD
  refine h.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  have h0 : fderiv ℝ ψ x = 0 := by
    by_contra h0
    exact hx (support_fderiv_subset ℝ h0)
  rw [h0]
  simp

/-- `∫_U g_i ∂_j ψ = ∫_U g_j ∂_i ψ` for a weak gradient `g` on `U` and a test `ψ`. -/
private theorem integral_grad_fderiv_comm {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hw : ∀ i, HasWeakPartialDerivOn U i u fun x => g x i) {ψ : Vec d → ℝ}
    (hψ : IsLocalTest U ψ) (i j : Fin d) :
    ∫ x in U, g x i * fderiv ℝ ψ x (Pi.single j 1) =
      ∫ x in U, g x j * fderiv ℝ ψ x (Pi.single i 1) := by
  have hD : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ ψ x (Pi.single k 1) := fun k =>
    (hψ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h : ∀ k l : Fin d, ∫ x in U, u x *
        fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single k 1)) x (Pi.single l 1) =
      -∫ x in U, g x l * fderiv ℝ ψ x (Pi.single k 1) := fun k l =>
    hw l _ (hD k) (hψ.hasCompactSupport.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hψ.tsupport_subset)
  have hsymm : ∀ x, fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single j 1) := by
    intro x
    have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
      ((hψ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable
        (by simp)).differentiableAt
    have h2 : IsSymmSndFDerivAt ℝ ψ x :=
      hψ.contDiff.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using h2 (Pi.single i 1) (Pi.single j 1)
  have h1 := h j i
  simp only [hsymm] at h1
  rw [h i j, neg_inj] at h1
  exact h1.symm

/-- `∫_U (H g) · ∇ψ` vanishes if the integrals `∫_U g_j ∂_i ψ` are symmetric in `i, j`. -/
private theorem skew_integral_of_comm {H : Mat d} (hH : IsSkewMat H) {g : Vec d → Vec d}
    {D : Fin d → Vec d → ℝ}
    (hint : ∀ i j, Integrable (fun x => g x j * D i x) (volume.restrict U))
    (hcomm : ∀ i j, ∫ x in U, g x j * D i x = ∫ x in U, g x i * D j x) :
    Integrable (fun x => vecDot (matVecMul H (g x)) fun i => D i x) (volume.restrict U) ∧
      ∫ x in U, vecDot (matVecMul H (g x)) (fun i => D i x) = 0 := by
  have e : (fun x => vecDot (matVecMul H (g x)) fun i => D i x) =
      fun x => ∑ i, ∑ j, H i j * (g x j * D i x) := by
    funext x
    simp only [vecDot, matVecMul, Finset.sum_mul, mul_assoc]
  have hint' : ∀ i j : Fin d,
      Integrable (fun x => H i j * (g x j * D i x)) (volume.restrict U) :=
    fun i j => (hint i j).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint' i j, ?_⟩
  have hsum : ∫ x in U, ∑ i, ∑ j, H i j * (g x j * D i x) =
      ∑ i, ∑ j, H i j * ∫ x in U, g x j * D i x := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint' i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint' i j]
    simp only [integral_const_mul]
  have hskew : ∀ i j : Fin d, H j i = -H i j := fun i j => by
    have h := congrFun (congrFun hH i) j
    simpa using h
  have hneg : ∑ i, ∑ j, H i j * ∫ x in U, g x j * D i x =
      -∑ i, ∑ j, H i j * ∫ x in U, g x j * D i x := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hskew i j, hcomm j i, neg_mul]
  rw [hsum]
  linarith

/-- `div (H ∇u) = 0` for a constant skew `H`. -/
theorem P4.integral_skew_grad {H : Mat d} (hH : IsSkewMat H) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hg : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → MemLp g 2 (volume.restrict K))
    (hw : ∀ i, HasWeakPartialDerivOn U i u fun x => g x i) {ψ : Vec d → ℝ}
    (hψ : IsLocalTest U ψ) :
    Integrable (fun x => vecDot (matVecMul H (g x)) (grad ψ x)) (volume.restrict U) ∧
      ∫ x in U, vecDot (matVecMul H (g x)) (grad ψ x) = 0 := by
  refine skew_integral_of_comm (D := fun i x => fderiv ℝ ψ x (Pi.single i 1)) hH
    (fun i j => ?_) fun i j => integral_grad_fderiv_comm hw hψ j i
  have h := hg _ hψ.hasCompactSupport hψ.tsupport_subset
  have hj : MemLp (fun x => g x j) 2 (volume.restrict (tsupport ψ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp_memLp' h
  exact (integrable_fderiv_mul hψ hj i).restrict

/-- `div (H e) = 0` for constant `H` and `e`. -/
theorem P4.integral_skew_const {H : Mat d} (hH : IsSkewMat H) (e : Vec d)
    {ψ : Vec d → ℝ} (hψ : IsLocalTest U ψ) :
    Integrable (fun x => vecDot (matVecMul H e) (grad ψ x)) (volume.restrict U) ∧
      ∫ x in U, vecDot (matVecMul H e) (grad ψ x) = 0 := by
  have h0 : ∀ i : Fin d, ∫ x in U, fderiv ℝ ψ x (Pi.single i 1) = 0 := by
    intro i
    have h1 : ∫ x in U, fderiv ℝ ψ x (Pi.single i 1) = ∫ x, fderiv ℝ ψ x (Pi.single i 1) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h2 : fderiv ℝ ψ x = 0 := by
        by_contra h2
        exact hx (hψ.tsupport_subset (support_fderiv_subset ℝ h2))
      rw [h2]
      rfl
    have hi : Integrable fun x => fderiv ℝ ψ x (Pi.single i 1) :=
      ((hψ.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport (hψ.hasCompactSupport.fderiv_apply ℝ _)
    have h3 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : Vec d => (1 : ℝ)) (g := ψ) (v := Pi.single i 1)
      (by simp) (by simpa using hi)
      (by simpa using hψ.contDiff.continuous.integrable_of_hasCompactSupport hψ.hasCompactSupport)
      (fun _ _ => differentiableAt_const _) fun x _ => (hψ.contDiff.differentiable (by simp)) x
    rw [h1]
    simpa using h3
  have hint : ∀ i : Fin d,
      Integrable (fun x => fderiv ℝ ψ x (Pi.single i 1)) (volume.restrict U) := fun i =>
    (((hψ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        (hψ.hasCompactSupport.fderiv_apply ℝ _)).restrict
  refine skew_integral_of_comm (g := fun _ => e)
    (D := fun i x => fderiv ℝ ψ x (Pi.single i 1)) hH (fun i j => (hint i).const_mul _)
    fun i j => ?_
  rw [integral_const_mul, integral_const_mul, h0, h0, mul_zero, mul_zero]

end HDHC.Plane
