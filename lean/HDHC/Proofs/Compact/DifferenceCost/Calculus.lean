module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.Cell.Boundary
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Rules for derivatives in coordinates and for divergence free fields

Helpers of `DifferenceCost.Stmt`, `DifferenceCostLong.Stmt` and `PotentialPrice.Stmt`: a derivative
commutes with `∂_L^α`, the derivatives in the coordinates `L M` through those in the coordinates
`L`, and the derivatives of a divergence free field are divergence free.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ContDiff

namespace HDHC.DiffCost

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_fderiv_apply' {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (v : Vec d) :
    ContDiff ℝ ∞ fun y => fderiv ℝ f y v :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.comp (hf.fderiv_right (by simp))

/-- Two directional derivatives of a smooth function commute. -/
theorem fderiv_fderiv_comm {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (v w x : Vec d) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  rw [fderiv_clm_apply h (differentiableAt_const v),
    fderiv_clm_apply h (differentiableAt_const w)]
  simpa using hs.eq w v

/-- A directional derivative commutes with `∂_L^α`. -/
theorem fderiv_coordDeriv (L : Mat d) (v : Vec d) : ∀ {k : ℕ} (j : Fin k → Fin d)
    {f : Vec d → E}, ContDiff ℝ ∞ f → ∀ x,
      fderiv ℝ (coordDeriv L j f) x v = coordDeriv L j (fun y => fderiv ℝ f y v) x := by
  intro k
  induction k with
  | zero => intro j f _ x; simp only [coordDeriv_zero]
  | succ k ih =>
    intro j f hf x
    have hg : ContDiff ℝ ∞ (coordDeriv L (Fin.tail j) f) := contDiff_coordDeriv L _ hf
    have e : coordDeriv L j f =
        fun y => fderiv ℝ (coordDeriv L (Fin.tail j) f) y (L *ᵥ Pi.single (j 0) 1) :=
      funext (coordDeriv_succ L j hf)
    have e' : (fun y => fderiv ℝ (coordDeriv L (Fin.tail j) f) y v) =
        coordDeriv L (Fin.tail j) (fun y => fderiv ℝ f y v) := funext (ih _ hf)
    rw [e, fderiv_fderiv_comm hg, coordDeriv_succ L j (contDiff_fderiv_apply' hf v), e']

/-- The derivatives in the coordinates `L M` through those in the coordinates `L`. -/
theorem coordDeriv_mul_eq_sum (L M : Mat d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv (L * M) j f x =
      ∑ l : Fin k → Fin d, (∏ i, M (l i) (j i)) • coordDeriv L l f x := by
  have h2 : (fun i : Fin k => (L * M) *ᵥ Pi.single (j i) 1) =
      fun i => ∑ a, M a (j i) • (L *ᵥ Pi.single a 1) := by
    funext i
    have h1 : M *ᵥ Pi.single (j i) (1 : ℝ) = ∑ a, M a (j i) • Pi.single a (1 : ℝ) := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply, mulVec_single]
    rw [← mulVec_mulVec, h1, mulVec_sum]
    simp only [mulVec_smul]
  rw [coordDeriv_eq_apply _ j hf, h2, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, coordDeriv_eq_apply L l hf]

/-- The sum of the absolute values of the coefficients of the change of coordinates. -/
theorem sum_abs_prod_le {M : Mat d} {m : ℝ} (hM : ∀ a b, |M a b| ≤ m) {k : ℕ}
    (j : Fin k → Fin d) : ∑ l : Fin k → Fin d, |∏ i, M (l i) (j i)| ≤ (d * m) ^ k := by
  have h : ∀ l : Fin k → Fin d, |∏ i, M (l i) (j i)| ≤ m ^ k := fun l => by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hM _ _).trans_eq ?_
    simp
  refine (Finset.sum_le_sum fun l _ => h l).trans_eq ?_
  simp [mul_pow]

/-! ## Divergence free fields -/

/-- `div J = 0` in the sense of distributions. -/
def IsDivFree (J : Vec d → Vec d) : Prop :=
  ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ y, fderiv ℝ g y (J y) = 0

theorem isDivFree_zero : IsDivFree (fun _ : Vec d => (0 : Vec d)) :=
  fun g _ _ => by simp

theorem integrable_fderiv_apply {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {J : Vec d → Vec d} (hJ : Continuous J) :
    Integrable fun y => fderiv ℝ g y (J y) := by
  have h1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  refine (h1.clm_apply hJ).integrable_of_hasCompactSupport ?_
  refine (hc.fderiv ℝ).mono fun y hy => ?_
  simp only [Function.mem_support, ne_eq] at hy ⊢
  intro h
  exact hy (by rw [h]; simp)

theorem IsDivFree.fderiv_apply {J : Vec d → Vec d} (h : IsDivFree J) (hJ : ContDiff ℝ ∞ J)
    (v : Vec d) : IsDivFree fun y => fderiv ℝ J y v := by
  intro g hg hc
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hgv : ContDiff ℝ ∞ fun y => fderiv ℝ g y v := contDiff_fderiv_apply' hg v
  set P : Vec d → ℝ := fun y => fderiv ℝ g y (J y) with hP
  have hPc : ContDiff ℝ ∞ P := hg1.clm_apply hJ
  have hPs : HasCompactSupport P := by
    refine (hc.fderiv ℝ).mono fun y hy => ?_
    simp only [hP, Function.mem_support, ne_eq] at hy ⊢
    intro h
    exact hy (by rw [h]; simp)
  have h0 : ∫ y, fderiv ℝ P y v = 0 := by
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun _ : Vec d => (1 : ℝ)) (g := P) (by simp)
      (by
        simp only [one_mul]
        exact ((contDiff_fderiv_apply' hPc v).continuous).integrable_of_hasCompactSupport
          (hPs.fderiv_apply ℝ v))
      (by simpa using hPc.continuous.integrable_of_hasCompactSupport hPs)
      (fun _ _ => differentiableAt_const _) fun y _ => hPc.differentiable (by simp) y
    simpa using h1
  have h2 : ∀ y, fderiv ℝ P y v =
      fderiv ℝ (fun z => fderiv ℝ g z v) y (J y) + fderiv ℝ g y (fderiv ℝ J y v) := by
    intro y
    have d1 : DifferentiableAt ℝ (fderiv ℝ g) y := hg1.differentiable (by simp) y
    have d2 : DifferentiableAt ℝ J y := hJ.differentiable (by simp) y
    have e1 : fderiv ℝ P y v =
        fderiv ℝ g y (fderiv ℝ J y v) + fderiv ℝ (fderiv ℝ g) y v (J y) := by
      rw [hP, fderiv_clm_apply d1 d2]
      simp
    have e2 : fderiv ℝ (fun z => fderiv ℝ g z v) y (J y) =
        fderiv ℝ (fderiv ℝ g) y v (J y) := by
      rw [fderiv_fderiv_comm hg, fderiv_clm_apply d1 (differentiableAt_const (J y))]
      simp
    rw [e1, e2, add_comm]
  have i1 := integrable_fderiv_apply hgv (hc.fderiv_apply ℝ v) hJ.continuous
  have i2 := integrable_fderiv_apply hg hc (contDiff_fderiv_apply' hJ v).continuous
  rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_add i1 i2,
    h _ hgv (hc.fderiv_apply ℝ v), zero_add] at h0
  exact h0

theorem IsDivFree.coordDeriv {J : Vec d → Vec d} (h : IsDivFree J) (hJ : ContDiff ℝ ∞ J)
    (L : Mat d) : ∀ {k : ℕ} (j : Fin k → Fin d), IsDivFree (HDHC.coordDeriv L j J) := by
  intro k
  induction k with
  | zero => intro j; rwa [coordDeriv_zero]
  | succ k ih =>
    intro j
    have e : HDHC.coordDeriv L j J = fun y =>
        fderiv ℝ (HDHC.coordDeriv L (Fin.tail j) J) y (L *ᵥ Pi.single (j 0) 1) :=
      funext (coordDeriv_succ L j hJ)
    rw [e]
    exact (ih _).fderiv_apply (contDiff_coordDeriv L _ hJ) _

/-- A smooth field with `div J = 0` at every point is divergence free. -/
theorem isDivFree_of_divergence {J : Vec d → Vec d} (hJ : ContDiff ℝ ∞ J)
    (h : ∀ x, divergence J x = 0) : IsDivFree J := by
  intro g hg hc
  have hJi : ∀ i, ContDiff ℝ ∞ fun y => J y i := contDiff_pi.1 hJ
  have e1 : ∀ y, fderiv ℝ g y (J y) = ∑ i, J y i * fderiv ℝ g y (Pi.single i 1) := by
    intro y
    have h1 : J y = ∑ i, J y i • Pi.single i (1 : ℝ) := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have int1 : ∀ i, Integrable fun y => J y i * fderiv ℝ g y (Pi.single i 1) := fun i => by
    have h2 := (hJi i).continuous.mul
      (contDiff_fderiv_apply' hg (Pi.single i 1)).continuous
    exact h2.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single i 1)).mul_left
  have int2 : ∀ i, Integrable fun y => fderiv ℝ (fun z => J z i) y (Pi.single i 1) * g y := fun i =>
    ((contDiff_fderiv_apply' (hJi i) _).continuous.mul
      hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have e2 : ∀ i, ∫ y, J y i * fderiv ℝ g y (Pi.single i 1) =
      -∫ y, fderiv ℝ (fun z => J z i) y (Pi.single i 1) * g y := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int2 i) (int1 i)
      (((hJi i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun y _ => (hJi i).differentiable (by simp) y) fun y _ => hg.differentiable (by simp) y
  rw [integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_finsetSum _ fun i _ => int1 i]
  simp only [e2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => int2 i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have h1 : ∑ i, fderiv ℝ (fun z => J z i) y (Pi.single i 1) = 0 := by
    rw [← h y, divergence]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp y
      (hJ.differentiable (by simp) y).hasFDerivAt
    exact congrArg (fun T : Vec d →L[ℝ] ℝ => T (Pi.single i 1)) h2.fderiv
  simp only [Pi.zero_apply]
  rw [← Finset.sum_mul, h1, zero_mul]

end HDHC.DiffCost
