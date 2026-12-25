import HDHC.Bridge.Response
import HDHC.Defs.SanityLinear
import Homogenization.CoarseGraining.BlockResponse.Foundations.BasicIdentities
import HDHCPlane.Defs.Basic

/-!
# Solutions of the plane part as solutions of the library

Shared helpers of `Euler.Stmt`, `PairBound.Stmt` and `Caccioppoli.Stmt`: a solution tested with
smooth functions of compact support is a solution of `CoarseGraining`, whose tests are all of `H¹₀`;
the fluxes of a square integrable gradient are square integrable.
-/

open MeasureTheory Homogenization.Book.Ch02
open scoped RealInnerProductSpace

namespace HDHC.Plane.P2

variable {d : ℕ} {U : Domain d}

theorem memLp_flux_coeffOn (A : CoeffOn U) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U.carrier)) :
    MemLp (fun x => matVecMul (A.toCoeffField x) (G x)) 2 (volume.restrict U.carrier) := by
  have h : MemLp (fun x => Homogenization.matVecMul
        (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField U A x) (G x)) 2
      (volume.restrict U.carrier) :=
    Homogenization.memVectorL2_matVecMul_of_isEllipticFieldOn
      (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn U A) hG
  refine h.ae_eq ?_
  filter_upwards [Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq U A] with x hx
  rw [hx]
  rfl

theorem memLp_symmFlux_coeffOn (A : CoeffOn U) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U.carrier)) :
    MemLp (fun x => matVecMul (symmPart (A.toCoeffField x)) (G x)) 2
      (volume.restrict U.carrier) := by
  have h : MemLp (fun x => Homogenization.matVecMul (Homogenization.symmPart
        (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField U A x)) (G x)) 2
      (volume.restrict U.carrier) :=
    Homogenization.memVectorL2_matVecMul_symmPart_of_isEllipticFieldOn
      (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn U A) hG
  refine h.ae_eq ?_
  filter_upwards [Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq U A] with x hx
  rw [hx]
  rfl

theorem integrable_vecDot_of_memLp {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => vecDot (F x) (G x)) μ :=
  integrable_finsetSum _ fun i _ => (hF.eval i).integrable_mul (hG.eval i)

private theorem integral_mul_eq_inner {μ : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- A field orthogonal to the gradients of the smooth functions of compact support is orthogonal
to the gradients of `H¹₀`. -/
theorem setIntegral_vecDot_H10_grad_eq_zero {V : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict V))
    (h : ∀ φ : Vec d → ℝ, IsLocalTest V φ → ∫ x in V, vecDot (F x) (grad φ x) = 0)
    (φ : Homogenization.H10Function V) :
    ∫ x in V, vecDot (F x) (φ.toH1Function.grad x) = 0 := by
  have happ : ∀ n i, MemLp (fun x => grad (φ.approx n) x i) 2 (volume.restrict V) := by
    intro n i
    have hc : Continuous fun x => (fderiv ℝ (φ.approx n) x) (Pi.single i 1) :=
      ((φ.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport
      ((φ.approx_hasCompactSupport n).fderiv_apply ℝ (Pi.single i 1))).restrict V
  have hlim : ∀ i, Filter.Tendsto
      (fun n => ∫ x in V, F x i * grad (φ.approx n) x i) Filter.atTop
      (nhds (∫ x in V, F x i * φ.toH1Function.grad x i)) := by
    intro i
    have hg : MemLp (fun x => φ.toH1Function.grad x i) 2 (volume.restrict V) :=
      φ.toH1Function.gradMemL2 i
    have ht : Filter.Tendsto (fun n => (happ n i).toLp _) Filter.atTop (nhds (hg.toLp _)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => happ n i) _ hg).2
        (φ.tendsto_approx_grad i)
    simp only [fun n => integral_mul_eq_inner (hF.eval i) (happ n i),
      integral_mul_eq_inner (hF.eval i) hg]
    exact tendsto_const_nhds.inner ht
  have hsum : Filter.Tendsto
      (fun n => ∫ x in V, vecDot (F x) (grad (φ.approx n) x)) Filter.atTop
      (nhds (∫ x in V, vecDot (F x) (φ.toH1Function.grad x))) := by
    have e : ∀ G : Vec d → Vec d, (∀ i, MemLp (fun x => G x i) 2 (volume.restrict V)) →
        ∫ x in V, vecDot (F x) (G x) = ∑ i, ∫ x in V, F x i * G x i := fun G hG =>
      integral_finsetSum _ fun i _ => (hF.eval i).integrable_mul (hG i)
    rw [e _ φ.toH1Function.gradMemL2]
    simp only [fun n => e _ (happ n)]
    exact tendsto_finsetSum _ fun i _ => hlim i
  refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun n => (h _ ?_).symm)
  exact ⟨φ.approx_smooth n, φ.approx_hasCompactSupport n, φ.approx_support_subset n⟩

/-- A solution in `H¹(U)`, for a field that agrees a.e. with a coefficient of the library, is a
solution of the library. -/
def solutionOfIsWeakSol (A : CoeffOn U) {B : CoeffField d}
    (hB : A.toCoeffField =ᵐ[volume.restrict U.carrier] B) (w : H1Function U.carrier)
    (hw : IsWeakSol B U.carrier w.grad) : Solution U A where
  toH1 := w.toLib
  isHarmonic := by
    refine ⟨⟨w.toLib, rfl⟩, fun φ => ?_⟩
    refine setIntegral_vecDot_H10_grad_eq_zero (memLp_flux_coeffOn A w.memLp_grad)
      (fun ψ hψ => ?_) φ
    refine (integral_congr_ae ?_).trans (hw ψ hψ)
    filter_upwards [hB] with x hx
    rw [hx]

@[simp] theorem toH1_solutionOfIsWeakSol (A : CoeffOn U) {B : CoeffField d}
    (hB : A.toCoeffField =ᵐ[volume.restrict U.carrier] B) (w : H1Function U.carrier)
    (hw : IsWeakSol B U.carrier w.grad) : (solutionOfIsWeakSol A hB w hw).toH1 = w.toLib := rfl

private theorem memLp_fderiv_single {φ : Vec d → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h2 : HasCompactSupport φ) (V : Set (Vec d)) (i : Fin d) :
    MemLp (fun x => (fderiv ℝ φ x) (Pi.single i 1)) 2 (volume.restrict V) :=
  (((h1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (h2.fderiv_apply ℝ (Pi.single i 1))).restrict V

/-- A smooth function of compact support in `V` as an element of `H¹₀(V)`. -/
private noncomputable def h10OfTest {V : Set (Vec d)} {φ : Vec d → ℝ} (hφ : IsLocalTest V φ) :
    Homogenization.H10Function V where
  toFun := φ
  grad x i := (fderiv ℝ φ x) (Pi.single i 1)
  memL2 := (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport).restrict V
  gradMemL2 i := memLp_fderiv_single hφ.contDiff hφ.hasCompactSupport V i
  hasWeakGradient _ :=
    Homogenization.HasWeakPartialDerivOn.of_contDiff (hφ.contDiff.of_le (by simp))
  approx _ := φ
  approx_smooth _ := hφ.contDiff
  approx_hasCompactSupport _ := hφ.hasCompactSupport
  approx_support_subset _ := hφ.tsupport_subset
  tendsto_approx := by
    have h : (fun x => φ x - φ x) = (0 : Vec d → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds
  tendsto_approx_grad i := by
    have h : (fun x => (fderiv ℝ φ x) (Homogenization.basisVec i) -
        (fderiv ℝ φ x) (Pi.single i 1)) = (0 : Vec d → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds

/-- Conversely a solution of the library solves the equation tested with smooth functions of
compact support. -/
theorem isWeakSol_of_solution (A : CoeffOn U) {B : CoeffField d}
    (hB : A.toCoeffField =ᵐ[volume.restrict U.carrier] B) (v : Solution U A) :
    IsWeakSol B U.carrier v.toH1.grad := by
  intro φ hφ
  refine (integral_congr_ae ?_).trans (v.isHarmonic.2 (h10OfTest hφ))
  filter_upwards [hB] with x hx
  rw [← hx]
  rfl

/-! ## Energies -/

theorem pairEnergy_self_flux {lam Lam : ℝ} {M : Mat d}
    (hM : Homogenization.IsEllipticMatrix lam Lam M) (g : Vec d) :
    pairEnergy M (g, matVecMul M g) = 2 * vecDot g (matVecMul (symmPart M) g) := by
  have h := Homogenization.pointwiseBlockEnergy_pair_eq_symmPart_sum_of_isUnit_det_symmPart M
    (Homogenization.isUnit_det_symmPart_of_isEllipticMatrix hM) g 0
  have h0 : ∀ N : Mat d, Homogenization.matVecMul N 0 = 0 := fun N => by
    funext i
    simp [Homogenization.matVecMul]
  simp only [add_zero, h0, sub_zero, Homogenization.vecDot_zero_right] at h
  rw [pairEnergy_eq]
  change _ = 2 * Homogenization.vecDot g (Homogenization.matVecMul
    (Homogenization.symmPart M) g)
  rw [← h, matVecMul_eq_lib]
  ring

theorem vecDot_symmPart_nonneg {lam Lam : ℝ} {M : Mat d}
    (hM : Homogenization.IsEllipticMatrix lam Lam M) (g : Vec d) :
    0 ≤ vecDot g (matVecMul (symmPart M) g) :=
  (mul_nonneg hM.1.le (vecNormSq_nonneg g)).trans
    (Homogenization.lowerBound_symmPart_of_isEllipticMatrix hM g)

theorem integrable_symmEnergy (A : CoeffOn U) {B : CoeffField d}
    (hB : A.toCoeffField =ᵐ[volume.restrict U.carrier] B) {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U.carrier)) :
    Integrable (fun x => vecDot (G x) (matVecMul (symmPart (B x)) (G x)))
      (volume.restrict U.carrier) := by
  refine (integrable_vecDot_of_memLp hG (memLp_symmFlux_coeffOn A hG)).congr ?_
  filter_upwards [hB] with x hx
  rw [hx]

end HDHC.Plane.P2
