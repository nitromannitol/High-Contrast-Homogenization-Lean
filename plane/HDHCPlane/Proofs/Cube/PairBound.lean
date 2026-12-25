import HDHCPlane.Proofs.Cube.PairBound.Solution
import HDHCPlane.Statements.Cube.PairBound
import Homogenization.Book.Ch02.Theorems.CoarseGrainingEstimates

/-!
# Lemma `l:pair`, proof

Proof of `HDHC.Plane.PairBound.Stmt`, from the two coarse-graining estimates of `CoarseGraining`
(`Homogenization/Book/Ch02/Theorems/CoarseGrainingEstimates.lean`).
-/

open MeasureTheory Homogenization.Book.Ch02

namespace HDHC.Plane

open P2

theorem PairBound.proof : PairBound.Stmt := by
  intro Q hQ a t ht w hw
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have hAa : A.toCoeffField =ᵐ[volume.restrict (Q.domain hQ).carrier] a.field := by rw [hA]
  let v : Solution (Q.domain hQ) A := solutionOfIsWeakSol A hAa w hw
  -- the two blocks have norms at most `t`
  have ht0 : 0 ≤ t := by
    have hb : ((Pi.single 0 1, 0) : BlockVec 2) ≠ 0 := fun h => by
      simpa using congrFun (congrArg Prod.fst h) 0
    have h1 := (blockPosDef_responseMatrix a Q hQ _ hb).trans_le (ht _)
    have h2 : vecNormSq (Pi.single 0 1 : Vec 2) + vecNormSq (0 : Vec 2) = 1 := by
      simp [vecNormSq, vecDot, Fin.sum_univ_two]
    rw [h2, mul_one] at h1
    exact h1.le
  have hM : responseMatrix Q.toSet a.field =
      BlockMat.ofLib (coarseBlockMatrix (Q.domain hQ) A) := by
    rw [← hA]
    exact responseMatrix_eq_book A
  have hN : matrixNorm (sigmaStarInvCoarse (Q.domain hQ) A) ≤ t := by
    refine (opNorm_le_iff (sigmaStarInvCoarse_posDef _ A).posSemidef ht0).2 fun q => ?_
    have h := ht (0, q)
    rw [hM] at h
    simpa [blockForm, blockVecDot, blockMatVecMul, BlockMat.ofLib, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec, vecNormSq] using h
  have hB : matrixNorm (bCoarse (Q.domain hQ) A) ≤ t := by
    refine (opNorm_le_iff (bCoarse_posDef _ A).posSemidef ht0).2 fun p => ?_
    have h := ht (p, 0)
    rw [hM] at h
    simpa [blockForm, blockVecDot, blockMatVecMul, BlockMat.ofLib, vecDot_eq_dotProduct,
      matVecMul_eq_mulVec, vecNormSq] using h
  have h1 : vecNormSq (averageGradient (Q.domain hQ) A v) ≤
      matrixNorm (sigmaStarInvCoarse (Q.domain hQ) A) * variationEnergyValue (Q.domain hQ) A v :=
    vecNormSq_averageGradient_le_matrixNorm_sigmaStarInvCoarse_mul_variationEnergyValue
      (Q.domain hQ) A v
  have h2 : vecNormSq (averageFlux (Q.domain hQ) A v) ≤
      matrixNorm (bCoarse (Q.domain hQ) A) * variationEnergyValue (Q.domain hQ) A v :=
    vecNormSq_averageFlux_le_matrixNorm_bCoarse_mul_variationEnergyValue (Q.domain hQ) A v
  set E := variationEnergyValue (Q.domain hQ) A v with hE
  have hell : ∀ᵐ x ∂volume.restrict Q.toSet,
      Homogenization.IsEllipticMatrix A.lam A.Lam (a.field x) := by
    rw [← hA]
    exact A.aeElliptic
  have hEeq : E = volumeAverage Q.toSet
      (fun x => vecDot (w.grad x) (matVecMul (symmPart (a.field x)) (w.grad x))) := by
    rw [← hA]
    rfl
  have hE0 : 0 ≤ E := by
    rw [hEeq]
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hell] with x hx
    exact vecDot_symmPart_nonneg hx _
  have hpair : volumeAverage Q.toSet (fun x => pairEnergy (a.field x)
      (solPair a.field w.grad x)) = 2 * E := by
    rw [hEeq]
    refine Eq.trans ?_ (volumeAverage_two_mul _ _)
    refine volumeAverage_congr_ae ?_
    filter_upwards [hell] with x hx
    exact pairEnergy_self_flux hx _
  have hflux : (fun i => volumeAverage Q.toSet fun x => matVecMul (a.field x) (w.grad x) i) =
      averageFlux (Q.domain hQ) A v := by
    rw [← hA]
    rfl
  have hgrad : (fun i => volumeAverage Q.toSet fun x => w.grad x i) =
      averageGradient (Q.domain hQ) A v := rfl
  rw [hflux, hgrad, pairNorm, hpair, Real.sq_sqrt (by positivity)]
  nlinarith [h1.trans (mul_le_mul_of_nonneg_right hN hE0),
    h2.trans (mul_le_mul_of_nonneg_right hB hE0)]

end HDHC.Plane
