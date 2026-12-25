import HDHC.Bridge.Cubes
import HDHC.Defs.FoundationMaps
import HDHCPlane.Proofs.Cube.PairBound.Solution
import HDHCPlane.Statements.Cube.Euler
import Homogenization.Book.Ch02.Theorems.BasicVariationalIdentities
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Homogenization.Book.Ch02.Theorems.Existence

/-!
# Lemma `l:euler`, proof

Proof of `HDHC.Plane.Euler.Stmt`. The solution is the response maximizer `v` of `CoarseGraining` for
the load `(p, G p)`; `2 J(p, G p)` is its energy, and `J(p, G p)` is its response value, which gives
the second identity without the first variation.
-/

open MeasureTheory Homogenization.Book.Ch02

namespace HDHC.Plane

open P2

theorem Euler.proof : Euler.Stmt := by
  intro Q hQ a G _ p
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have hAa : A.toCoeffField =ᵐ[volume.restrict (Q.domain hQ).carrier] a.field := by rw [hA]
  obtain ⟨v, -, hv⟩ :=
    (responseExistenceTheory (Q.domain hQ) A).exists_maximizer p (matVecMul G p)
  -- the energy, and the two formulas for `J`
  have hen := responseJ_eq_energy_of_isResponseMaximizer hv
  have hval := responseJ_eq_responseValue_of_isResponseMaximizer hv
  have hEeq : variationEnergyValue (Q.domain hQ) A v = volumeAverage Q.toSet
      (fun x => vecDot (v.toH1.grad x) (matVecMul (symmPart (a.field x)) (v.toH1.grad x))) := by
    rw [← hA]
    rfl
  -- `J` is half of `A(Q; aᵀ)[(p, G p)] - 2 p · G p`
  have hJ : responseForm Q.toSet (transposeCoeff a).field (p, matVecMul G p) -
      2 * vecDot p (matVecMul G p) = 2 * responseJ (Q.domain hQ) A p (matVecMul G p) := by
    have h1 : responseForm Q.toSet (transposeCoeff a).field (p, matVecMul G p) =
        responseForm Q.toSet a.field (-p, matVecMul G p) := by
      rw [responseForm_congr_ae (ae_restrict_of_ae (transposeCoeff_field a)),
        responseForm_transpose, ← blockForm_responseMatrix a Q hQ,
        ← blockForm_responseMatrix a Q hQ]
      simp only [blockForm, blockVecDot, blockMatVecMul, vecDot_eq_dotProduct,
        matVecMul_eq_mulVec, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg,
        neg_dotProduct]
      ring
    have h2 : responseForm Q.toSet a.field (-p, matVecMul G p) =
        2 * doubledMu (Q.domain hQ) A (-p, matVecMul G p) := by
      rw [← hA]
      exact responseForm_eq_doubledMu A _
    rw [h1, h2, responseJ_eq_doubledMu_neg_left_sub_vecDot]
    change 2 * _ - 2 * vecDot p (matVecMul G p) = 2 * (_ - vecDot p (matVecMul G p))
    ring
  set w : H1Function Q.toSet := H1Function.ofLib v.toH1 with hw
  refine ⟨w, isWeakSol_of_solution A hAa v, ?_, ?_⟩
  · change _ = volumeAverage Q.toSet
      (fun x => vecDot (v.toH1.grad x) (matVecMul (symmPart (a.field x)) (v.toH1.grad x)))
    rw [hJ, ← hEeq, hen]
    ring
  · change volumeAverage Q.toSet
        (fun x => vecDot (v.toH1.grad x) (matVecMul (symmPart (a.field x)) (v.toH1.grad x))) =
      volumeAverage Q.toSet (fun x => vecDot (matVecMul G p) (v.toH1.grad x) -
        vecDot p (matVecMul (a.field x) (v.toH1.grad x)))
    set E := fun x => vecDot (v.toH1.grad x)
      (matVecMul (symmPart (a.field x)) (v.toH1.grad x)) with hE
    set F := fun x => vecDot (matVecMul G p) (v.toH1.grad x) -
      vecDot p (matVecMul (a.field x) (v.toH1.grad x)) with hF
    have hg : MemLp v.toH1.grad 2 (volume.restrict Q.toSet) := w.memLp_grad
    have hfin : IsFiniteMeasure (volume.restrict Q.toSet) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
      exact Q.volume_ne_top
    have hEint : Integrable E (volume.restrict Q.toSet) := integrable_symmEnergy A hAa hg
    have hFint : Integrable F (volume.restrict Q.toSet) := by
      refine (integrable_vecDot_of_memLp (memLp_const (matVecMul G p)) hg).sub
        (integrable_vecDot_of_memLp (memLp_const p) ?_)
      rw [← hA]
      exact memLp_flux_coeffOn (U := Q.domain hQ) A hg
    have hR : responseValue (Q.domain hQ) A p (matVecMul G p) v =
        volumeAverage Q.toSet (fun x => F x - (1 / 2) * E x) := by
      simp only [hF, hE, ← hA]
      refine congrArg (volumeAverage Q.toSet) (funext fun x => ?_)
      change -((1 / 2 : ℝ) * vecDot (v.toH1.grad x)
            (matVecMul (symmPart (A.toCoeffField x)) (v.toH1.grad x))) -
          vecDot p (matVecMul (A.toCoeffField x) (v.toH1.grad x)) +
          vecDot (matVecMul G p) (v.toH1.grad x) = _
      ring
    have hsplit : volumeAverage Q.toSet (fun x => F x - (1 / 2) * E x) =
        volumeAverage Q.toSet F - (1 / 2) * volumeAverage Q.toSet E := by
      simp only [volumeAverage]
      rw [integral_sub hFint (hEint.const_mul _), integral_const_mul]
      ring
    rw [hval, hR, hsplit, hEeq] at hen
    linarith

end HDHC.Plane
