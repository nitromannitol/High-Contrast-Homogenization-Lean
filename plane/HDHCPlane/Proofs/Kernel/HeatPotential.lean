import HDHCPlane.Statements.Kernel.HeatPotential
import HDHCPlane.Proofs.Kernel.HeatPotential.Semigroup
import HDHCPlane.Proofs.Kernel.HeatPotential.Mixture

/-!
# Convolutions of potentials with Gaussian kernels: proof of `HeatPotential.Stmt`

Sketch. Polynomial growth is used only to make `f` moderate.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane

namespace P7

variable {q : Mat 2} {Λ r : ℝ} {f : Potential}

theorem moderate_of_hasGrowth (h : IsShape q Λ) (hf : HasGrowth q f) (i : Fin 2) :
    Moderate (f.val i) :=
  moderate_of_growth h (fun K hK => (hf.isH1Loc i).memL2 K hK (subset_univ _)) (hf.growth i)

theorem heatGrad_eq (q : Mat 2) (r : ℝ) (f : Potential) (y : Vec 2) (j i : Fin 2) :
    heatGrad q r f y j i = ∫ z, grad (gauss q (r ^ 2)) (y - z) j * f.val i z := by
  simp only [heatGrad, Matrix.of_apply, mul_comm]

end P7

open P7 in
/-- S17 (i), (ii). -/
theorem HeatPotential.proof : HeatPotential.Stmt := by
  intro Λ q f h hf i
  have hm := moderate_of_hasGrowth h hf i
  refine ⟨fun t ht x => ⟨integrable_gauss_mul h hm ht x, fun j => ?_⟩, contDiffOn_heat h hm,
    fun t ht x => hasDerivAt_heat h hm ht x, fun r hr y j => ?_,
    fun t t' ht ht' x => heat_semigroup h hm ht ht' x, fun r r' hr hr' y j => ?_,
    fun r hr y j => ?_⟩
  · simpa only [mul_comm] using integrable_grad_mul h hm ht x j
  · rw [heatGrad_eq, grad_heat h hm (pow_pos hr 2)]
  · have := grad_semigroup h hm (pow_pos hr 2) (pow_pos hr' 2) y j
    have e : √(r ^ 2 + r' ^ 2) ^ 2 = r ^ 2 + r' ^ 2 := Real.sq_sqrt (by positivity)
    simp only [heatGrad_eq, e]
    exact this
  · have := integral_mul_grad_gauss_eq_mixLaw h (hf.isH1Loc i) hm hr y j
    refine ⟨this.1, ?_⟩
    simp only [heatGrad, Matrix.of_apply]
    exact this.2

end HDHC.Plane
