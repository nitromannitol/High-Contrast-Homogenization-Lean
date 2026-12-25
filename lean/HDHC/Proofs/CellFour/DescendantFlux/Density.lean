module

public import HDHC.Proofs.CellFour.DescendantFlux.Cutoff
public import HDHC.Proofs.CellFour.DescendantFlux.Symmetric
public import HDHC.Proofs.CellFour.DescendantTest.Mean
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The two parts of the density of a test with a cutoff

Helpers for `HDHC.DescendantFlux.Stmt`. The density of `χ W(u)` is the part with the derivative of
`W`, which the energy controls, and the flux through the gradient of `χ`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC.CellB.DescendantFlux

open DescendantTest

variable {d m : ℕ} {U : Set (Vec d)}

theorem fderiv_apply {W : Volt m → Volt m} (hW : ContDiff ℝ (⊤ : ℕ∞) W) (b s : Volt m)
    (i : Fin m) : fderiv ℝ (fun b => W b i) b s = fderiv ℝ W b s i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp b
    (hW.differentiable (by simp) b).hasFDerivAt
  exact congrArg (fun T => T s) h.fderiv

theorem compGrad_const {W : Volt m → Volt m} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (u : Fin m → H1Function U) (x : Vec d) (i : Fin m) (k : Fin d) :
    compGrad (fun _ b => W b i) u x k =
      ∑ j, fderiv ℝ W (valueOf u x) (EuclideanSpace.single j 1) i * (u j).grad x k := by
  simp [compGrad, fderiv_apply hW]

/-- The density of `(χ - χ(0)) W(u)`. -/
theorem testDensity_cutoff (a : CoeffField d) {W : Volt m → Volt m} {χ : Vec d → ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (u : Fin m → H1Function U)
    (x : Vec d) : testDensity a (fun y b => (χ y - χ 0) • W b) u x =
      (χ x - χ 0) * testDensity a (fun _ => W) u x + fluxDensity a (fun _ => W) χ u x := by
  have key : ∀ i, compGrad (fun y b => ((χ y - χ 0) • W b) i) u x =
      (χ x - χ 0) • compGrad (fun _ b => W b i) u x +
        W (valueOf u x) i • fun k => fderiv ℝ χ x (Pi.single k 1) := by
    intro i
    funext k
    have h1 : fderiv ℝ (fun y => (χ y - χ 0) * W (valueOf u x) i) x =
        W (valueOf u x) i • fderiv ℝ χ x := by
      rw [fderiv_mul_const ((hχ.differentiable (by simp) x).sub_const _), fderiv_sub_const]
    have h2 : fderiv ℝ (fun b => (χ x - χ 0) * W b i) (valueOf u x) =
        (χ x - χ 0) • fderiv ℝ (fun b => W b i) (valueOf u x) :=
      fderiv_const_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _
        (hW.differentiable (by simp) _)) _
    simp only [compGrad, PiLp.smul_apply, smul_eq_mul, h1, h2, fderiv_fun_const, Pi.zero_apply,
      Pi.add_apply, Pi.smul_apply, _root_.smul_apply,
      _root_.zero_apply, zero_add, Finset.mul_sum, mul_assoc]
    ring
  simp only [testDensity, fluxDensity, key, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecDot_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (fun k => fderiv ℝ χ x (Pi.single k 1))]

/-- The part with the derivative of `W` is at most `L` times the energy. -/
theorem abs_testDensity_le {a : CoeffField d} {W : Volt m → Volt m} {Φ : Volt m → ℝ} {L : ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hΦ : ∀ b, HasGradientAt Φ (W b) b) (hL : 0 ≤ L)
    (hWL : ∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖) (u : Fin m → H1Function U) {x : Vec d}
    (hA : ∀ ξ : Vec d, 0 ≤ vecDot ξ (matVecMul (a x) ξ)) :
    |testDensity a (fun _ => W) u x| ≤
      L * ∑ i, vecDot ((u i).grad x) (matVecMul (a x) ((u i).grad x)) := by
  have hT : ‖fderiv ℝ W (valueOf u x)‖ ≤ L :=
    norm_fderiv_le_of_lip' ℝ hL (Filter.Eventually.of_forall fun b => hWL b _)
  refine le_trans (le_of_eq ?_) (abs_sum_form_le hT
    (fun s t => fderiv_gradient_symm hW hΦ _ s t) hA fun i => (u i).grad x)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecDot, compGrad_const hW, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

variable {O : Box d}

theorem memLp_valueOf (u : Fin m → H1Function O.toSet) :
    MemLp (valueOf u) 2 (volume.restrict O.toSet) :=
  memLp_piLp_iff.2 fun i => (u i).memL2

theorem integrable_testDensity (a : CoeffSpace d) {W : Volt m → Volt m} {L : ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hL : 0 ≤ L) (hWL : ∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖)
    (u : Fin m → H1Function O.toSet) :
    Integrable (testDensity a.field (fun _ => W) u) (volume.restrict O.toSet) := by
  have hell := C6.isEllipticOn_coeff a O
  refine integrable_finsetSum _ fun i _ =>
    integrable_vecDot ?_ (hell.memLp_flux (u i).memLp_grad).1
  refine memLp_pi_iff.2 fun k => ?_
  simp only [compGrad_const hW]
  refine memLp_finsetSum _ fun j _ => ?_
  have hc : Continuous fun b => fderiv ℝ W b (EuclideanSpace.single j 1) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hW.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hj := memLp_pi_iff.1 (u j).memLp_grad k
  refine hj.of_le_mul (c := L) ((hc.comp_aestronglyMeasurable
    (memLp_valueOf u).aestronglyMeasurable).mul hj.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (PiLp.norm_apply_le _ i).trans (((fderiv ℝ W _).le_opNorm _).trans ?_)
  rw [PiLp.norm_single, norm_one, mul_one]
  exact norm_fderiv_le_of_lip' ℝ hL (Filter.Eventually.of_forall fun b => hWL b _)

theorem integrable_fluxDensity (a : CoeffSpace d) {W : Volt m → Volt m} {χ : Vec d → ℝ} {L K : ℝ}
    (hW : Continuous W) (hWL : ∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hK : ∀ x ∈ O.toSet, ‖fderiv ℝ χ x‖ ≤ K)
    (u : Fin m → H1Function O.toSet) :
    Integrable (fluxDensity a.field (fun _ => W) χ u) (volume.restrict O.toSet) := by
  have hell := C6.isEllipticOn_coeff a O
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict O.toSet) :=
    ⟨by simpa using O.volume_ne_top.lt_top⟩
  have hWu : MemLp (fun x => W (valueOf u x)) 2 (volume.restrict O.toSet) := by
    have h0 : MemLp (fun x => W (valueOf u x) - W 0) 2 (volume.restrict O.toSet) :=
      (memLp_valueOf u).of_le_mul (c := L) ((hW.sub continuous_const).comp_aestronglyMeasurable
        (memLp_valueOf u).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by simpa using hWL (valueOf u x) 0)
    exact (h0.add (memLp_const (W 0))).ae_eq
      (Filter.Eventually.of_forall fun x => sub_add_cancel (W (valueOf u x)) (W 0))
  refine integrable_finsetSum _ fun i _ => ?_
  have hi := memLp_piLp_iff.1 hWu i
  have h2 : MemLp (fun x k => W (valueOf u x) i * fderiv ℝ χ x (Pi.single k 1)) 2
      (volume.restrict O.toSet) := by
    refine memLp_pi_iff.2 fun k => ?_
    have hc : Continuous fun x => fderiv ℝ χ x (Pi.single k 1) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine hi.of_le_mul (c := K) (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (((fderiv ℝ χ x).le_opNorm _).trans ?_) (norm_nonneg _)
    rw [Pi.norm_single, norm_one, mul_one]
    exact hK x hx
  refine (integrable_vecDot (hell.memLp_flux (u i).memLp_grad).1 h2).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [vecDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end HDHC.CellB.DescendantFlux
