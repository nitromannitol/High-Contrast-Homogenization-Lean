module

public import HDHC.Defs.Compact.Minimum
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Derivatives in linear coordinates

The rules for `coordDeriv` that C21 and C22 use.
-/

@[expose] public section

open MeasureTheory Matrix Filter
open scoped ContDiff Topology

namespace HDHC

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `∂_L^α f (x)` is the derivative of `f` in the directions `L e_j`. -/
theorem coordDeriv_eq_apply (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) :
    coordDeriv L j f x = iteratedFDeriv ℝ k f x fun i => L *ᵥ Pi.single (j i) 1 := by
  let g : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.toLin' L)
  have h1 : (fun w : Vec d => f (x + L *ᵥ w)) = (fun y => f (x + y)) ∘ g := rfl
  have hf' : ContDiff ℝ ∞ fun y => f (x + y) := hf.comp (contDiff_const.add contDiff_id)
  rw [coordDeriv, h1, g.iteratedFDeriv_comp_right hf' 0 (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp [g]

theorem contDiff_coordDeriv (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coordDeriv L j f) := by
  have h : coordDeriv L j f =
      fun x => iteratedFDeriv ℝ k f x fun i => L *ᵥ Pi.single (j i) 1 :=
    funext (coordDeriv_eq_apply L j hf)
  rw [h]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec d) E _).contDiff.comp
    (hf.iteratedFDeriv_right (by simp))

theorem coordDeriv_zero (L : Mat d) (j : Fin 0 → Fin d) (f : Vec d → E) :
    coordDeriv L j f = f := by
  funext x
  simp [coordDeriv]

/-- The first direction of the list is the outer derivative. -/
theorem coordDeriv_succ (L : Mat d) {k : ℕ} (j : Fin (k + 1) → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (x : Vec d) : coordDeriv L j f x =
      fderiv ℝ (coordDeriv L (Fin.tail j) f) x (L *ᵥ Pi.single (j 0) 1) := by
  have h : coordDeriv L (Fin.tail j) f = ContinuousMultilinearMap.apply ℝ (fun _ => Vec d) E
      (fun i => L *ᵥ Pi.single (Fin.tail j i) 1) ∘ iteratedFDeriv ℝ k f :=
    funext (coordDeriv_eq_apply L _ hf)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k)) x
  rw [h, fderiv_comp x (ContinuousLinearMap.differentiableAt _) hd, ContinuousLinearMap.fderiv,
    coordDeriv_eq_apply L j hf, iteratedFDeriv_succ_apply_left]
  rfl

/-- A continuous linear map commutes with the derivatives. -/
theorem coordDeriv_clm (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E}
    (hf : ContDiff ℝ ∞ f) (T : E →L[ℝ] F) (x : Vec d) :
    coordDeriv L j (fun y => T (f y)) x = T (coordDeriv L j f x) := by
  have h1 : (fun y => T (f y)) = T ∘ f := rfl
  rw [h1, coordDeriv_eq_apply L j (T.contDiff.comp hf), coordDeriv_eq_apply L j hf,
    T.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top)]
  rfl

theorem measurable_coordDeriv {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (L : Mat d) {f : Ω → Vec d → E} (hf : ∀ o, ContDiff ℝ ∞ (f o))
    (hm : ∀ y, Measurable fun o => f o y) : ∀ {k : ℕ} (j : Fin k → Fin d) (y : Vec d),
      Measurable fun o => coordDeriv L j (f o) y := by
  intro k
  induction k with
  | zero => intro j y; simpa only [coordDeriv_zero] using hm y
  | succ k ih =>
    intro j y
    let v := L *ᵥ Pi.single (j 0) (1 : ℝ)
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) o => ((n : ℝ) + 1) •
      (coordDeriv L (Fin.tail j) (f o) (y + ((n : ℝ) + 1)⁻¹ • v) -
        coordDeriv L (Fin.tail j) (f o) y)) (fun n => ((ih _ _).sub (ih _ _)).const_smul _) ?_
    rw [tendsto_pi_nhds]
    intro o
    rw [coordDeriv_succ L j (hf o)]
    have hd := ((contDiff_coordDeriv L (Fin.tail j) (hf o)).differentiable (by simp) y).hasFDerivAt
    exact (hd.lim_real v).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

end HDHC
