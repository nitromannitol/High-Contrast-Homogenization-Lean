import HDHCPlane.Defs.Kernel

/-!
# Convolutions of potentials with Gaussian kernels

It is a statement on functions with polynomial growth.

Inputs: GaussKernel, GaussMixture, BumpKernel.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S17 (i), (ii), without the stationarity, for functions `f_{e_1}, f_{e_2} ∈ H¹_loc` with
polynomial growth. The integrals of `f` against `g_t` and `∇g_t` converge absolutely; `(t, x) ↦ (f *
g_t)(x)` is smooth on `t > 0` and solves `∂_t = div 𝐪² ∇`; the columns of `heatGrad` are the
gradients of `f * g_{r²}`; `f * g_{t + t'} = (f * g_t) * g_{t'}`, and the same for the gradients;
and `∇(f * g_{r²})(y) = ∫ (∫ β_s(x - y) ∇f(x) dx) μ_r(ds)`. For the flux apply this to the stream
functions and multiply by `R`. -/
def HeatPotential.Stmt : Prop :=
  ∀ (Λ : ℝ) (q : Mat 2) (f : Potential), IsShape q Λ → HasGrowth q f → ∀ i : Fin 2,
    (∀ t : ℝ, 0 < t → ∀ x,
      Integrable (fun z => gauss q t (x - z) * f.val i z) ∧
      ∀ j, Integrable fun z => f.val i z * grad (gauss q t) (x - z) j) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec 2 => heat q p.1 (f.val i) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) ∧
    (∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun τ => heat q τ (f.val i) x)
      (∑ j, ∑ l, (q * q) j l * hess (heat q t (f.val i)) x j l) t) ∧
    (∀ r : ℝ, 0 < r → ∀ y j, grad (heat q (r ^ 2) (f.val i)) y j = heatGrad q r f y j i) ∧
    (∀ t t' : ℝ, 0 < t → 0 < t' → ∀ x,
      Integrable (fun z => gauss q t' (x - z) * heat q t (f.val i) z) ∧
      heat q (t + t') (f.val i) x = heat q t' (heat q t (f.val i)) x) ∧
    (∀ r r' : ℝ, 0 < r → 0 < r' → ∀ y j,
      Integrable (fun z => gauss q (r' ^ 2) (y - z) * heatGrad q r f z j i) ∧
      heatGrad q √(r ^ 2 + r' ^ 2) f y j i =
        ∫ z, gauss q (r' ^ 2) (y - z) * heatGrad q r f z j i) ∧
    ∀ r : ℝ, 0 < r → ∀ y j,
      Integrable (fun s => ∫ x, bump q s (x - y) * f.grad i x j) (mixLaw r) ∧
      heatGrad q r f y j i = ∫ s, (∫ x, bump q s (x - y) * f.grad i x j) ∂(mixLaw r)

end HDHC.Plane
