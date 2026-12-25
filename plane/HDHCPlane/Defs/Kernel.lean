import HDHCPlane.Defs.Data
import Mathlib.Probability.Distributions.Gamma

/-!
# Gaussian kernels, bumps, and the averages of the correctors
-/

open MeasureTheory

namespace HDHC.Plane

noncomputable section

/-- `β_r(x) = 4 / (π r² det 𝐪) (1 - |𝐪⁻¹ x|² / r²)₊³`, for `r > 0`. -/
def bump (q : Mat 2) (r : ℝ) (x : Vec 2) : ℝ :=
  4 / (Real.pi * r ^ 2 * q.det) * max 0 (1 - gaugeSq q x / r ^ 2) ^ 3

/-- `g_t(x) = (4 π t det 𝐪)⁻¹ exp(-|𝐪⁻¹ x|² / (4 t))`, for `t > 0`. -/
def gauss (q : Mat 2) (t : ℝ) (x : Vec 2) : ℝ :=
  (4 * Real.pi * t * q.det)⁻¹ * Real.exp (-(gaugeSq q x) / (4 * t))

/-- `μ_r`: the law of `2 r √τ`, where `τ` has the density `τ⁴ e^{-τ} / 24` on `(0, ∞)`, the Gamma
law with parameters `5` and `1` (`Γ(5) = 24`). -/
def mixLaw (r : ℝ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure 5 1).map fun τ => 2 * r * √τ

/-- The convolution `(f * g_t)(x) = ∫ g_t(x - z) f(z) dz`. It converges for functions that grow at
most polynomially in `L²`, `HeatPotential.Stmt`. -/
def heat (q : Mat 2) (t : ℝ) (f : Vec 2 → ℝ) (x : Vec 2) : ℝ := ∫ z, gauss q t (x - z) * f z

/-- What the convolutions with `g_t` need of a pair of functions: they are in `H¹_loc(ℝ²)` and grow
at most polynomially, in `L²` on the ellipses about the origin. For the correctors and the stream
functions this follows from `Growth.Stmt`. -/
structure HasGrowth (q : Mat 2) (f : Potential) : Prop where
  isH1Loc : ∀ i, IsH1Loc Set.univ (f.val i) (f.grad i)
  growth : ∀ i, ∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, f.val i x ^ 2 ≤ B * r ^ k

/-- The matrix with columns `∇(f_{e_i} * g_{r²})(y) = ∫ f_{e_i}(x) ∇g_{r²}(y - x) dx`. For `f = φ`
this is `V_r(y)`. -/
def heatGrad (q : Mat 2) (r : ℝ) (f : Potential) (y : Vec 2) : Mat 2 :=
  Matrix.of fun j i => ∫ x, f.val i x * grad (gauss q (r ^ 2)) (y - x) j

namespace HomData

variable (D : HomData)

/-- `𝐪 = λ_min(s̄)^{-1/2} s̄^{1/2}`. -/
def q : Mat 2 := shape D.sbar

/-- `V_r(y)`. -/
def V (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : Mat 2 := heatGrad D.q r (D.phi a) y

/-- `W_r(y)`, with `W_r(y) e = R ∇(σ_e * g_{r²})(y)`. -/
def W (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : Mat 2 := rot * heatGrad D.q r (D.sig a) y

/-- `D_r = W_r - s̄ V_r`. -/
def Dev (r : ℝ) (y : Vec 2) (a : CoeffSpace 2) : Mat 2 := D.W r y a - D.sbar * D.V r y a

end HomData

end

end HDHC.Plane
