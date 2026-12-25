module

public import HDHC.Defs.Cell.RefinedNodes
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Nonlinear tests of a solution in the interior of a cell

Part D, first two subsections. Nodes D-comp, D-refine, (3.11), (3.12).

A field with `m` components is a family of `m` functions in `H¹`. Its value at a point is
`voltOf u x` in `Volt m`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d m : ℕ} {U : Set (Vec d)}

/-- The value of a field with `m` components. -/
def voltOf (u : Fin m → Vec d → ℝ) (x : Vec d) : Volt m := WithLp.toLp 2 fun i => u i x

/-- The value of a family of functions in `H¹`. -/
def valueOf (u : Fin m → H1Function U) : Vec d → Volt m := voltOf fun i => (u i).toFun

/-- The mean `Z_D` of a field on a set. -/
def voltAverage (D : Set (Vec d)) (u : Fin m → H1Function U) : Volt m :=
  WithLp.toLp 2 fun i => volumeAverage D (u i).toFun

/-- The gradient `∂_x W(x, u) + ∂_a W(x, u) ∇u` of `W(x, u)`. -/
def compGrad (W : Vec d → Volt m → ℝ) (u : Fin m → H1Function U) (x : Vec d) : Vec d := fun k =>
  (fderiv ℝ (fun y => W y (valueOf u x)) x) (Pi.single k 1) +
    ∑ i, (fderiv ℝ (W x) (valueOf u x)) (EuclideanSpace.single i 1) * (u i).grad x k

/-- `W` is smooth on `ℝ^d × V`. -/
def IsSmoothMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (F : Vec d → V → W) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) fun q : Vec d × V => F q.1 q.2

/-- `|∂_a W| ≤ l₀` and `|∂_x W(x, a)| ≤ l₁ (1 + |a|)` for `x ∈ O`. The norm of `∂_x W` is that for
the maximum norm of `ℝ^d`. -/
structure HasLinearGrowth (O : Set (Vec d)) (l₀ l₁ : ℝ) (W : Vec d → Volt m → ℝ) : Prop where
  volt : ∀ x ∈ O, ∀ a, ‖fderiv ℝ (W x) a‖ ≤ l₀
  space : ∀ x ∈ O, ∀ a, ‖fderiv ℝ (fun y => W y a) x‖ ≤ l₁ * (1 + ‖a‖)

/-- Convergence in `H¹(U)`. -/
structure TendstoH1 (u : ℕ → H1Function U) (v : H1Function U) : Prop where
  fun_tendsto : Filter.Tendsto
    (fun k => eLpNorm (fun x => (u k).toFun x - v.toFun x) 2 (volume.restrict U))
    Filter.atTop (nhds 0)
  grad_tendsto : ∀ i, Filter.Tendsto
    (fun k => eLpNorm (fun x => (u k).grad x i - v.grad x i) 2 (volume.restrict U))
    Filter.atTop (nhds 0)

/-- `div 𝐚 ∇u = 0` in `U`. -/
def IsWeakSolution (a : CoeffField d) (u : H1Function U) : Prop :=
  ∀ φ : H10Function U, ∫ x in U, vecDot (φ.grad x) (matVecMul (a x) (u.grad x)) = 0

/-- `∫_U ∇u : 𝐚 ∇u`, summed over the components. -/
def gradEnergy (D : Set (Vec d)) (a : CoeffField d) (u : Fin m → H1Function U) : ℝ :=
  ∫ x in D, ∑ i, vecDot ((u i).grad x) (matVecMul (a x) ((u i).grad x))

/-- `∇[W(x, u)] : 𝐚 ∇u` at a point, for `W` with values in `ℝ^m`. -/
def testDensity (a : CoeffField d) (W : Vec d → Volt m → Volt m) (u : Fin m → H1Function U)
    (x : Vec d) : ℝ :=
  ∑ i, vecDot (compGrad (fun y b => W y b i) u x) (matVecMul (a x) ((u i).grad x))

/-- `Σ_i W_i(x, u) (𝐚 ∇u_i) · ∇χ` at a point. -/
def fluxDensity (a : CoeffField d) (W : Vec d → Volt m → Volt m) (χ : Vec d → ℝ)
    (u : Fin m → H1Function U) (x : Vec d) : ℝ :=
  ∑ i, W x (valueOf u x) i *
    vecDot (matVecMul (a x) ((u i).grad x)) fun k => (fderiv ℝ χ x) (Pi.single k 1)

/-- `m_D = s^{1 - (d + γ)/2} √E_D`, `E_D = ρ ∫_D ∇u : 𝐚 ∇u`, `s` the side of `D`. -/
def cubeSize (γ ρ : ℝ) (D : Cube d) (a : CoeffField d) (u : Fin m → H1Function U) : ℝ :=
  D.side ^ (1 - (d + γ) / 2) * √(ρ * gradEnergy D.toSet a u)

/-- `W` is a voltage gradient at the points of `O`. (`IsVoltageGradient` is the case of the closed
cell.) -/
def IsVoltageGradientOn (O : Set (Vec d)) (W : Vec d → Volt m → Volt m) : Prop :=
  ∃ Φ : Vec d → Volt m → ℝ, ∀ x ∈ O, ∀ a, HasGradientAt (Φ x) (W x a) a

/-! ## Boundary layers of the cell -/

/-- The points of the open cell at distance at most `t` from its boundary. -/
def boundaryLayer (d : ℕ) (t : ℝ) : Set (Vec d) :=
  {x ∈ (unitCell (0 : Fin d → ℤ)).toSet | ∃ i, 1 / 2 - |x i| ≤ t}

/-- `χ_j(x) = 1 - Π_F λ(δ_F(x) / r_j)` over the faces `F`, `r_j = 3^{-a j}`, for `j ≥ 1`, and
`χ_0 = 1`. Here `λ(t)` is a smooth step from `0` at `t = 1` to `1` at `t = 2`. -/
def layerCutoff (a j : ℕ) (x : Vec d) : ℝ :=
  if j = 0 then 1 else
    1 - ∏ i, Real.smoothTransition ((1 / 2 - x i) / mesh (a * j) - 1) *
      Real.smoothTransition ((1 / 2 + x i) / mesh (a * j) - 1)

/-- `θ_j = χ_j - χ_{j+1}` for `j < N` and `θ_N = χ_N`. -/
def layerWeight (a N j : ℕ) (x : Vec d) : ℝ :=
  if j < N then layerCutoff a j x - layerCutoff a (j + 1) x else layerCutoff a j x

end

end HDHC
