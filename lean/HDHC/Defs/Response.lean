module

public import HDHC.Defs.Coefficient
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The variational matrix `A(Q)`, its expectation, `Θ_L` and `L_σ`
-/

@[expose] public section

open MeasureTheory

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Cubes -/

/-- A cube with faces parallel to the coordinate planes, given by its center and its side. -/
@[ext] structure Cube (d : ℕ) where
  center : Vec d
  side : ℝ

/-- The open set of points of a cube. -/
def Cube.toSet (Q : Cube d) : Set (Vec d) :=
  {x | ∀ i, Q.center i - Q.side / 2 < x i ∧ x i < Q.center i + Q.side / 2}

/-- The cube `Q_r = (-r/2, r/2)^d`. -/
def centeredCube (d : ℕ) (r : ℝ) : Cube d := ⟨0, r⟩

/-- One of the `3^d` cubes obtained by trisecting every side of `Q`. In direction `i` it is the
left, middle or right third when `e i = 0, 1, 2`. -/
def Cube.third (Q : Cube d) (e : Fin d → Fin 3) : Cube d :=
  ⟨fun i => Q.center i + (((e i : ℕ) : ℝ) - 1) * (Q.side / 3), Q.side / 3⟩

/-- `IsTriadicDescendant Q R`: `R` is a triadic descendant of `Q`, that is `Q` itself or a cube
obtained from `Q` by repeatedly trisecting every side. -/
inductive IsTriadicDescendant (Q : Cube d) : Cube d → Prop
  | refl : IsTriadicDescendant Q Q
  | third {R : Cube d} (h : IsTriadicDescendant Q R) (e : Fin d → Fin 3) :
      IsTriadicDescendant Q (R.third e)

/-! ## Sobolev spaces and solenoidal fields -/

/-- `g` is the weak `i`-th derivative of `u` in `U`. -/
def HasWeakPartialDerivOn (U : Set (Vec d)) (i : Fin d) (u g : Vec d → ℝ) : Prop :=
  ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, u x * (fderiv ℝ φ x) (Pi.single i 1) ∂volume = -∫ x in U, g x * φ x ∂volume

/-- An element of `H¹(U)`: a function in `L²(U)` with a weak gradient in `L²(U)`. -/
structure H1Function (U : Set (Vec d)) where
  toFun : Vec d → ℝ
  grad : Vec d → Vec d
  memL2 : MemLp toFun 2 (volume.restrict U)
  gradMemL2 : ∀ i : Fin d, MemLp (fun x => grad x i) 2 (volume.restrict U)
  hasWeakGradient : ∀ i : Fin d, HasWeakPartialDerivOn U i toFun (fun x => grad x i)

/-- An element of `H¹₀(U)`: a limit in `H¹(U)` of smooth functions compactly supported in `U`. -/
structure H10Function (U : Set (Vec d)) extends H1Function U where
  approx : ℕ → Vec d → ℝ
  approx_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (approx n)
  approx_hasCompactSupport : ∀ n, HasCompactSupport (approx n)
  approx_support_subset : ∀ n, tsupport (approx n) ⊆ U
  tendsto_approx : Filter.Tendsto
    (fun n => eLpNorm (fun x => approx n x - toH1Function.toFun x) 2 (volume.restrict U))
    Filter.atTop (nhds 0)
  tendsto_approx_grad : ∀ i : Fin d, Filter.Tendsto
    (fun n => eLpNorm (fun x => (fderiv ℝ (approx n) x) (Pi.single i 1) -
      toH1Function.grad x i) 2 (volume.restrict U)) Filter.atTop (nhds 0)

/-- `F ∈ L²(U; ℝ^d)` has zero divergence and zero normal trace: it is orthogonal to the gradient
of every function in `H¹(U)`. -/
structure IsSolenoidalZeroNormalTrace (U : Set (Vec d)) (F : Vec d → Vec d) : Prop where
  memL2 : MemLp F 2 (volume.restrict U)
  orthogonal : ∀ φ : H1Function U, ∫ x in U, vecDot (F x) (φ.grad x) ∂volume = 0

/-! ## The variational matrix (1.1) -/

/-- `|(g, j)|²_𝓜 = g · s g + |j - k g|²_{s⁻¹}` for the matrix `A = s + k`, first line of (1.1). -/
def pairEnergy (A : Mat d) (X : BlockVec d) : ℝ :=
  vecDot X.1 (matVecMul (symmPart A) X.1) +
    vecDot (X.2 - matVecMul (skewPart A) X.1)
      (matVecMul (symmPart A)⁻¹ (X.2 - matVecMul (skewPart A) X.1))

/-- The average `⨍_U f`. -/
def volumeAverage (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ :=
  (volume U).toReal⁻¹ * ∫ x in U, f x ∂volume

/-- The energies `⨍_U |(p + ∇u, q + F)|²_𝓜` of the competitors in (1.1), for the load
`b = (p, q)`: `u ∈ H¹₀(U)` and `F ∈ L²(U; ℝ^d)` with zero divergence and zero normal trace. -/
def competitorEnergies (U : Set (Vec d)) (a : CoeffField d) (b : BlockVec d) : Set ℝ :=
  {m | ∃ (u : H10Function U) (F : Vec d → Vec d), IsSolenoidalZeroNormalTrace U F ∧
    m = volumeAverage U (fun x => pairEnergy (a x) (b.1 + u.grad x, b.2 + F x))}

/-- The number `A(U)[b]` of (1.1). -/
def responseForm (U : Set (Vec d)) (a : CoeffField d) (b : BlockVec d) : ℝ :=
  sInf (competitorEnergies U a b)

/-- The symmetric matrix `A(U)` with `A(U)[b] = b · A(U) b`, recovered from the form by
polarization. -/
def responseMatrix (U : Set (Vec d)) (a : CoeffField d) : BlockMat d :=
  blockMatOf fun α β =>
    if α = β then responseForm U a (blockBasis α)
    else (responseForm U a (blockBasis α + blockBasis β) - responseForm U a (blockBasis α) -
      responseForm U a (blockBasis β)) / 2

/-! ## The expectation, the sample contrast and the length `L_σ` -/

/-- The matrix `𝔼 A(U)`, entry by entry. It is meaningful under `HasFiniteResponse P U`. -/
def meanResponse (P : Measure (CoeffSpace d)) (U : Set (Vec d)) : BlockMat d :=
  blockMatOf fun α β => ∫ a, blockMatEntry (responseMatrix U a.field) α β ∂P

/-- `𝔼 A(U)` is finite and positive definite: every entry of `A(U)` is integrable (in particular
measurable), and the matrix of expectations is symmetric and positive definite. This is what (1.3)
presupposes. -/
structure HasFiniteResponse (P : Measure (CoeffSpace d)) (U : Set (Vec d)) : Prop where
  integrable : ∀ α β : BlockCoord d,
    Integrable (fun a : CoeffSpace d => blockMatEntry (responseMatrix U a.field) α β) P
  isSymm : IsSymmetricBlockMat (meanResponse P U)
  posDef : BlockPosDef (meanResponse P U)

/-- The sample contrast `Θ_L` of (1.3): the contrast of `𝔼 A(Q_L)`. The paper uses odd `L`. -/
def sampleContrast (P : Measure (CoeffSpace d)) (L : ℕ) : ℝ :=
  blockContrast (meanResponse P (centeredCube d L).toSet)

/-- The length `L_σ`: the least `3^m`, `m = 0, 1, …`, with `Θ_{3^j} ≤ 1 + σ` for every integer `j ≥
m`, and infinity if there is none. -/
def sampleLength (P : Measure (CoeffSpace d)) (σ : ℝ) : ENNReal :=
  sInf {ℓ | ∃ m : ℕ, ℓ = 3 ^ m ∧ ∀ j : ℕ, m ≤ j → sampleContrast P (3 ^ j) ≤ 1 + σ}

end

end HDHC
