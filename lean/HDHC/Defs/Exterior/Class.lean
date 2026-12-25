module

public import HDHC.Defs.Compact.SampleVariance
public import HDHC.Defs.Cube.Basic

/-!
# Classes of levels, the bound (9.3), and the mean price of a cube

The bound (9.3) is a property of a class of levels, `HasVarianceBound`. For `d ≥ 5` it is proved for
all levels, for `d = 4` for two classes that together contain the levels in use. The exterior trial
takes it as a hypothesis, for a class that is arbitrary; so it serves both cases.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

/-! ## The numbers (9.1) -/

namespace Exterior

/-- `κ = 10⁻⁶`. -/
def kap : ℝ := 1 / 10 ^ 6

/-- `α = 10⁻⁸`. -/
def alp : ℝ := 1 / 10 ^ 8

/-- `s₀ = 10⁻¹⁰`, the number `σ` of the paper. -/
def sig : ℝ := 1 / 10 ^ 10

/-- `θ₀ = s₀ / 100`. -/
def the : ℝ := 1 / 10 ^ 12

/-- `η₉ = θ₀ / 100`; the lower level is `W = U^{1-η₉}`. -/
def eta : ℝ := 1 / 10 ^ 14

/-- `ε₀ = η₉ / 100`. -/
def eps : ℝ := 1 / 10 ^ 16

/-- `β₉ = 1/2 + ε₀`; all shapes of Section 9 have this `β` and `e = 1/4`. -/
def bet : ℝ := 1 / 2 + eps

end Exterior

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-! ## Classes of levels -/

/-- A class of levels: a property of a level in an environment with the constant `K`. -/
def LevelClass (d : ℕ) := ∀ (n : ℕ) (S : Type) [MeasurableSpace S],
  CellEnv d S → ℝ → Level d n S → Prop

/-- The class of all levels, for `d ≥ 5`. -/
def LevelClass.all (d : ℕ) : LevelClass d := fun _ _ _ _ _ _ => True

/-- The second largest eigenvalue of the symmetric matrix `M` is at least `r`: there is a plane on
which the form of `M` is at least `r` times the square of the length. -/
def HasSecondEigenvalueGE (M : Mat d) (r : ℝ) : Prop :=
  ∃ v w : Vec d, vecNormSq v = 1 ∧ vecNormSq w = 1 ∧ vecDot v w = 0 ∧
    ∀ s t : ℝ, r * (s ^ 2 + t ^ 2) ≤ vecDot (s • v + t • w) (M *ᵥ (s • v + t • w))

/-- The levels with `m_U^{(2)} ≥ U^κ`. -/
def LevelClass.wide (d : ℕ) : LevelClass d := fun _ _ _ _ _ F =>
  HasSecondEigenvalueGE F.M (F.U ^ Exterior.kap)

/-- **The bound (9.3)** for a class of levels and kernels in `𝔎_m`, E24: if `m_U^+ > U^{1-θ₀}`, then
`R_{l,W} ≤ (2K)^C U^{-4 s₀}` for `W = U^{1-η₉}`, every reduction `Λ_W`, `S_W ≤ l ≤ 2 U^{1/2+s₀}`,
every kernel and every point. The constant depends on the class constant and on `E`. -/
def HasVarianceBound (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (𝒩 : LevelClass d) (m : ℕ) :
    Prop :=
  ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
    IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) → 𝒩 n S V K F →
    F.U ^ (1 - Exterior.the) < opNorm F.M →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ (l : ℝ) (χ : Vec d → ℝ) (y : Vec d), IsKernel m χ →
      W.radius Exterior.bet (1 / 4) E K ≤ l → l ≤ 2 * F.U ^ (1 / 2 + Exterior.sig) →
      sampleVariance V F W b u₁ u₂ l χ y ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(4 * Exterior.sig)))

/-- `F` is in the class `𝒩`, and at every power of two below its level there is a direct reduction
of `F` in `𝒩` with the class constant `c`. This is what the exterior trial needs of the networks
`Λ_U`, `U ∈ 𝒱`, of X5. The list of levels is finite and known before `F`, as Proposition 4.1(i),
(ii) requires. All other reductions come from `ChainExistence`. -/
def HasChildren {S : Type} [MeasurableSpace S] (𝔟 : CompactBase) (𝒩 : LevelClass d) (c : ℝ)
    (V : CellEnv d S) (K : ℝ) (F : Level d n S) : Prop :=
  𝒩 n S V K F ∧ ∀ i : ℕ, (2 : ℝ) ^ i < F.U →
    ∃ G : Level d n S, G.U = 2 ^ i ∧ IsLevel V c G ∧ IsReduction V 𝔟.compare G F ∧ 𝒩 n S V K G

/-! ## The mean price of a cube -/

/-- `𝔼 M_{U,L} ≤ (1 + C U^ξ / L) G_U` for every cube of `L^d` cells: the second part of (2.5) for a
level. The price is nonnegative and, by `CubeMeasurable`, measurable. -/
def HasCubeBound (C ξ : ℝ) (V : CellEnv d S) (F : Level d n S) : Prop :=
  ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L → ∀ b : BlockVec d,
    ∫⁻ x, ENNReal.ofReal (cubePrice (fun z => F.net (x z)) (cubeCells z₀ L) b) ∂V.law ≤
      ENNReal.ofReal ((1 + C * F.U ^ ξ / L) * meanForm F.T F.Km b.1 b.2)

/-- The matrix of the form `G(p, q) = p · T p + (q - K p) · T⁻¹ (q - K p)`, for `K` skew. -/
def formMatrix (T Km : Mat d) : BlockMat d where
  upperLeft := T + Kmᵀ * T⁻¹ * Km
  upperRight := -(Kmᵀ * T⁻¹)
  lowerLeft := -(T⁻¹ * Km)
  lowerRight := T⁻¹

end

end HDHC
