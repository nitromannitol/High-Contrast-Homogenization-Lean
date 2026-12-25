module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.ThreeStart.Fields

/-!
# The trial at one level on a cube, in every dimension

Which is T3.5 for every dimension.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E32a: if the means of the two fields at the dyadic lengths decay like `A₀ l^{-p}`, `0 < p < 2`,
`p ≠ 1`, then on every cube of `L^d` cells there is an admissible pair `(f, h)` at the load `b`
whose distance to `X_U` costs at most `C_* A₀ L^{d - min(p, 1)} 𝒢_U(b)`; hence
`𝔼 M_{U,L}[b] ≤ (1 + C_* A₀ L^{-min(p, 1)}) G_U(b)`. The power `a` of the weights in the hypothesis
depends on `d` and the structure constants only. The case `d = 3` is `OneLevelTrial`.

The environment is a `WalkEnv`, not a `Level`, so C4 is used in its form for a `WalkEnv`, and C11b
(`LocalPriceMeans`, stated for levels) is not used: the terms at the first cut are priced with
`LocalPrices` and the weighted bounds of `LimitVoltage`. -/
def OneLevelCube.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 3 ≤ d → ∃ a : ℝ, 0 ≤ a ∧
    ∀ (ρ : Vec d → ℝ) (p : ℝ), IsBump ρ → 0 < p → p < 2 → p ≠ 1 → ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ A₀ : ℝ, 1 ≤ A₀ →
      (∀ (m : ℕ) (χ : Vec d → ℝ), IsKernel 2 χ → ∀ (y : Vec d) (z : Fin d → ℤ),
        E.fieldMean U ρ b u₁ u₂ χ ((2 ^ m : ℝ) • 1) a y z ≤
          ENNReal.ofReal (A₀ * (2 ^ m : ℝ) ^ (-p) * (meanForm T Km b.1 b.2 / √U))) →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L →
        (∃ f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ,
          (∀ z x, Measurable fun s' => f s' z x) ∧ (∀ z x, Measurable fun s' => h s' z x) ∧
          (∀ᵐ s' ∂E.law, IsAdmissiblePair (cubeCells z₀ L) b (f s') (h s')) ∧
          ∫⁻ s', ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (unitPrice U (E.field s' z)
              (f s' z - cellVolt (u₁ s' + u₂ s') z)
              (h s' z - (E.physCurrent U u₁ s' z - E.transpose.physCurrent U u₂ s' z))) ∂E.law ≤
            ENNReal.ofReal ((2 * K * U) ^ c * A₀ * (L : ℝ) ^ (d - min p 1) *
              (meanForm T Km b.1 b.2 / √U))) ∧
        ∫⁻ s', ENNReal.ofReal
            (cubePrice (fun z => physMap U (E.field s' z)) (cubeCells z₀ L) b) ∂E.law ≤
          ENNReal.ofReal ((1 + (2 * K * U) ^ c * A₀ * (L : ℝ) ^ (-min p 1)) *
            meanForm T Km b.1 b.2)

end HDHC
