module

public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.ThreeStart.Fields

/-!
# The trial at one level on a cube, d = 3
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- T3.5: if the means of the two fields at the dyadic lengths decay like `A₀ l^{-p}`, `0 < p < 2`,
`p ≠ 1`, then on every cube of `L³` cells there is an admissible pair `(f, h)` at the load `b`
whose distance to `X_U` costs at most `C_* A₀ L^{3 - min(p, 1)} 𝒢_U(b)`; hence `𝔼 M_{U,L}[b] ≤ (1 +
C_* A₀ L^{-min(p, 1)}) G_U(b)`. The power `a` of the weights in the hypothesis depends on the
structure constants only. The hypothesis is for all kernels in `𝔎₂`; the proof uses multiples of
finitely many of them. -/
def OneLevelTrial.Stmt : Prop :=
  ∀ s : WalkConst, ∃ a : ℝ, 0 ≤ a ∧ ∀ (ρ : Vec 3 → ℝ) (p : ℝ), IsBump ρ → 0 < p → p < 2 → p ≠ 1 →
    ∃ c : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ A₀ : ℝ, 1 ≤ A₀ →
      (∀ (m : ℕ) (χ : Vec 3 → ℝ), IsKernel 2 χ → ∀ (y : Vec 3) (z : Fin 3 → ℤ),
        E.fieldMean U ρ b u₁ u₂ χ ((2 ^ m : ℝ) • 1) a y z ≤
          ENNReal.ofReal (A₀ * (2 ^ m : ℝ) ^ (-p) * (meanForm T Km b.1 b.2 / √U))) →
      ∀ (z₀ : Fin 3 → ℤ) (L : ℕ), 1 ≤ L →
        (∃ f h : Sample 3 S → (Fin 3 → ℤ) → Terminal 3 n → ℝ,
          (∀ z x, Measurable fun s' => f s' z x) ∧ (∀ z x, Measurable fun s' => h s' z x) ∧
          (∀ᵐ s' ∂E.law, IsAdmissiblePair (cubeCells z₀ L) b (f s') (h s')) ∧
          ∫⁻ s', ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (unitPrice U (E.field s' z)
              (f s' z - cellVolt (u₁ s' + u₂ s') z)
              (h s' z - (E.physCurrent U u₁ s' z - E.transpose.physCurrent U u₂ s' z))) ∂E.law ≤
            ENNReal.ofReal ((2 * K * U) ^ c * A₀ * (L : ℝ) ^ (3 - min p 1) *
              (meanForm T Km b.1 b.2 / √U))) ∧
        ∫⁻ s', ENNReal.ofReal
            (cubePrice (fun z => physMap U (E.field s' z)) (cubeCells z₀ L) b) ∂E.law ≤
          ENNReal.ofReal ((1 + (2 * K * U) ^ c * A₀ * (L : ℝ) ^ (-min p 1)) *
            meanForm T Km b.1 b.2)

end HDHC
