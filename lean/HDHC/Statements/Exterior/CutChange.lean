module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Defs.Exterior.ThinBox

/-!
# The change of the solutions by the cut
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E45a, with the definition of `s_z` and `r_z` in E45b, for almost every sample and every phase.
The new costs and energies are at most a multiple of the old ones plus terms whose sums are at most
`B √U` times the sums of `H_*^B d_z^+` and `H_*^B e_z^+` over a neighborhood of the gaps; and `|F₀
- F'|²` is at most `B √U` times the sum of all energies times the sum of the costs there. The width
of the collars is chosen after `r₀` and `k`. The phase, which may be any number, occurs only in the
set of cells. Inputs: `CutTransfer`, `SampleDecay`, `AdjointObservation`. -/
def CutChange.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' : ℕ), 1 ≤ c →
    ∀ r₀ k : ℕ, 2 ≤ r₀ → k ≤ r₀ → ∃ R₁ : ℕ, ∀ r₁ : ℕ, R₁ ≤ r₁ → ∃ (B : ℝ) (ρ : ℕ), 1 ≤ B ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ C : ThinCut D, C.r₀ = r₀ → C.r₁ = r₁ → IsCut c k' C →
        let 𝓜 := latticeNbhd ρ (D.gaps C.lam C.r₀)
        (∃ s : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞, (∀ z, Measurable (s z)) ∧
          (∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.cost (C.restrict x) z) ≤
            ENNReal.ofReal (B * D.cost x z) + s z x) ∧
          ∀ᵐ x ∂D.V.law, ∑' z, s z x ≤
            ENNReal.ofReal (B * √D.F.U) * ∑' z, 𝓜.indicator (D.nearCost ρ B x) z) ∧
        (∃ r : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞, (∀ z, Measurable (r z)) ∧
          (∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.energy k (C.restrict x) z) ≤
            ENNReal.ofReal (B * D.energy k x z) + r z x) ∧
          ∀ᵐ x ∂D.V.law, ∑' z, r z x ≤
            ENNReal.ofReal (B * √D.F.U) * ∑' z, 𝓜.indicator (D.nearEnergy ρ B x) z) ∧
        ∀ᵐ x ∂D.V.law, ENNReal.ofReal ((D.value x - C.value (C.restrict x)) ^ 2) ≤
          ENNReal.ofReal (B * √D.F.U) * ((∑' z, D.nearEnergy ρ B x z) *
            ∑' z, 𝓜.indicator (D.nearCost ρ B x) z)

end HDHC
