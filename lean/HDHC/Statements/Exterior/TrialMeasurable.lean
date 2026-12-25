module

public import HDHC.Defs.Exterior.Trial

/-!
# Measurability of the trial

The pairs of nodes E27 and E30a as functions of the sample; used in the proof of E32b.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace HDHC

/-- The correction of C10 with the closing (b), and a band with a multiplier, are measurable
functions of the sample at each terminal, for all measurable voltages `u₁`, `u₂`. No property of the
law is used: the fields are finite sums near each point, and the means are integrals with a
parameter. -/
def TrialMeasurable.Stmt : Prop :=
  ∀ (d n m : ℕ) (S : Type) [MeasurableSpace S] (F : Level d n S) (ρ χ θ : Vec d → ℝ)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), 1 ≤ d → IsBump ρ → IsBump χ →
    ContDiff ℝ ∞ θ → HasCompactSupport θ → (∀ x y, Measurable fun s => F.net s x y) →
    (∀ y, Measurable fun x => u₁ x y) → (∀ y, Measurable fun x => u₂ x y) →
    (∀ (L : Fin (m + 1) → Mat d) (K' : Fin m → Bool → Mat d), (∀ i, (L i).PosDef) →
      let X := minCut F ρ χ θ b u₁ u₂ L K'
      (∀ y, Measurable fun x => (X x).voltage (X x).meanPot y) ∧
      ∀ z a, Measurable fun x => (X x).current z a) ∧
    ∀ (A K' : Mat d) (l : ℝ), A.PosDef → 0 < l →
      (∀ y : Contact d n, Measurable fun x => bandVolt θ (minBandPot χ A l b u₁ u₂ x) y) ∧
      ∀ (z : Fin d → ℤ) (a : Terminal d n),
        Measurable fun x => bandCurrent θ (minBandTensor F ρ χ A l K' b u₁ u₂ x) z a

end HDHC
