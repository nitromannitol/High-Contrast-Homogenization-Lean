module

public import HDHC.Defs.Compact.Fields

/-!
# Regularity of the two fields
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- The deterministic part of C4: for any voltage the potential is locally Lipschitz and its
gradient locally integrable; for any currents `J` is smooth; and `div J = 0` if the currents form a
current field. These are the hypotheses of `MeanPotential` on `Φ` and `J`. -/
def FieldRegularity.Stmt : Prop :=
  ∀ (d n : ℕ) (ρ : Vec d → ℝ), 1 ≤ d → IsBump ρ →
    (∀ (a : Vec d) (v : Contact d n → ℝ), LocallyLipschitz (potential a v) ∧
      LocallyIntegrable (gradField a v)) ∧
    ∀ (c : Vec d) (H : (Fin d → ℤ) → Terminal d n → ℝ), ContDiff ℝ ∞ (fluxField ρ c H) ∧
      (IsCurrentField H → ∀ θ : Vec d → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        ∫ y, fderiv ℝ θ y (fluxField ρ c H y) = 0)

end HDHC
