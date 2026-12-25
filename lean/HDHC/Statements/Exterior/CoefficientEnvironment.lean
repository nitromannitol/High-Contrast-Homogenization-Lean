module

public import HDHC.Defs.Compact.Level
public import HDHC.Defs.Cube.Surface

/-!
# The environment of a law of coefficient fields
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

/-- The common part of `SurfaceLevels` and `SurfaceLevelsFour`. For a law with (P1)-(P3) there is a
weight `H ≥ 1`, a measurable function of the field in the unit cell at the origin, such that for
almost every normalized field the bound (2.1) with `R = 4Π` holds in every cell `z` with the value
of `H` at the translated field. If the data of a cell contain `H`, the image of the law is a cell
environment. Its moments depend on `d` and `γ` only; the number `κ` of the comparison does not
occur in the claim. `H` is `max 1` of the finite part of `normalizedWeight`. -/
def CoefficientEnvironment.Stmt : Prop :=
  ∀ (d : ℕ) (γ : ℝ), 1 ≤ d → 0 ≤ γ → γ < 1 → ∃ mom : ℝ → ℝ,
    ∀ (K : ℝ) (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (Sc : CoeffSpace d → ℝ),
      1 < K → SatisfiesP123 P E₀ γ K Ψ Sc →
      ∀ (H₀ : Mat d) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀),
        ∃ H : CoeffSpace d → ℝ,
          Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] H ∧ (∀ a, 1 ≤ H a) ∧
          (∀ᵐ a ∂normalizedLaw P E₀ H₀ hH₀ ht, ∀ z : Fin d → ℤ,
            HasDescendantBound γ (√(4 * referenceContrast E₀)) (H (translateCoeff z a))
              (unitCell z) a) ∧
          ∀ (S : Type) [MeasurableSpace S] (data : CoeffSpace d → S) (weight : S → ℝ),
            Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] data → Measurable weight →
            (∀ a, weight (data a) = H a) → ∀ κ : ℝ,
              IsCellEnv ⟨mom, κ⟩ K
                ⟨(normalizedLaw P E₀ H₀ hH₀ ht).map fun a z => data (translateCoeff z a), weight⟩

end HDHC
