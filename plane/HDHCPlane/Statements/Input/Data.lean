import HDHC.Defs.Assumptions
import HDHCPlane.Defs.Data

/-!
# Proposition `p:data`: the normalized data

Everything after this statement uses only `IsHomLaw`.

Inputs: Input, UnitsGood, HomogenizedMatrix, CorrectorEnergy, StreamFunction, GoodSymmetry,
ScaleMoments, RescaledLaw, TransposedLaw.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S14, `p:data`. Let `𝐚` be the field `t (𝐚₀ - H)`, where `𝐚₀` has the law `P` with (P1)-(P3). (In
the text `t = c` and `H = H₀ + c⁻¹ k̄`.) For a suitable `t > 0` and skew `H`, depending on the law
only, the laws of `𝐚` and of `𝐚ᵀ` have the data (D1)-(D8) with `Λ = C₁ Π^{3/2}`, with the same `s̄`,
and with the same `Ω₀`, `𝒳(n)`, `H_n` as functions of the sample. The constants `c = (γ, κ, m, C)`
and `C₁` depend on `γ`; the constants `M` of the moments on `γ` and `K`.

That `Θ_L` is that of the original law, (D2), is `RescaledLaw.proof`. -/
def Data.Stmt : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∃ (c : Consts) (C₁ : ℝ), c.IsValid ∧ c.γ = γ ∧ 1 ≤ C₁ ∧
    ∀ K : ℝ, 1 < K → ∃ M : ℝ≥0∞ → ℝ,
      ∀ (P : Measure (CoeffSpace 2)) (E₀ : BlockMat 2) (Ψ : ℝ → ℝ) (S : CoeffSpace 2 → ℝ),
        SatisfiesP123 P E₀ γ K Ψ S →
          ∃ (t : ℝ) (ht : 0 < t) (H : Mat 2) (hH : IsSkewMat H) (D D' : HomData),
            IsHomLaw c M (C₁ * referenceContrast E₀ ^ (3 / 2 : ℝ))
              (P.map (rescaleCoeff t ht H hH)) D ∧
            IsHomLaw c M (C₁ * referenceContrast E₀ ^ (3 / 2 : ℝ))
              ((P.map (rescaleCoeff t ht H hH)).map transposeCoeff) D' ∧
            D'.sbar = D.sbar ∧ (∀ a, transposeCoeff a ∈ D'.Ω ↔ a ∈ D.Ω) ∧
            (∀ a, D'.X (transposeCoeff a) = D.X a) ∧ ∀ a, D'.H (transposeCoeff a) = D.H a

end HDHC.Plane
