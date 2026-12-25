module

public import HDHC.Defs.Cube.Surface

/-!
# The contrast bound from the surface estimate

Nodes T1.1 from P2.3 and T1.1-ξ.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- If the surface estimate holds in dimension `d` with the exponent `ξ ≥ 1`, then
`Θ_L - 1 ≤ C Π^ξ / L` for all odd `L`, with `C ≤ (2K)^{C₀}`. The proof takes `V = min(R, L^{1/ξ})`.
The bound on `L_σ` follows by `LengthBound.Stmt`. -/
def SurfaceToContrast.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 0 ≤ γ → γ < 1 → 1 ≤ ξ → SurfaceEstimate d γ ξ →
    ∃ C₀ : ℝ, ∀ K : ℝ, 1 < K →
      ∃ C : ℝ, 0 < C ∧ C ≤ (2 * K) ^ C₀ ∧
        ∀ (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (S : CoeffSpace d → ℝ),
          SatisfiesP123 P E₀ γ K Ψ S →
            ∀ L : ℕ, Odd L → sampleContrast P L - 1 ≤ C * referenceContrast E₀ ^ ξ / L

end HDHC
