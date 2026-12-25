module

public import HDHC.Defs.Compact.Level

/-!
# The ratio of the determinants of two levels
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- AC20b, for every `d ≥ 3`: `det A_Z / det A_U ≤ (2K)^C (‖M_Z‖ / ‖M_U‖)^{1/2}` on a chain. All
ordered eigenvalues are compared by `M_Z ≤ C_K M_U`, except the largest pair, which is kept. -/
def DeterminantRatio.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (N : ℕ) (c : ℝ), 3 ≤ d → 2000 ≤ 𝔟.compare → 1 ≤ c →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S, IsLevel V c F →
      IsChainBelow V 𝔟.compare c N F G →
      G.A.det / F.A.det ≤ (2 * K) ^ C * √(opNorm G.M / opNorm F.M)

end HDHC
