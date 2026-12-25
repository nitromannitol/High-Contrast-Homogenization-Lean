module

public import HDHC.Defs.Compact.Minimum
public import HDHC.Defs.Exterior.Class

/-!
# The surface estimate for the large levels in three dimensions

Case 2.
-/

@[expose] public section

namespace HDHC

/-- AC16 for `V ≥ (2K)^{C₀}`: from the closed proposition at `β = 1/2 + ε/3`, `e = 1/2`,
`𝔼 M_{V,L} ≤ (1 + (2K)^C V^{1+ε} / L) G_V` for every `L ≥ 1`, for every level with children. -/
def LargeLevelsThree.Stmt : Prop :=
  ∀ (ε : ℝ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ) (c : ℝ), 0 < ε → ε ≤ 1 →
    2000 ≤ 𝔟.compare → IsThreshold 3 𝔟 E₀ → 2 ≤ m₀ →
    CompactBound 3 𝔟 E₀ (1 / 2 + ε / 3) (1 / 2) m₀ → 1 ≤ c → ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all 3) c V K F → (2 * K) ^ C₀ ≤ F.U →
      HasCubeBound ((2 * K) ^ C) (1 + ε) V F

end HDHC
