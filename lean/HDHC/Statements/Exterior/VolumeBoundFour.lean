module

public import HDHC.Defs.Exterior.Class

/-!
# The bound (9.3) for d = 4 and two large eigenvalues
-/

@[expose] public section

namespace HDHC

/-- E24b: for `d = 4` the bound (9.3) holds for the levels with `m_U^{(2)} ≥ U^κ`. -/
def VolumeBoundFour.Stmt : Prop :=
  ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 2000 ≤ 𝔟.compare →
    IsThreshold 4 𝔟 E₀ → 2 ≤ m₀ → CompactBound 4 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    HasVarianceBound 4 𝔟 E₀ (LevelClass.wide 4) (m₀ + 6)

end HDHC
