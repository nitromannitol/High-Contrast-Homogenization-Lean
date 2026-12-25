module

public import HDHC.Defs.Exterior.Class

/-!
# Proposition 2.3 for a level above a power of 2K

The case of large levels.
-/

@[expose] public section

namespace HDHC

/-- E32b for `V ≥ (2K)^{C₀}`: if (9.3) holds for the class `𝒩`, and the level `F` and its reductions
at the lower powers of two are in `𝒩`, then `𝔼 M_{V,L} ≤ (1 + (2K)^C V / L) G_V` for every `L`. The
pair on the cube is the trial of E27 with the corrections of E26, E28-E30. The kernel order `m` of
(9.3) and the order `m₀` of the closed proposition are independent; the larger one is used. -/
def LargeLevels.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ m : ℕ) (𝒩 : LevelClass d) (c : ℝ), 4 ≤ d →
    2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ → HasVarianceBound d 𝔟 E₀ 𝒩 m → 1 ≤ c →
    ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → HasChildren 𝔟 𝒩 c V K F →
      (2 * K) ^ C₀ ≤ F.U → HasCubeBound ((2 * K) ^ C) 1 V F

end HDHC
