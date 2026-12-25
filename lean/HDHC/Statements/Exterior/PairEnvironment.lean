module

public import HDHC.Defs.Exterior.NodalClass

/-!
# The mass of Proposition 9.1 is admissible

Nodes (5.3), D5.5, setup of Part C; setup of Section 10.
-/

@[expose] public section

namespace HDHC

/-- A level `F` and a reduction `G` of it at the level one: the mass with all assignments
`{𝖠_C, D_C}`, `D_C = Λ_1 / √U`, makes `F` an environment with an admissible mass. The proof is that
of `LevelEnvironment`; the companion `D_C` comes from `LevelOneCompanion`, whose constant `κ` is
here `𝔟.compare`. -/
def PairEnvironment.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c c₁ : ℝ), 1 ≤ d → 2000 ≤ 𝔟.compare → 1 ≤ c → 1 ≤ c₁ →
    ∃ s : WalkConst,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S, IsLevel V c F → IsLevel V c₁ G →
      G.U = 1 → IsReduction V 𝔟.compare G F →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ), IsPairLevel 𝔟 s K c c₁ V F G m κ₀

end HDHC
