module

public import HDHC.Defs.Compact.Level

/-!
# Every level is an environment with an admissible mass
-/

@[expose] public section

namespace HDHC

/-- For a network in the class `𝔑(U; c)` there are a mass and a rate bound with which it is an
environment with an admissible mass. The structure constants `s` depend on `d`, `c` and the moments
of the weights only. So all statements for a `WalkEnv` apply to a `Level`. The bounds (4.2) come
from `ClassCellBounds.Stmt`, the mass from (5.4) with the actual map as the only plate map. The
hypotheses are the fields of `IsLevel` without the mean matrices `T`, `Km`: these matrices are
constructed with this statement, `StartSolutions` and `MeanPrice` (`exists_isLevel`). -/
def LevelEnvironment.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c : ℝ), 1 ≤ d → 1 ≤ c → ∃ s : WalkConst,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, 1 ≤ F.U →
      (∀ a b, Measurable fun s => F.net s a b) →
      (∀ᵐ x ∂V.law, ∀ z, InClass (√F.U) (c * V.weight (x z) ^ c) (F.net (x z))) →
      (∃ κ : ℝ, ∀ᵐ x ∂V.law, ∀ z a, F.net (x z) a a ≤ κ) →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
        (F.walkEnv V m κ₀).IsEnvironment s K F.U ∧ (F.walkEnv V m κ₀).HasAdmissibleMass s F.U

end HDHC
