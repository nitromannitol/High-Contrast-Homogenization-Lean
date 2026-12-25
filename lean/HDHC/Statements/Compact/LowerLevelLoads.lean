module

public import HDHC.Defs.Compact.Patches

/-!
# Loads corrected at a lower level
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- C3a. `Λ_Z` is reached from `Λ_U` by `N` reductions. The family `𝖸` of the lower level comes
first; then the numbers `N`, `A`, `a`, the upper level, the time `t ≥ (2K)^{-A} U S_Z²` and the mass
are arbitrary, and only the variables `Z_k` and their loss profile depend on them. The losses are in
`U`. The variable `Z_k` depends on the cells at distance at most `r₀` from the support of the
correction of the patch `k`; the mass is the reason for `r₀`. -/
def LowerLevelLoads.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∃ (G : ℝ) (prof : WalkConst → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (r₀ : WalkConst → ℕ), 0 ≤ G ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ W : Level d n S, IsLevel V c W →
      let L := W.L β e E K
      let h := m₀ + d + 1
      ∃ Y : LoadFamily d n S, IsLoadFamily V.law W.net L ((2 * K) ^ G) h Y ∧
        ∀ (s : WalkConst) (N : ℕ) (A a : ℝ) (F : Level d n S)
          (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ), 0 ≤ A → 0 ≤ a →
          IsMassLevel 𝔟 s K c V F m κ₀ → IsChainBelow V 𝔟.compare c N F W →
          (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t → 0 < t →
          ∃ Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞, IsTameFamily V.law (prof s N A a) K F.U Z ∧
            (∀ k, ∀ x x' : Sample d S, (∀ z' ∈ patchCells L ((2 * K) ^ G) k,
              ∀ z ∈ latticeBox (r₀ s) z', x z = x' z) → Z k x = Z k x') ∧
            HasLoadBound V.law W.form L h Y Z fun x => massCost V F (m x) t a x

end HDHC
