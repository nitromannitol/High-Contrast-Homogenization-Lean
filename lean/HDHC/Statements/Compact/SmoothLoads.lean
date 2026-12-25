module

public import HDHC.Defs.Compact.Patches

/-!
# One random bound for all smooth loads
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- C2, (7.4). The exponent `G` of the support factor comes before the loss profile of the `Z_k`.
The variable `Z_k` depends only on the cells of the support of the correction of the patch `k`. -/
def SmoothLoads.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∃ (G : ℝ) (prof : ℝ → ℝ → ℝ), 0 ≤ G ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      let L := F.L β e E K
      let h := m₀ + d + 1
      ∃ (Y : LoadFamily d n S) (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞),
        IsLoadFamily V.law F.net L ((2 * K) ^ G) h Y ∧ IsTameFamily V.law prof K F.U Z ∧
        (∀ k, ∀ x x' : Sample d S, (∀ z ∈ patchCells L ((2 * K) ^ G) k, x z = x' z) →
          Z k x = Z k x') ∧
        HasLoadBound V.law F.form L h Y Z
          fun x b y j => loadCost F x (F.U * F.radius β e E K ^ 2)⁻¹ b y j

end HDHC
