module

public import HDHC.Defs.Compact.Patches

/-!
# The good event
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C3b: for one-tame variables `Z_k` the event that a patch near the ball of radius `(2KT)^M` about
`y₀` has a large `Z_k`, or that a cell near the support of its correction has a large weight, has a
small probability. `T ≥ U` is the parameter of the losses, `r₀` the fixed enlargement and `w` the
exponent of the probability. -/
def GoodPatches.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ), 3 ≤ d → IsThreshold d 𝔟 E₀ → IsShape β e →
    ∀ (c E G : ℝ) (prof : ℝ → ℝ → ℝ) (M δ a w : ℝ) (r₀ : ℕ), 1 ≤ c → E₀ e c ≤ E → 0 ≤ G →
      0 < M → 0 < δ → 0 < a → 0 < w → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞) (T : ℝ) (y₀ : Vec d), F.U ≤ T →
        IsTameFamily V.law prof K T Z →
        let L := F.L β e E K
        V.law {x | ∃ k, (patch L k ∩ ellipsoid y₀ ((2 * K * T) ^ M • 1)).Nonempty ∧
          (lossFactor K T C δ < Z k x ∨ ∃ z' ∈ patchCells L ((2 * K) ^ G) k,
            ∃ z ∈ latticeBox r₀ z', lossFactor K T C δ < ENNReal.ofReal (V.weight (x z)) ^ a)} ≤
          ENNReal.ofReal ((2 * K) ^ C * T ^ (-w))

end HDHC
