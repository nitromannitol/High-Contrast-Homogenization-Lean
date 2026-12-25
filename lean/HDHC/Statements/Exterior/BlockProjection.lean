module

public import HDHC.Defs.Exterior.Blocks
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Projection on one block with others given
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- E48 at a fixed phase, without constants. `Y` is a square integrable function of the record. Then
`P_* ≤ √B_* ‖Y‖ + √P_* ‖G - 𝔼[Y | X]‖`, for every set `D` of blocks. The seed is independent of the
array, so `𝔼[Y | X]` is the integral over the seed. The proof uses that the parts `f_j` are
orthogonal, and that the `g_j` are: by `RecordCondIndep` the blocks are independent under the
conditional law given the record, so they stay independent if in addition `X_D` is given. -/
def BlockProjection.Stmt : Prop :=
  ∀ (I J Ξ : Type) [Countable I] [Fintype J] [DecidableEq J] [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] (S : I → Type) [∀ i, MeasurableSpace (S i)]
    [∀ i, StandardBorelSpace (S i)] (near : I → I → Prop) (b : I → J)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q],
    IsBlockLaw near b Q → ∀ P : Procedure Ξ S, P.StopsAE ν Q →
    ∀ G : (∀ i, S i) → ℝ, Measurable G → MemLp G 2 Q →
    ∀ Y : Record Ξ S → ℝ, Measurable Y → MemLp (fun p => Y (P.recordMap p)) 2 (ν.prod Q) →
    ∀ D : Finset J,
      blockSum b Q D G ≤
        recordSum b Q ν P D G ^ (1 / 2 : ℝ) *
            (∫⁻ p, ENNReal.ofReal (Y (P.recordMap p) ^ 2) ∂ν.prod Q) ^ (1 / 2 : ℝ) +
          blockSum b Q D G ^ (1 / 2 : ℝ) *
            (∫⁻ x, ENNReal.ofReal ((G x - ∫ ξ, Y (P.record ξ x) ∂ν) ^ 2) ∂Q) ^ (1 / 2 : ℝ)

end HDHC
