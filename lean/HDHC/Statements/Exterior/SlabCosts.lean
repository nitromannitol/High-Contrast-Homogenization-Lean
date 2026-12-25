module

public import HDHC.Defs.Exterior.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The four costs
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- E50, (11.12), for a good cut: the sums `A_E` and `B_E` of `BlockRedraw` over the near and the
far set, with the powers `w` of the weights inside, for every function `G` bounded by `U^{3α}` and
every set `D₀` of slabs. `A₁ ≲ U^{3α}`, `A₂ ≲ U^{-1/10+3α}`, `B₁ ≲ U^{-1/50} P_* + U^{-1/10+7α}`,
`B₂ ≲ U^{7α}`. The phase must be in `[0, b̂)`: then the end slabs do not meet the near set. For a
far phase all near cells are in one end slab and the bound for `B₁` is false. The good cut must
have a larger power `w'` of the maximal weight. Here the powers of the weights are truncated: `h_j
≤ U^δ` off an unlikely event, and `a_j`, `b_j` have polynomial moments at every phase, by the
energy inequality for `u'` and `w'`. Inputs: `TotalCosts`, `FarCosts`, `ThinScales` and
`SlabEnergy` (E41), whose bound is deterministic off an event of negligible probability. -/
def SlabCosts.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' k : ℕ) (w : ℝ), 1 ≤ c → 0 ≤ w →
    ∃ (R₀ : ℕ) (w₀ : ℝ), 0 ≤ w₀ ∧ ∀ (r₀ r₁ : ℕ) (w' B δ : ℝ), 2 ≤ r₀ → R₀ ≤ r₀ → w₀ ≤ w' →
    0 ≤ B → 0 < δ → ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ A ≤ D.F.U → ∀ C : ThinCut D,
        C.r₀ = r₀ → C.r₁ = r₁ → IsCut c k' C → IsGoodCut k w' B δ C →
        0 ≤ C.lam → C.lam < D.spacing →
        ∀ G : C.Input → ℝ, Measurable G → (∀ X, |G X| ≤ D.F.U ^ (3 * Exterior.alp)) →
        ∀ D₀ : Finset (Set.Icc (-(D.planes : ℤ) - 1) D.planes),
          let I : Bool → Type := fun E => {z // z ∈ C.part E ∧ C.slab z ∉ D₀}
          let A' : Bool → ℝ≥0∞ := fun E =>
            ∑' z : I E, ∫⁻ X, C.localWeight k X z.1.1 ^ w * C.costPart k w X z.1.1 ∂C.law
          let B' : Bool → ℝ≥0∞ := fun E =>
            ∑' z : I E, ∫⁻ X, C.localWeight k X z.1.1 ^ w *
              ENNReal.ofReal (blockPart (S := fun _ => S) C.slab C.law D₀ G (C.slab z.1) X ^ 2) *
              ∫⁻ X', C.energyPart k w (mergeBlocks (S := fun _ => S) C.slab D₀ X X') z.1.1 ∂C.law
                ∂C.law
          let loss := lossFactor D.K D.F.U A (4 * δ)
          A' true ≤ loss * ENNReal.ofReal (D.F.U ^ (3 * Exterior.alp)) ∧
          A' false ≤ loss * ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 3 * Exterior.alp)) ∧
          B' true ≤ loss * (ENNReal.ofReal (D.F.U ^ (-(1 / 50) : ℝ)) *
              blockSum (S := fun _ => S) C.slab C.law D₀ G +
            ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 7 * Exterior.alp))) ∧
          B' false ≤ loss * ENNReal.ofReal (D.F.U ^ (7 * Exterior.alp))

end HDHC
