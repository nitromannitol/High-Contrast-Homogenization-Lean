module

public import HDHC.Defs.Walk.Record
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The projection inequality for adaptive procedures
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC

/-- AC6, (PA). The coordinates of the array are independent. A finite family of procedures, each
with a seed space of its own and a weight `w a`, reads only indices of a finite set `A`. With
`p_i(x) = Σ_a w_a ℙ(a queries i | x)`, `R > 0` and `m = 1 + ⌈log₂ |A|⌉`, `Σ_a w_a 𝔼 |𝔼[F | W_a]|²
≤ 8 (m + 1)² (R 𝔼 F² + 𝔼 [F² Σ_i p_i 1{p_i > R}])`. The index set may be infinite: the proof first
projects `F` on the coordinates in `A`. A procedure may read an index twice; the second reading
gives nothing new. -/
def AdaptiveProjection.Stmt : Prop :=
  ∀ (I J : Type) [Countable I] [Fintype J] (S : I → Type) [∀ i, MeasurableSpace (S i)]
    [∀ i, StandardBorelSpace (S i)] (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q],
    iIndepFun (fun i (x : ∀ i, S i) => x i) Q →
    ∀ (Ξ : J → Type) [∀ a, MeasurableSpace (Ξ a)] (ν : ∀ a, Measure (Ξ a))
      [∀ a, IsProbabilityMeasure (ν a)] (P : ∀ a, Procedure (Ξ a) S) (w : J → ℝ≥0) (A : Finset I),
      A.Nonempty → (∀ a, (P a).StopsAE (ν a) Q) →
      (∀ a, ∀ᵐ x ∂(ν a).prod Q, ((P a).recordMap x).queried ⊆ A) →
      ∀ F : (∀ i, S i) → ℝ, Measurable F → MemLp F 2 Q → ∫ x, F x ∂Q = 0 → ∀ R : ℝ≥0, 0 < R →
        let p : I → (∀ i, S i) → ℝ≥0∞ := fun i x =>
          ∑ a, w a * ν a {ξ | i ∈ ((P a).record ξ x).queried}
        let m := 1 + Nat.clog 2 A.card
        ∑ a, w a * ∫⁻ x, ENNReal.ofReal (((ν a).prod Q)[fun x => F x.2 |
            MeasurableSpace.comap (P a).recordMap inferInstance] x ^ 2) ∂(ν a).prod Q ≤
          8 * (m + 1) ^ 2 * (R * ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂Q +
            ∫⁻ x, ENNReal.ofReal (F x ^ 2) *
              ∑ i ∈ A, {x | (R : ℝ≥0∞) < p i x}.indicator (p i) x ∂Q)

end HDHC
