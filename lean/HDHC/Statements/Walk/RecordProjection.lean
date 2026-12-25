module

public import HDHC.Defs.Walk.Record
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Projections on records, integrated, with good events

Node PROJ.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-- PROJ. For every `b` in a countable set there is a procedure with record `W_b`, a weight `m_b ≥
0`, a good event `T_b` and a finite random set `D_b`, all functions of the record, and a kernel
`κ_b` that produces a second array `X'` whose joint law with the record is a product, as in
`Redraw`. The change estimate is assumed only if both arrays are in `good` and `T_b` holds. The last
term of (a) collects the exceptional events. If there are none, the factor 2 can be omitted (second
clause). Clause three is (b), the form; there the conditional expectation given the array is the
integral over the seed, which is independent of the array. No geometry of the index sets is used.
`RecordLocality` gives the measurability of the record, `Redraw` the kernel. -/
def RecordProjection.Stmt : Prop :=
  ∀ (I J Ξ 𝓑 : Type) [Countable I] [Countable J] [Countable 𝓑] [MeasurableSpace Ξ] (S : I → Type)
    [∀ i, MeasurableSpace (S i)] [∀ i, StandardBorelSpace (S i)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q]
    (P : 𝓑 → Procedure Ξ S) (κ : 𝓑 → Kernel (Ξ × ∀ i, S i) (∀ i, S i)),
    (∀ b, Measurable (P b).recordMap) → (∀ b, IsMarkovKernel (κ b)) →
    (∀ b, (((ν.prod Q) ⊗ₘ κ b).map fun r => ((P b).recordMap r.1, r.2)) =
      ((ν.prod Q).map (P b).recordMap).prod Q) →
    ∀ (m : 𝓑 → Record Ξ S → ℝ≥0∞) (T : 𝓑 → Set (Record Ξ S)) (D : 𝓑 → Record Ξ S → Finset J),
    (∀ b, Measurable (m b)) → (∀ b, MeasurableSet (T b)) →
    (∀ b j, MeasurableSet {w | j ∈ D b w}) →
    ∀ F : (∀ i, S i) → ℝ, Measurable F → MemLp F 2 Q →
    ∀ (good : Set (∀ i, S i)) (G₁ G₂ : J → (∀ i, S i) → ℝ≥0∞) (lam g₂ : ℝ≥0∞),
    MeasurableSet good → (∀ j, Measurable (G₁ j)) → (∀ j, Measurable (G₂ j)) →
    (∀ j, ∫⁻ x, G₂ j x ∂Q ≤ g₂) →
    (∀ b, ∀ᵐ r ∂((ν.prod Q) ⊗ₘ κ b),
      r.1.2 ∈ good → r.2 ∈ good → (P b).recordMap r.1 ∈ T b →
        ENNReal.ofReal ((F r.1.2 - F r.2) ^ 2) ≤
          lam * (∑ j ∈ D b ((P b).recordMap r.1), G₁ j r.1.2) *
            ∑ j ∈ D b ((P b).recordMap r.1), G₂ j r.2) →
    let proj : ℝ≥0∞ := ∑' b, ∫⁻ p, m b ((P b).recordMap p) * ENNReal.ofReal
      ((ν.prod Q)[fun p => F p.2 - ∫ x, F x ∂Q |
        MeasurableSpace.comap (P b).recordMap inferInstance] p ^ 2) ∂ν.prod Q
    let main : ℝ≥0∞ := ∫⁻ p, good.indicator 1 p.2 * ∑' b, (T b).indicator 1 ((P b).recordMap p) *
      m b ((P b).recordMap p) * (D b ((P b).recordMap p)).card *
        ∑ j ∈ D b ((P b).recordMap p), G₁ j p.2 ∂ν.prod Q
    let bad : ℝ≥0∞ := ∑' b, ∫⁻ r,
      {r | ¬ (r.1.2 ∈ good ∧ r.2 ∈ good ∧ (P b).recordMap r.1 ∈ T b)}.indicator
        (fun r => m b ((P b).recordMap r.1) * ENNReal.ofReal ((F r.1.2 - F r.2) ^ 2)) r
          ∂((ν.prod Q) ⊗ₘ κ b)
    proj ≤ 2 * lam * g₂ * main + 2 * bad ∧
    (good = Set.univ → (∀ b, T b = Set.univ) → proj ≤ lam * g₂ * main) ∧
    ∀ N g₁ : ℝ≥0∞, (∀ b, ∀ w ∈ T b, ((D b w).card : ℝ≥0∞) ≤ N) →
      (∀ x ∈ good, ∀ j, ∑' b,
        ∫⁻ ξ, {w | w ∈ T b ∧ j ∈ D b w}.indicator (m b) ((P b).record ξ x) ∂ν ≤
        N) →
      ∫⁻ x, good.indicator (fun x => ∑' j, G₁ j x) x ∂Q ≤ g₁ →
      proj ≤ 2 * lam * N ^ 2 * g₁ * g₂ + 2 * bad

end HDHC
