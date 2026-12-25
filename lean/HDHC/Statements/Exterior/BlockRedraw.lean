module

public import HDHC.Defs.Exterior.Blocks
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The redraw of one block
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HDHC

/-- E49 at a fixed phase, without constants. The index `i` is near a query of its own block with
probability at most `ρ h_i(x)`, and `h_i` depends on this block only. The function `F` changes by at
most `L Σ_{i ∈ s} √(a_i(x) β_i(x'))` if two arrays of a set of full measure differ only on the
finite set `s` in one block. All indices near a query are in the union of finitely many sets `E e`.
Then `B_* ≤ 2 L ρ Σ_e √(A_e B_e) + 𝔼 |G - F|²`, where `A_e = Σ 𝔼 h_i a_i` and `B_e = Σ 𝔼 h_i f_j²
𝔼[β_i | X_D]`, `j` the block of `i`, sums over `i ∈ E e` in blocks outside `D`.

In the paper the powers of the weights are truncated in the proof; here they are part of `h`, `a`
and `β`, so that no truncation is needed at this place. The proof uses `RedrawBlocks`, where the
new block is independent of the record and of all other blocks, so also of `X_D`, and fresh copies
of the blocks outside `D` other than `j`. -/
def BlockRedraw.Stmt : Prop :=
  ∀ (I J Ξ ι : Type) [Countable I] [Fintype J] [DecidableEq J] [Fintype ι] [MeasurableSpace Ξ]
    [StandardBorelSpace Ξ] (S : I → Type) [∀ i, MeasurableSpace (S i)]
    [∀ i, StandardBorelSpace (S i)] (near : I → I → Prop) (b : I → J)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q],
    IsBlockLaw near b Q → (∀ i', {i | near i i'}.Finite) →
    ∀ P : Procedure Ξ S, P.StopsAE ν Q →
    ∀ G F : (∀ i, S i) → ℝ, Measurable G → MemLp G 2 Q → Measurable F → MemLp F 2 Q →
    ∀ (h a β : I → (∀ i, S i) → ℝ≥0∞) (ρ L : ℝ≥0) (E : ι → Set I) (good : Set (∀ i, S i)),
    (∀ i, Measurable (h i)) → (∀ i, Measurable (a i)) → (∀ i, Measurable (β i)) →
    (∀ i x x', (∀ i', b i' = b i → x i' = x' i') → h i x = h i x') →
    (∀ i, ∀ᵐ x ∂Q,
      ν {ξ | ∃ i' ∈ (P.record ξ x).queried, b i' = b i ∧ near i i'} ≤ ρ * h i x) →
    (∀ᵐ p ∂ν.prod Q, ∀ i, ∀ i' ∈ (P.recordMap p).queried, b i' = b i → near i i' →
      ∃ e, i ∈ E e) →
    (∀ᵐ x ∂Q, x ∈ good) →
    (∀ x ∈ good, ∀ x' ∈ good, ∀ (j : J) (s : Finset I), (∀ i ∈ s, b i = j) →
      (∀ i ∉ s, x i = x' i) →
        ENNReal.ofReal |F x - F x'| ≤ L * ∑ i ∈ s, (a i x * β i x') ^ (1 / 2 : ℝ)) →
    ∀ D : Finset J,
      recordSum b Q ν P D G ≤
        2 * L * ρ * ∑ e, (∑' i : {i // i ∈ E e ∧ b i ∉ D}, ∫⁻ x, h i x * a i x ∂Q) ^ (1 / 2 : ℝ) *
            (∑' i : {i // i ∈ E e ∧ b i ∉ D}, ∫⁻ x, h i x *
              ENNReal.ofReal (blockPart b Q D G (b i) x ^ 2) *
                ∫⁻ x', β i (mergeBlocks b D x x') ∂Q ∂Q) ^ (1 / 2 : ℝ) +
          ∫⁻ x, ENNReal.ofReal ((G x - F x) ^ 2) ∂Q

end HDHC
