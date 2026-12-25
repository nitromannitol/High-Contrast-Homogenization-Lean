module

public import HDHC.Defs.Cell.RefinedNodes
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Proposition 4.1(i)-(ii): networks with interior nodes
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- **Proposition 4.1(i)-(ii)** for the cell at the origin. Fix the mesh `ε ≤ h_{k(√R)}`, a level
`V ≤ R` and finitely many levels `U_i < V`. There are functions of the field in the cell, for every
integer `e`: `top` gives the Robin map of every cell, for the translated field, `net none e` is
`Λ_V`, `net (some i) e` is `Λ_{U_i}`, and `T` are their networks with nodes. If the field has the
bound (2.1) with a number `H` and `2^e ≥ c H^c`, then
* `Λ_V` compares with the Robin map `Λ_R` and `Λ_{U_i}` with `Λ_V`, as in (4.3) with the constant
  `κ`;
* both are in the class with the constant `2^e`, with (4.4) with the constant `8 · 2^e`. The nodes
  have depth at most `k(√V)` if `V < R`, and `k(√U_i)` if `V = R`; this number is deterministic. If
  `V = R`, then `Λ_V = Λ_R`, and nothing is claimed for `T none`. -/
def RefinedNetworks.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ a₀ b : ℕ, IsNodeScales d γ a₀ b →
    ∃ κ c : ℝ, 1 ≤ κ ∧ 1 ≤ c ∧ ∀ (n : ℕ) (R V : ℝ), b * nodeDepth (√R) ≤ n → 1 ≤ V → V ≤ R →
      ∀ (ι : Type) [Fintype ι] (U : ι → ℝ), (∀ i, 1 ≤ U i ∧ U i < V) →
        ∃ (top : CoeffSpace d → CellMap d n) (net : Option ι → ℕ → CoeffSpace d → CellMap d n)
          (T : ∀ ν : Option ι, ℕ → CoeffSpace d →
            RefinedMap d n b (refinedDepth R V (ν.elim V U))),
          Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] top ∧
          (∀ ν e, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (net ν e)) ∧
          (∀ ν e, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (T ν e)) ∧
          (∀ (z : Fin d → ℤ) (a : CoeffSpace d),
            IsCellRobinMap a.field z (top (translateCoeff z a))) ∧
          (V = R → ∀ e, net none e = top) ∧
          ∀ (H : ℝ) (e : ℕ) (a : CoeffSpace d), 1 ≤ H → c * H ^ c ≤ 2 ^ e →
            HasDescendantBound γ (√R) H (unitCell 0) a →
              InClass (√R) (2 ^ e) (top a) ∧
              (V < R → IsRefinedLevel κ (2 ^ e) (8 * 2 ^ e) V R (T none e a) (net none e a)
                (top a)) ∧
              ∀ i, IsRefinedLevel κ (2 ^ e) (8 * 2 ^ e) (U i) V (T (some i) e a) (net (some i) e a)
                (net none e a)

end HDHC
