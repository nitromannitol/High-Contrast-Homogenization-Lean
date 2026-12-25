module

public import HDHC.Defs.Cell.RefinedNodes
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Proposition 4.1(i)-(ii) with the weights of the cells

Class `𝔑₄`, Part C.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- **Proposition 4.1(i)-(ii)** in the form used later. The weight `H` is any measurable function
of the field in the cell at the origin; the weight of the cell `C_z` is its value at the translated
field `translateCoeff z a`. The maps `net ν` and the networks with nodes `T ν` are functions of the
field in the cell, the same in every translated cell, and their constants are `c H^c`. The depth of
the nodes is deterministic. On every cell with (2.1) for the weight `H` the claims of
`RefinedNetworks.Stmt` hold, and the diagonal entries have a bound `r` that does not depend on the
field. (`r` depends on the mesh and the levels; no constant depends on it.) -/
def CellNetworks.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ a₀ b : ℕ, IsNodeScales d γ a₀ b →
    ∃ κ c : ℝ, 1 ≤ κ ∧ 1 ≤ c ∧ ∀ (n : ℕ) (R V : ℝ), b * nodeDepth (√R) ≤ n → 1 ≤ V → V ≤ R →
      ∀ (ι : Type) [Fintype ι] (U : ι → ℝ), (∀ i, 1 ≤ U i ∧ U i < V) →
      ∀ H : CoeffSpace d → ℝ, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] H →
        (∀ a, 1 ≤ H a) →
        ∃ (top : CoeffSpace d → CellMap d n) (net : Option ι → CoeffSpace d → CellMap d n)
          (T : ∀ ν : Option ι, CoeffSpace d →
            RefinedMap d n b (refinedDepth R V (ν.elim V U))),
          Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] top ∧
          (∀ ν, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (net ν)) ∧
          (∀ ν, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (T ν)) ∧
          (V = R → net none = top) ∧
          (∃ r : ℝ, ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
            HasDescendantBound γ (√R) (H (translateCoeff z a)) (unitCell z) a →
              ∀ ν x, net ν (translateCoeff z a) x x ≤ r) ∧
          ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
            IsCellRobinMap a.field z (top (translateCoeff z a)) ∧
            (HasDescendantBound γ (√R) (H (translateCoeff z a)) (unitCell z) a →
              InClass (√R) (c * H (translateCoeff z a) ^ c) (top (translateCoeff z a)) ∧
              (V < R → IsRefinedLevel κ (c * H (translateCoeff z a) ^ c)
                (c * H (translateCoeff z a) ^ c) V R (T none (translateCoeff z a))
                (net none (translateCoeff z a)) (top (translateCoeff z a))) ∧
              ∀ i, IsRefinedLevel κ (c * H (translateCoeff z a) ^ c)
                (c * H (translateCoeff z a) ^ c) (U i) V (T (some i) (translateCoeff z a))
                (net (some i) (translateCoeff z a)) (net none (translateCoeff z a)))

end HDHC
