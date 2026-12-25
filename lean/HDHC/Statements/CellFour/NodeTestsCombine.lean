module

public import HDHC.Defs.Cell.RefinedTests

/-!
# The conditions (4.5) are closed under combinations
-/

@[expose] public section

namespace HDHC

/-- Finitely many admissible tests at one level, with voltages `w`, are combined with coefficients
`s_i ≥ 0` into one: concatenate `√s_i f_i` and `√s_i w_i`, sorted into the centered part and the
part that vanishes on the nodes, take the gradient with the blocks `√s_i G_i(x, a_i / √s_i)`, the
multipliers of all tests, and `δ² = Σ s_i δ_i²`. All terms of the conditions (4.5a) and (4.5b) add.
-/
def NodeTestsCombine.Stmt : Prop :=
  ∀ (d n b N k : ℕ) (κ B : ℝ), 0 ≤ κ → ∀ (ι : Type) [Fintype ι] (mc mh : ι → ℕ)
    (D : ∀ i, NodeTest d n b N (mc i) (mh i))
    (w : ∀ i, RefinedVertex d n b N → Volt (mc i)) (s : ι → ℝ),
    (∀ i, (D i).IsAdmissible κ k) → (∀ i, areaMean (onTerminals (w i)) = 0) → (∀ i, 0 ≤ s i) →
      ∃ (mc' mh' : ℕ) (E : NodeTest d n b N mc' mh') (v : RefinedVertex d n b N → Volt mc'),
        E.IsAdmissible κ k ∧ areaMean (onTerminals v) = 0 ∧
        E.defect B = ∑ i, s i * (D i).defect B ∧
        (∀ T : RefinedMap d n b N, E.load B v T = ∑ i, s i * (D i).load B (w i) T) ∧
        (∀ (t : ℝ) (T : RefinedMap d n b N),
          E.parentLoad t v T = ∑ i, s i * (D i).parentLoad t (w i) T) ∧
        ∀ (C₀ t : ℝ) (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ),
          parentBias C₀ t P Mm E v = ∑ i, s i * parentBias C₀ t P Mm (D i) (w i)

end HDHC
