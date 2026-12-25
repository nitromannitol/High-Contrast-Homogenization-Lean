module

public import HDHC.Defs.Cell.RefinedTests

/-!
# Finitely many conditions (4.5) bound the networks
-/

@[expose] public section

namespace HDHC

/-- There is one admissible test with a voltage `w` for each vertex, such that the conditions
(4.5a) and (4.5b) for these data bound the diagonal entries of all networks. (Take `f_c` a
coordinate vector minus its area mean, `f_h = 0`, `w = -2 f_c`, `G = 0`, `δ = 0`.) -/
def NodeTestsBound.Stmt : Prop :=
  ∀ (d n b N : ℕ), 1 ≤ d → ∀ (ι : Type) (C₀ B t : ℝ) (ti : ι → ℝ), 0 ≤ B → 0 ≤ t →
    (∀ i, 0 ≤ ti i) → ∀ (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ),
      ∃ (D : RefinedVertex d n b N → NodeTest d n b N 1 0)
        (w : RefinedVertex d n b N → RefinedVertex d n b N → Volt 1) (M : ℝ),
        (∀ q (κ : ℝ) (k : ℕ), 0 ≤ κ → (D q).IsAdmissible κ k) ∧
        (∀ q, areaMean (onTerminals (w q)) = 0) ∧
        ∀ (T : RefinedMap d n b N) (Tc : ι → RefinedMap d n b N), IsNetwork T →
          (∀ i, IsNetwork (Tc i)) →
          (∀ q, 0 ≤ (D q).load B (w q) T + (parentBias C₀ t P Mm (D q) (w q) + (D q).defect B)) →
          (∀ i q, 0 ≤ (D q).load B (w q) (Tc i) + (D q).parentLoad (ti i) (w q) T +
            (D q).defect B) →
            (∀ q, T q q ≤ M) ∧ ∀ i q, Tc i q q ≤ M

end HDHC
