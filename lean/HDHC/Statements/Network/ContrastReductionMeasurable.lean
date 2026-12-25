module

public import HDHC.Defs.Network.Class
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The measurable form of one change of contrast

Node P4.1(iii), measurable form.
-/

@[expose] public section

namespace HDHC

/-- P4.1(iii) with a measurable choice: for fixed `d`, mesh and scales there is one map
`(P, i) ↦ red i P`, Borel in the entries of `P`, that gives the conclusion of
`ContrastReduction.Stmt` for every `P` with the constant `B = 2^i`. For other `P` nothing is
claimed. -/
def ContrastReductionMeasurable.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (n : ℕ) (l ρ : ℝ), 1 ≤ l → l < ρ →
      ∃ red : ℕ → CellMap d n → CellMap d n, (∀ i, Measurable (red i)) ∧
        ∀ (i : ℕ) (P : CellMap d n), IsTestRegular ρ (2 ^ i) P →
          IsTestRegular l (C₁ * (2 ^ i) ^ 2) (red i P) ∧
          ∀ z f : Terminal d n → ℝ, 0 ≤ 32 * energy P z + energy (red i P) f +
            pairing (red i P) z f + l / ρ * pairing P f z

end HDHC
