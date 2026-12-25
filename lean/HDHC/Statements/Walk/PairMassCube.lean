module

public import HDHC.Defs.Walk.Observation

/-!
# The mass norm of a pair with zero exterior voltage
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.7)-ext: a pair on the cube of the `s^d` cells `lo + {0, …, s-1}^d`, with voltage zero at the
exterior terminals and currents that cancel at the interior terminals. -/
def PairMassCube.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, ∀ (N : ℕ) (c₁ : ℝ), 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n N, D.IsAdmissible U c₁ A H →
      ∀ (lo : Fin d → ℤ) (s : ℕ), 1 ≤ s →
        let Q := Finset.Icc lo fun i => lo i + s - 1
        ∀ h : ℝ, (∀ z ∈ Q, WeightBound H k z h) →
        ∀ (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ), (∀ z ∈ Q, IsZeroTotal (j z)) →
          (∀ x, contactCells x ⊆ Q → glueSum j x = 0) →
          (∀ x, (∃ z ∈ contactCells x, z ∈ Q) → ¬ contactCells x ⊆ Q → y x = 0) →
          ∑ z ∈ Q, faceSum z (fun x => if contactCells x ⊆ Q then D.mass x * y x ^ 2 else 0) ≤
            c * h ^ c * (s + 1) ^ 2 * U * ∑ z ∈ Q, unitPrice U (A z) (cellVolt y z) (j z)

end HDHC
