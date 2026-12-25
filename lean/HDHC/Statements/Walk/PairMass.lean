module

public import HDHC.Defs.Walk.Observation

/-!
# The mass norm of a compatible voltage
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.7): a voltage `y` with currents `j_C` of total zero on the cells of `B⁺`. The currents have
to cancel only at terminals of `𝒯_{B⁺}` with `y ≠ 0` whose two cells are both in `B⁺`. -/
def PairMass.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, ∀ (D₀ N : ℕ) (c₁ : ℝ), 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n N, D.IsAdmissible U c₁ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ D₀) →
        B ⊆ Finset.Icc lo hi →
        let Bp := Finset.Icc (fun i => lo i - k) fun i => hi i + k
        ∀ h : ℝ, (∀ z ∈ Bp, H z ≤ h) →
        ∀ (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ),
          (∀ z ∈ Bp, IsZeroTotal (j z)) →
          (∀ x, contactCells x ⊆ Bp → y x ≠ 0 → glueSum j x = 0) →
          ∑ z ∈ B, faceSum z (fun x => D.mass x * y x ^ 2) ≤
            c * h ^ c * ∑ z ∈ Bp,
              (U * unitPrice U (A z) (cellVolt y z) (j z) + areaNormSq (cellVolt y z))

end HDHC
