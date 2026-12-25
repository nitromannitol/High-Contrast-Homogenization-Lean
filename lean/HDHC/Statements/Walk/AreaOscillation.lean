module

public import HDHC.Defs.Walk.Space

/-!
# Oscillation in the area norm
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (5.6)-area: the voltage minus its area mean over `𝒯_B`, or over the boundary of one cell, on a
box of cells `[lo, hi]` that contains `B`. The number `h` is any bound for the weights in the box.
-/
def AreaOscillation.Stmt : Prop :=
  ∀ (d D₀ : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ D₀) → B.Nonempty →
        B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c * h ^ c * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v

end HDHC
