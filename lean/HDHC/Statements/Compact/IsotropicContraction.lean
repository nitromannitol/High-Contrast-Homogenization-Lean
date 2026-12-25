module

public import HDHC.Defs.Walk.Space

/-!
# Contraction on isotropic boxes
-/

@[expose] public section

open Matrix

namespace HDHC

/-- C6a. The boxes are `[lo, hi]` and its enlargement by `k` cells, `k ≥ D₀ √t + C(d)`. The
terminals of a box are counted once for each cell of the box that contains them. The network is `𝖠`
or `𝖠ᵀ`. -/
def IsotropicContraction.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k₀ : ℕ, ∀ c₁ : ℝ, 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ t D₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → (∀ x, contactArea d n ≤ m x) →
      U ≤ t → 1 ≤ D₀ → ∀ (lo hi : Fin d → ℤ) (k : ℕ), D₀ * √t + k₀ ≤ k →
      let B₁ := Finset.Icc (fun i => lo i - (k : ℤ)) fun i => hi i + k
      let T : (Fin d → ℤ) → (Contact d n → ℝ) → ℝ := fun z w =>
        cellE A z w + t⁻¹ * ∑ a, m (glue z a) * cellVolt w z a ^ 2
      ∀ h : ℝ, (∀ z ∈ B₁, H z ≤ h) →
      ∀ A' ∈ ({A, fun z => (A z)ᵀ} : Set ((Fin d → ℤ) → CellMap d n)), ∀ w : Contact d n → ℝ,
        (∀ z ∈ B₁, ∀ a, (globalNet A').op w (glue z a) + t⁻¹ * m (glue z a) * w (glue z a) = 0) →
        ∑ z ∈ Finset.Icc lo hi, T z w ≤ c * h ^ c * D₀⁻¹ * ∑ z ∈ B₁, T z w

end HDHC
