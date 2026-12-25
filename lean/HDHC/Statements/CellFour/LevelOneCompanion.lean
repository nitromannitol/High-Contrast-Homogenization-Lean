module

public import HDHC.Defs.Cell.RefinedNodes
public import HDHC.Defs.Walk.Companion

/-!
# (5.3): the network at level one as a companion
-/

@[expose] public section

open Matrix

namespace HDHC

/-- (5.3). Let `Λ_1` be the network at level 1 below `Λ_U`, or `Λ_1 = Λ_U` if `U = 1`. With `A =
Λ_U / √U` and `D = Λ_1 / √U`: the price of `D` is at most `κ √U` times that of `A`, the same holds
for the energies, in particular for the diagonal entries (this gives (N3) for `D`), and `|⟨(D - A)
y, z⟩| ≤ 2 √κ U^{1/4} (E_A(y) E_D(z))^{1/2}`. The map `√U D` is regular at level one, `D` is
regular at level `U`, and `D` is a companion of `A`. All this holds for the transposed maps. The
hypothesis is (4.3) with the constant `κ`; it holds with `κ = 2000`, and `2 √κ ≤ 90`. -/
def LevelOneCompanion.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ C κ : ℝ, 1 ≤ C → 2 ≤ κ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ ΛU Λ₁ : CellMap d n, InClass (√U) (C * H ^ C) ΛU →
      InClass 1 (C * H ^ C) Λ₁ → (IsCompared κ 1 U Λ₁ ΛU ∨ (U = 1 ∧ Λ₁ = ΛU)) →
        ∀ A D : CellMap d n, ((A = (√U)⁻¹ • ΛU ∧ D = (√U)⁻¹ • Λ₁) ∨
          (A = (√U)⁻¹ • ΛUᵀ ∧ D = (√U)⁻¹ • Λ₁ᵀ)) →
          (∀ y k : Terminal d n → ℝ, IsZeroTotal k → price D y k ≤ κ * √U * price A y k) ∧
          (∀ y : Terminal d n → ℝ, energy D y ≤ κ * √U * energy A y) ∧
          (∀ x, D x x ≤ κ * √U * A x x) ∧
          (∀ y z : Terminal d n → ℝ, |pairing (D - A) z y| ≤
            2 * √κ * √(√U) * √(energy A y * energy D z)) ∧
          IsRegularCellMap 1 c H (√U • D) ∧ IsRegularCellMap U c H D ∧ IsCompanion U c H A D

end HDHC
