module

public import HDHC.Defs.Exterior.ThinBox

/-!
# The exit laws in the norm of the charge
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E38, for one array and one family of coefficients: the norms in `L²(ν)` of the probabilities of
the single exits have a sum at most `Poly`, with a bound that does not depend on the mesh. The
number of exits, of order `ε⁻³`, does not enter. The sets are the boxes `𝖡₁, 𝖡₂, 𝖡₆`; of the
geometry only the room between them and the polynomial number of cells are used. Inputs:
`ExitGain`, applied a fixed number of times, `ChargeBound`, `RankBound`, `CellEnergyBound`. -/
def ExitNorm.Stmt : Prop :=
  ∀ (γ c₁ : ℝ) (k₂ : ℕ), 0 ≤ γ → γ < 1 → 1 ≤ c₁ → ∃ (C : ℝ) (ρ : ℕ), 0 ≤ C ∧
    ∀ (n : ℕ) (R κ₀ : ℝ) (A : (Fin 4 → ℤ) → CellMap 4 n) (H : (Fin 4 → ℤ) → ℝ)
      (m : Contact 4 n → ℝ), 1 ≤ n → IsNetworkField R c₁ κ₀ A H → IsSpeedMass c₁ k₂ A H m →
    ∀ B₁ B₂ B : Set (Fin 4 → ℤ), B.Finite → (B.ncard : ℝ) ≤ R ^ 4 → latticeNbhd ρ B₁ ⊆ B₂ →
      latticeNbhd ρ B₂ ⊆ B →
    ∀ (α : (Fin 4 → ℤ) → CoeffSpace 4)
      (Mm : (Fin 4 → ℤ) → Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ),
      IsRobinArray γ R B α H Mm A →
    ∀ (h μ : ℝ), (∀ z ∈ latticeNbhd ρ B, H z ≤ h) → 0 < μ → μ ≤ 1 → μ⁻¹ ≤ R ^ 3 →
    ∀ 𝔥 : Contact 4 n → ℝ, IsEquilibrium A B₁ B₂ 𝔥 →
    ∀ p : Contact 4 n → Contact 4 n → ℝ, IsExitLaw A m μ B p →
      ∑' i : ↥(contactsOf n B \ innerContacts n B), √(∑' x, outerCharge A 𝔥 x * p x i ^ 2) ≤
        C * (R * h) ^ C

end HDHC
