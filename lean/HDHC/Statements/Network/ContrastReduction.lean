module

public import HDHC.Defs.Network.Class

/-!
# One change of contrast
-/

@[expose] public section

namespace HDHC

/-- P4.1(iii): let `P = ρ Λ` with `Λ` in the class `𝓡(ρ, B)`, and let `1 ≤ l < ρ`. There is a map
`T = l Λ'` with `Λ'` in the class `𝓡(l, C₁ B²)` and
`32 E_P(z) + E_T(f) + ⟨z, T f⟩ + (l/ρ) ⟨f, P z⟩ ≥ 0` for all scalar voltages. The constant `C₁`
depends on `d` only: not on the mesh, on `l` and `ρ`, or on `B`. -/
def ContrastReduction.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (n : ℕ) (l ρ B : ℝ), 1 ≤ l → l < ρ → 1 ≤ B →
      ∀ P : CellMap d n, IsTestRegular ρ B P →
        ∃ T : CellMap d n, IsTestRegular l (C₁ * B ^ 2) T ∧
          ∀ z f : Terminal d n → ℝ,
            0 ≤ 32 * energy P z + energy T f + pairing T z f + l / ρ * pairing P f z

end HDHC
