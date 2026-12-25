module

public import HDHC.Defs.Walk.Observation

/-!
# The change estimate for a common bounded datum

Used for `d = 4` only.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (6.11): the change estimate for the flux observation of `u_i = R_t^{(i)} f₀`, with one bounded
datum `f₀` of finite support. The energies of the second sample contain `u₂²`, `f₀²` and a local
bound `s z` for `|f₀|`. -/
def ChangeEstimateDatum.Stmt : Prop :=
  ∀ (d k₂ : ℕ) (c₁ : ℝ), 1 ≤ d → 1 ≤ c₁ → ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
      (m₁ m₂ : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A₁ H₁ → IsNetworkField U c₁ κ₀ A₂ H₂ →
      IsSpeedMass c₁ k₂ A₁ H₁ m₁ → IsSpeedMass c₁ k₂ A₂ H₂ m₂ →
      ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
      (O.Finite ∨ ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m₂ ≤ b * (1 + (latticeSize z : ℝ)) ^ q) →
      ∀ (t : ℝ) (f₀ : Contact d n → ℝ) (B : Set (Fin d → ℤ)) (a e : (Fin d → ℤ) → Vec d), 1 ≤ t →
        f₀.support.Finite → B.Finite → (Observation.flux a e).SupportedIn B →
        ∀ h₁ h₂ s : (Fin d → ℤ) → ℝ,
        (∀ z, WeightBound H₁ k z (h₁ z) ∧ WeightBound H₂ k z (h₂ z)) →
        (∀ z x, x.1 ∈ latticeBox k z → |f₀ x| ≤ s z) →
        let u₁ := (fieldWalk κ₀ A₁ m₁ t).resolvent f₀
        let u₂ := (fieldWalk κ₀ A₂ m₂ t).resolvent f₀
        ENNReal.ofReal |Observation.fluxValue U A₂ a e u₂ - Observation.fluxValue U A₁ a e u₁| ≤
          ENNReal.ofReal (c * √U) * ∑' z : latticeNbhd k O,
            ENNReal.ofReal (h₁ z ^ c * h₂ z ^ c *
              √((∑ z' ∈ latticeBox k z, (Observation.flux a e).cost κ₀ U t A₁ m₁ z') *
                ∑ z' ∈ latticeBox k z, (cellE A₂ z' u₂ + t⁻¹ * s z' ^ 2 +
                  t⁻¹ * faceSum z' fun x => m₂ x * (u₂ x ^ 2 + f₀ x ^ 2))))

end HDHC
