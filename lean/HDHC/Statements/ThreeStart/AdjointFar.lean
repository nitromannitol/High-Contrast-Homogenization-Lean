module

public import HDHC.Defs.ThreeStart.Basic

/-!
# The adjoint solution far from its data For every `d ≥ 2`.
-/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC

/-- T3.12(a), for one sample: the energy of `w` in the cells at distance at least `r` from the data
is at most `c t (t / r)^j 𝓑`. The constant depends on `d`, `j` and the structure constants, not on
the sample, the weights or the size of the support. The other orientation is the statement for the
transposed maps. -/
def AdjointFar.Stmt : Prop :=
  ∀ (d j k : ℕ) (c₁ : ℝ), 2 ≤ d → 1 ≤ j → 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U κ₀ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₁ k A H m → 1 ≤ t →
      ∀ (a c' : (Fin d → ℤ) → Vec d) (B : Set (Fin d → ℤ)), B.Finite →
        let o := Observation.flux a c'
        o.SupportedIn B → ∀ r : ℝ, c ≤ r →
          ∑' z : farCells B r, ENNReal.ofReal (cellE A z (o.adjoint κ₀ U t A m) +
              t⁻¹ * faceSum z fun x => m x * o.adjoint κ₀ U t A m x ^ 2) ≤
            ENNReal.ofReal (c * t * (t / r) ^ j) * o.adjointEnergy κ₀ U t A m

end HDHC
