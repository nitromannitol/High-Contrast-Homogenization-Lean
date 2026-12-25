import HDHCPlane.Defs.Rate

/-!
# Proposition `p:decay`: decay of the averages

Inputs: Step, Base. Follows from the inputs by an assembly checked in Lean, in `Proofs`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

/-- S30, `p:decay`. For `r ≥ 1` and every `y`, `𝔼 (|V_r(y)|² + |W_r(y)|²) ≤ C Λ^m r^{-6/5}` and `𝔼
(|V_r(y)|⁴ + |W_r(y)|⁴) ≤ C Λ^m`, with `C = C(γ, K)` and `m = m(γ)`. For `𝐚ᵀ` apply this to the data
of the transposed law. -/
def Decay.Stmt : Prop :=
  ∀ c : Consts, c.IsValid → ∃ m : ℕ, ∀ M : ℝ≥0∞ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
      ∀ (r : ℝ) (y : Vec 2), 1 ≤ r →
        ∫⁻ a, ENNReal.ofReal (opNorm (D.V r y a) ^ 2 + opNorm (D.W r y a) ^ 2) ∂P ≤
            ENNReal.ofReal (C * Λ ^ m * r ^ (-(6 / 5) : ℝ)) ∧
          ∫⁻ a, ENNReal.ofReal (opNorm (D.V r y a) ^ 4 + opNorm (D.W r y a) ^ 4) ∂P ≤
            ENNReal.ofReal (C * Λ ^ m)

end HDHC.Plane
