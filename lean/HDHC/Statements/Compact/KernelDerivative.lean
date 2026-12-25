module

public import HDHC.Defs.Compact.Fields

/-!
# Derivatives of means
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- D9: `∂_L^α P_L^χ g = P_L^{∂^α χ} g` for locally integrable `g`, and the derivatives of a smooth
`χ` supported in the unit ball are multiples of kernels of any class; the number `Λ` depends on `χ`
and the orders only. -/
def KernelDerivative.Stmt : Prop :=
  ∀ (d : ℕ) (χ : Vec d → ℝ), 1 ≤ d → ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ ellipsoid 0 1 →
    (∀ (L : Mat d) (g : Vec d → Vec d), L.PosDef → LocallyIntegrable g →
      ∀ (k : ℕ) (j : Fin k → Fin d) (x : Vec d),
        coordDeriv L j (kernelMean χ L g) x = kernelMean (coordDeriv 1 j χ) L g x) ∧
    ∀ h h' : ℕ, ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ k ≤ h, ∀ j : Fin k → Fin d,
      IsKernel h' fun x => Λ⁻¹ * coordDeriv 1 j χ x

end HDHC
