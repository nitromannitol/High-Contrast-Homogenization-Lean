module

public import HDHC.Defs.Walk.Observation

/-!
# The massive voltage for an affine datum, samplewise
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- Moments of the end point: `R_t (1 + |·|)^q ≤ c t^q (1 + |·|)^q`, so the resolvent acts on
functions of polynomial growth. Then for `f(x) = p · x`: `𝖠u_t = - t⁻¹ m φ_t`, `|φ_t| ≤ c t |p|`
with `c` depending on `d` only, and a bound for the energy of `u_t` in one cell. -/
def AffineResolvent.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ q : ℕ, ∃ c : ℝ, ∀ (n k : ℕ) (U κ₀ c₁ c₂ : ℝ) (A : (Fin d → ℤ) → CellMap d n)
      (H : (Fin d → ℤ) → ℝ) (m : Contact d n → ℝ),
      IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₂ k A H m → ∀ t : ℝ, 1 ≤ t →
        (∀ x, (fieldWalk κ₀ A m t).lresolvent
            (fun y => ENNReal.ofReal ((1 + ‖y.point‖) ^ q)) x ≤
          ENNReal.ofReal (c * t ^ q * (1 + ‖x.point‖) ^ q)) ∧
        ∀ (p : Vec d) x,
          (globalNet A).op (affineVolt κ₀ t A m p) x = -(t⁻¹ * m x * affineCorr κ₀ t A m p x) ∧
          (q = 1 → |affineCorr κ₀ t A m p x| ≤ c * t * √(vecNormSq p))) ∧
    ∀ (c₁ : ℝ) (k : ℕ), 1 ≤ c₁ → ∃ (c : ℝ) (k' : ℕ), 1 ≤ c ∧
      ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
        (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₁ k A H m →
        ∀ (t : ℝ) (p : Vec d) (z : Fin d → ℤ) (h : ℝ), 1 ≤ t → WeightBound H k' z h →
          cellE A z (affineVolt κ₀ t A m p) ≤ c * h ^ c * t ^ 2 * vecNormSq p

end HDHC
