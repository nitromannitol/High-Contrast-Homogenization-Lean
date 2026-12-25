import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:avg` (i): stationarity of the averages

Part.

Inputs: HeatPotential, Growth.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S17 (i), stationarity: `V_r` and `W_r` for `τ_n 𝐚` are `V_r(· + n)` and `W_r(· + n)`. By (D5)
this holds for the gradients, and `∫ ∇g_t = 0`, so additive constants do not matter. -/
def AverageStationary.Stmt : Prop :=
  ∀ (c : Consts) (M : ENNReal → ℝ) (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData),
    c.IsValid → IsHomLaw c M Λ P D → ∀ a ∈ D.Ω, ∀ (n : Fin 2 → ℤ) (r : ℝ) (y : Vec 2), 0 < r →
      D.V r y (translateCoeff n a) = D.V r (y + intVec n) a ∧
      D.W r y (translateCoeff n a) = D.W r (y + intVec n) a

end HDHC.Plane
