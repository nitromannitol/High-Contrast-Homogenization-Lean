module

public import HDHC.Defs.Compact.Fields

/-!
# The smoothed samples at a lower level

Used in Section 9 and for `d = 3`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- `R_{l,Z}(χ, y)`, the second moment (8.9) of C18 for the pair `X_U` with the voltage `u₁ + u₂`:
`𝔼 |Σ_C ψ(z_C) (A_Z ĝ_C / √U, √(Z/U) A_Z⁻¹ (ĵ_C - K_Z ĝ_C))|²`, where `ψ` is the kernel `χ` at the
matrix `l A_Z`, and `ĝ`, `ĵ` are the cell moments minus their means, the load `b`. The sums are
finite, since `χ` has compact support. -/
def sampleVariance (V : CellEnv d S) (F W : Level d n S) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (l : ℝ) (χ : Vec d → ℝ) (y : Vec d) : ℝ≥0∞ :=
  let L : Mat d := l • W.A
  let ψ : (Fin d → ℤ) → ℝ := fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z))
  let g : Sample d S → Vec d := fun x =>
    ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1)
  let j : Sample d S → Vec d := fun x =>
    ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2)
  ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ g x) +
    ENNReal.ofReal (W.U / F.U) * meanNormSq V fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ g x)

end

end HDHC
