module

public import HDHC.Proofs.Compact.ErrorSetting
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Proofs.Exterior.StripSlope.NoneCell
public import HDHC.Proofs.Three.WideStripSlope.Cost
public import HDHC.Proofs.Three.WideStripSlope.Geometry

/-!
# The single terms of the first slope

Helper of `WideStripSlope.Stmt`. The pair of the first slope is the sum of the pairs of the terms of
the chain; for constant normal directions the gradient of the multiplier, all of them vanish on the
cells far from the faces.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (nearCells card_nearCells_le)

namespace HDHC.H8

variable {d n m : ℕ}

/-- The voltage `ς φ_k(z) ∇θ(z) · (x - z)` of one term. -/
noncomputable def termVolt (X : CutData d n m) (k : Option (Fin m × Bool)) (z : Fin d → ℤ)
    (a : Terminal d n) : ℝ :=
  (chainTerm X.L X.K k).sign * X.termPot k (intVec z) * cellFlatVolt (vecGrad X.θ (intVec z)) a

/-- The current `ς face(B_k)` of one term. -/
noncomputable def termCurr (X : CutData d n m) (k : Option (Fin m × Bool)) (z : Fin d → ℤ)
    (a : Terminal d n) : ℝ :=
  (chainTerm X.L X.K k).sign * faceFlux (X.termField k) z a

theorem slopeVolt_eq_sum (X : CutData d n m) (z : Fin d → ℤ) (a : Terminal d n) :
    X.slopeVolt z a = ∑ k, termVolt X k z a := rfl

theorem slopeCurrent_eq_sum (X : CutData d n m) (z : Fin d → ℤ) (a : Terminal d n) :
    X.slopeCurrent z a = ∑ k, termCurr X k z a := rfl

/-- On a cell far from the faces the gradient of the multiplier vanishes, at the center and on the
faces. -/
theorem vecGrad_eq_zero_far {z₀ z : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hξ : IsWideStrip z₀ L w M ξ) (hw : 0 ≤ w) (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ nearCells z₀ L (6 * w + 1)) {y : Vec d} (hy : ∀ i, |y i - z i| ≤ 1 / 2) :
    vecGrad ξ y = 0 :=
  vecGrad_eq_zero_of_notMem hξ (notMem_stripSet_of_far hw hz hz' hy)

theorem card_nearCells_wide (hd : 1 ≤ d) (z₀ : Fin d → ℤ) (L : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    ((nearCells z₀ L (6 * w + 1)).card : ℝ) ≤ 16 * d * (w * (L : ℝ) ^ (d - 1)) := by
  have h0 : 0 ≤ 6 * w + 1 := by linarith
  refine (card_nearCells_le z₀ L h0).trans ?_
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 ≤ (L : ℝ) ^ (d - 1) := by positivity
  have h3 : 2 * (d : ℝ) * (6 * w + 1 + 1) ≤ 16 * d * w := by
    have : 6 * w + 1 + 1 ≤ 8 * w := by linarith
    calc 2 * (d : ℝ) * (6 * w + 1 + 1) ≤ 2 * d * (8 * w) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc _ ≤ 16 * d * w * (L : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right h3 h2
    _ = _ := by ring

end HDHC.H8
