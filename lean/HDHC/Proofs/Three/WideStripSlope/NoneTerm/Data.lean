module

public import HDHC.Proofs.Compact.ChainBounds
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Three.WideStripSlope.Levels
public import HDHC.Proofs.Three.WideStripSlope.Pairs

/-!
# The data of the first term

Helper of `WideStripSlope.Stmt`. For the term `I - P_{L_0}` the skew potential is that of the flux
itself, and the field is that skew potential applied to the gradient of the multiplier.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X7.Slope (driftField_first)

namespace HDHC.H8

variable {d n m : ℕ}

/-- The skew potential `σ` of the term `I - P_{L_0}`. -/
noncomputable def firstSkew (X : CutData d n m) (y : Vec d) : Mat d :=
  skewPotential X.χ (X.L 0) X.J y

theorem chain_skew_first (X : CutData d n m) :
    skewPotential X.χ (chainTerm X.L X.K none).outer
      (driftField X.χ (chainTerm X.L X.K none).inner (chainTerm X.L X.K none).skew X.F X.J) =
      firstSkew X := by
  change skewPotential X.χ (X.L 0) (driftField X.χ none 0 X.F X.J) = _
  rw [driftField_first]
  rfl

theorem termVolt_first (X : CutData d n m) (z : Fin d → ℤ) :
    termVolt X none z =
      fun a => X.termPot none (intVec z) * cellFlatVolt (vecGrad X.θ (intVec z)) a := by
  funext a
  change (1 : ℝ) * _ * _ = _
  rw [one_mul]

theorem termCurr_first (X : CutData d n m) (z : Fin d → ℤ) :
    termCurr X none z =
      fun a => faceFlux (fun y => firstSkew X y *ᵥ vecGrad X.θ y) z a := by
  have h : X.termField none = fun y => firstSkew X y *ᵥ vecGrad X.θ y := by
    funext y
    change cutField X.χ none (X.L 0) 0 X.θ X.Φ X.F X.J y = _
    unfold cutField
    rw [zero_mulVec, smul_zero, zero_add, driftField_first]
    rfl
  funext a
  change (1 : ℝ) * faceFlux (X.termField none) z a = _
  rw [one_mul, h]

section Min

variable {S : Type*} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
  (u₁ u₂ : Sample d S → Contact d n → ℝ) (L : Fin (m + 1) → Mat d) (K : Fin m → Bool → Mat d)

theorem minCut_grad :
    (fun p : Sample d S × Vec d => (minCut F ρ χ θ b u₁ u₂ L K p.1).F p.2) =
      fun p => gradField b.1 (u₁ p.1 + u₂ p.1) p.2 := rfl

theorem minCut_flux :
    (fun p : Sample d S × Vec d => (minCut F ρ χ θ b u₁ u₂ L K p.1).J p.2) =
      fun p => fluxField ρ b.2 (pairCurrent F (u₁ p.1) (u₂ p.1) p.1) p.2 := rfl

theorem minCut_pot_first (x : Sample d S) :
    (minCut F ρ χ θ b u₁ u₂ L K x).termPot none =
      meanDiff χ none (L 0) (potential b.1 (u₁ x + u₂ x)) := rfl

theorem minCut_J (x : Sample d S) :
    (minCut F ρ χ θ b u₁ u₂ L K x).J = fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x) := rfl

theorem minCut_skew (x : Sample d S) :
    firstSkew (minCut F ρ χ θ b u₁ u₂ L K x) =
      fun y => skewPotential χ (L 0) (fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) y := rfl

theorem minCut_theta (x : Sample d S) : (minCut F ρ χ θ b u₁ u₂ L K x).θ = θ := rfl

end Min

end HDHC.H8
