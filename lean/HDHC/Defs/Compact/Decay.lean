module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.Walk.Iteration

/-!
# Levels with a mass, and the interface DEC
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- A level together with an admissible mass `m`, so that all statements on the walk apply to
`F.walkEnv V m κ₀`. The existence of the mass, with structure constants `s` that depend on `d`, `c`
and the moments only, is the statement `LevelEnvironment`. -/
structure IsMassLevel (𝔟 : CompactBase) (s : WalkConst) (K c : ℝ) (V : CellEnv d S)
    (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) : Prop where
  cellEnv : IsCellEnv 𝔟 K V
  level : IsLevel V c F
  environment : (F.walkEnv V m κ₀).IsEnvironment s K F.U
  admissible : (F.walkEnv V m κ₀).HasAdmissibleMass s F.U

/-- The voltage `u` of slope `p` with the decay of DEC, D11. The constants are `C₀`, the function
`cw` in the bounds with weights, and the exponent `δ₁` of the higher moment. It is
`IsIterationLimit` with constants `(2K)^C₀` in place of absolute ones, because C16b gives it only in
this form. -/
structure IsDecayVoltage (E : WalkEnv d n S) (K U T₀ a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ)
    (p : Vec d) (u : Sample d S → Contact d n → ℝ) : Prop where
  isSolution : E.IsSolution U p u
  energy_lt_top : E.meanEnergy u < ∞
  energy_le : ∀ j, E.slopeEnergy p (dyadicTime T₀ j) ≤
    ENNReal.ofReal ((2 * K) ^ C₀) * E.meanEnergy u
  decay : ∀ j, E.corrLevel p T₀ j +
      E.meanEnergy (fun x y => E.volt p (dyadicTime T₀ j) x y - u x y) ≤
    ENNReal.ofReal ((2 * K) ^ C₀ * 2 ^ (-(a * j))) * E.meanEnergy u
  slope_le : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ C₀ * U) * E.meanEnergy u
  weighted : ∀ (a' r δ : ℝ) (k : ℕ), 0 < a' → a' < a → 1 ≤ r → 0 < δ →
    (∀ j, ∫⁻ x, E.nearWeight k x ^ r *
        (ENNReal.ofReal
            (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) +
          ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
            faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ cw a' r k δ * U ^ δ * 2 ^ (-(a' * j))) * E.meanEnergy u) ∧
    ∫⁻ x, E.nearWeight k x ^ r * ENNReal.ofReal (cellE (E.field x) 0 (u x)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ cw a' r k δ * U ^ δ) * E.meanEnergy u
  higher : E.meanEnergy u ≠ 0 →
    ∫⁻ x, (ENNReal.ofReal (cellE (E.field x) 0 (u x)) / E.meanEnergy u) ^ (1 + δ₁) ∂E.law ≤
      ENNReal.ofReal ((2 * K * U) ^ C₀)

/-- `DEC(T₀, a)`, D11: for both orientations and every slope. -/
def HasDecay (E : WalkEnv d n S) (K U T₀ a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ E' ∈ ({E, E.transpose} : Set (WalkEnv d n S)), ∀ p, ∃ u, IsDecayVoltage E' K U T₀ a C₀ δ₁ cw p u

end HDHC
