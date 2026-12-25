module

public import HDHC.Defs.Compact.Level
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Corrections, cutoffs, the local minimum and the closed proposition
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-! ## Corrections -/

/-- The ellipsoid `x₀ + L B(0,1)`, with the open Euclidean ball. -/
def ellipsoid (x₀ : Vec d) (L : Mat d) : Set (Vec d) := {x | ∃ w, vecNormSq w < 1 ∧ x = x₀ + L *ᵥ w}

/-- `Cells(D)`: the cells whose closure meets `D`. -/
def cellsMeeting (D : Set (Vec d)) : Set (Fin d → ℤ) := {z | ∃ y ∈ closedCell d, intVec z + y ∈ D}

/-- A correction `Y = (y, h)` supported in the set `Z` of cells, D1. The voltage is a function on
`𝒳`, so it is shared by the two cells at a face. -/
structure IsCorrection (Z : Set (Fin d → ℤ)) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) : Prop where
  isCurrentField : IsCurrentField h
  current_eq_zero : ∀ z ∉ Z, h z = 0
  volt_eq_zero : ∀ z ∉ Z, cellVolt y z = 0

/-! ## Costs -/

/-- `Q_U` of the flat pair of the load `b(z_C)` plus the pair `(y, h)`, on the cell `z`. -/
def loadPrice (F : Level d n S) (x : Sample d S) (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (unitPrice F.U (F.field x z)
    (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + h z))

/-- `Σ_C Q_U(Flat_C(b(z_C)) + Y_C) + s Σ_C ‖y‖²_{ω, C}`. -/
def loadCost (F : Level d n S) (x : Sample d S) (s : ℝ) (b : Vec d → BlockVec d)
    (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ) : ℝ≥0∞ :=
  ∑' z, loadPrice F x b y h z + ENNReal.ofReal s * ∑' z, ENNReal.ofReal (areaNormSq (cellVolt y z))

/-- `𝔐_U(r; x₀, θ, b; Γ)`, D7; (7.3) is the case `r = S_U`. It is an infimum; that it is attained is
the statement `LocalMinimum`. -/
def localMin (F : Level d n S) (x : Sample d S) (r : ℝ) (x₀ : Vec d) (θ : Vec d → ℝ)
    (b : BlockVec d) (Γ : ℝ) : ℝ≥0∞ :=
  (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
    ⨅ (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ)
      (_ : IsCorrection (cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))) y h),
      loadCost F x (F.U * r ^ 2)⁻¹ (fun z => θ z • b) y h

/-! ## Derivatives in linear coordinates -/

/-- `∂_L^α f (x)`, the derivative in the coordinates `w`, `x + L w`. The multi-index is given by the
list `j` of the directions, so `|α| = k`. -/
def coordDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Mat d) {k : ℕ}
    (j : Fin k → Fin d) (f : Vec d → V) (x : Vec d) : V :=
  iteratedFDeriv ℝ k (fun w : Vec d => f (x + L *ᵥ w)) 0 fun i => Pi.single (j i) 1

/-- `θ` is smooth with compact support in `x₀ + L B(0,1)`, and all derivatives in `L` coordinates of
order at most `m` are bounded by one: `Adm(r; x₀, m)` of D6 is the case `L = r A_U`. -/
structure IsCutoff (L : Mat d) (x₀ : Vec d) (m : ℕ) (θ : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  hasCompactSupport : HasCompactSupport θ
  support : tsupport θ ⊆ ellipsoid x₀ L
  deriv_le : ∀ k ≤ m, ∀ (j : Fin k → Fin d) x, |coordDeriv L j θ x| ≤ 1

/-! ## The closed proposition -/

/-- The inequality of D8 for one class constant `c` and one radius exponent `E`. The exponent `G` of
the support factor comes before the moment `q` and the loss `δ`. -/
def CompactBoundAt (d : ℕ) (𝔟 : CompactBase) (β e : ℝ) (m₀ : ℕ) (c E : ℝ) : Prop :=
  ∃ G : ℝ, 0 ≤ G ∧ ∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ (x₀ : Vec d) (b : BlockVec d) (θ : Vec d → ℝ), IsCutoff (F.L β e E K) x₀ m₀ θ →
      lqNorm q (fun x => localMin F x (F.radius β e E K) x₀ θ b ((2 * K) ^ G)) V.law ≤
        lossFactor K F.U C δ * ENNReal.ofReal (F.form b)

/-- **The closed proposition** `𝒞(β, m₀; d, e)`, D8: the inequality for every class constant `c` and
every `E ≥ E₀(e, c)`. It contains no hypothesis. This is Proposition 7.1 of the paper in the form in
which the induction uses it. -/
def CompactBound (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) : Prop :=
  ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E → CompactBoundAt d 𝔟 β e m₀ c E

end

end HDHC
