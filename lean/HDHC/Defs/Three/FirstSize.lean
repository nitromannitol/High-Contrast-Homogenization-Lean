module

public import HDHC.Defs.Three.Basic
public import HDHC.Defs.Three.Tests

/-!
# The setting of the variance bounds at finite time
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-- The parameters [std] of A1 with the closed proposition, and the exponent `M` of the range `T =
(2KU)^M` of times and lengths. -/
structure IsStandard (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ) :
    Prop where
  three_le : 3 ≤ d
  compare : 2000 ≤ 𝔟.compare
  threshold : IsThreshold d 𝔟 E₀
  shape : IsShape β e
  two_le : 2 ≤ m₀
  compact : CompactBound d 𝔟 E₀ β e m₀
  one_le_class : 1 ≤ c
  radius : E₀ e c ≤ E
  one_le_range : 1 ≤ M

/-- `T = (2KU)^M`, A2. -/
def Level.timeBound (F : Level d n S) (K M : ℝ) : ℝ := (2 * K * F.U) ^ M

/-- `e = |A_U p|² / U`, A3: the energy of the solution of slope `p`. -/
def Level.slopeSq (F : Level d n S) (p : Vec d) : ℝ := vecNormSq (F.A *ᵥ p) / F.U

/-- A level with a mass, a time `T_* ≤ t ≤ T`, `T_* = U S_U²`, and the kernel `χ` and the load `b`
of a unit test. -/
structure IsUnitSetting [MeasurableSpace S] (𝔟 : CompactBase) (s : WalkConst) (β e c E M K : ℝ)
    (h : ℕ) (V : CellEnv d S) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ)
    (side : Bool) (χ : Vec d → ℝ) (b : BlockVec d) : Prop where
  mesh : 1 ≤ n
  one_lt : 1 < K
  level : IsMassLevel 𝔟 s K c V F m κ₀
  le_time : F.U * F.radius β e E K ^ 2 ≤ t
  time_le : t ≤ F.timeBound K M
  kernel : IsKernel h χ
  form_le : F.sideForm side b ≤ 1

/-- `Σ_x m_x ℙ_x(the walk visits a cell of D in one lifetime of mean t)`. -/
def WalkEnv.hitMass [MeasurableSpace S] (E : WalkEnv d n S) (t : ℝ) (D : Set (Fin d → ℤ))
    (x : Sample d S) : ℝ≥0∞ :=
  ∑' y, ENNReal.ofReal (E.mass x y) *
    (E.walk t x).prob y {l | ∃ z ∈ WalkPath.visited Prod.fst y l, z ∈ D}

/-- `HIT(l, t; H)`, V19: for every box `B` of side `l` the sum `hitMass` for the cells at distance
at most `ρ` from `B` is `H`-tame, with the profile `prof`. -/
def HasHitBound [MeasurableSpace S] (E : WalkEnv d n S) (K T t : ℝ) (l ρ : ℕ) (prof : ℝ → ℝ → ℝ)
    (H : ℝ) : Prop :=
  ∀ a : Fin d → ℤ, HasLossProfile prof K T
    (E.hitMass t (latticeNbhd ρ (Set.Icc a fun i => a i + l - 1))) (ENNReal.ofReal H) E.law

/-- The parts of an array on the interiors of the grid of side `l` with the phase `a`. -/
def gridData (l : ℕ) (a : Fin d → ℤ) (x : Sample d S) (j : Fin d → ℤ) : gridInterior l a j → S :=
  restrictTo (S := fun _ => S) (gridInterior l a j) x

end

end HDHC
