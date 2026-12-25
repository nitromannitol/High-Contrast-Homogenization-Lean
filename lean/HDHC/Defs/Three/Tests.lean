module

public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Walk.Recording
public import HDHC.Defs.Walk.Variance

/-!
# Tests at a level, enlargements by ellipsoids, and trips
-/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-! ## Orientation -/

/-- The environment of a level with a mass, in the given orientation (`false`) or in the transposed
one (`true`). -/
def Level.sideEnv [MeasurableSpace S] (F : Level d n S) (V : CellEnv d S)
    (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) : Bool → WalkEnv d n S
  | false => F.walkEnv V m κ₀
  | true => (F.walkEnv V m κ₀).transpose

/-- `𝒢_U(b)` for an orientation. The transposed one has the matrix `-K_U`, which is the same as the
opposite sign of the current. -/
def Level.sideForm (F : Level d n S) : Bool → BlockVec d → ℝ
  | false, b => F.form b
  | true, b => F.form (b.1, -b.2)

/-! ## Tests -/

/-- The unit test A3 at the length `l` about `x₀`: the flat data of the load `ψ(z) b`, with `ψ(z) =
(l^d det A_U)⁻¹ χ((l A_U)⁻¹ (x₀ - z))`. -/
def Level.unitTest (F : Level d n S) (l : ℝ) (χ : Vec d → ℝ) (x₀ : Vec d) (b : BlockVec d) :
    Observation d :=
  let ψ : (Fin d → ℤ) → ℝ := fun z =>
    (l ^ d * F.A.det)⁻¹ * χ ((l • F.A)⁻¹ *ᵥ (x₀ - intVec z))
  .flux (fun z => ψ z • b.1) fun z => ψ z • b.2

/-- `o` is a test of A3 or A4 at the time `t`, for the orientation `side`, with the size `B_F`:
either a mass test with data in a box of side at most `T`, `B_F = t Σ r_z²`, or a unit test at a
length `l` between `r = S_U` and `T`, with a kernel in `𝔎_h` and a load with `𝒢_U(b) ≤ 1`, `B_F =
1 / V_l`. -/
inductive Level.IsTest (F : Level d n S) (side : Bool) (h : ℕ) (r T t : ℝ) :
    Observation d → ℝ → Prop
  | mass (a : (Fin d → ℤ) → ℝ) (lo hi : Fin d → ℤ) (side_le : ∀ i, (hi i : ℝ) - lo i + 1 ≤ T)
      (support : ∀ z ∉ Finset.Icc lo hi, a z = 0) :
      F.IsTest side h r T t (.mass a) (t * ∑ z ∈ Finset.Icc lo hi, a z ^ 2)
  | unit (l : ℝ) (χ : Vec d → ℝ) (x₀ : Vec d) (b : BlockVec d) (le_length : r ≤ l)
      (length_le : l ≤ T) (kernel : IsKernel h χ) (form_le : F.sideForm side b ≤ 1) :
      F.IsTest side h r T t (F.unitTest l χ x₀ b) (l ^ d * F.A.det)⁻¹

/-! ## Regions -/

/-- The cells at distance at most `ρ` from `z₀`, for a real number `ρ`. -/
def latticeBall (z₀ : Fin d → ℤ) (ρ : ℝ) : Set (Fin d → ℤ) := {z | (latticeSize (z - z₀) : ℝ) ≤ ρ}

/-- `D⁺ = Cells(⋃_{z ∈ D} (z + L B(0,1)))`. -/
def enlargeCells (L : Mat d) (D : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  cellsMeeting (⋃ z ∈ D, ellipsoid (intVec z) L)

/-- `H_t = V_S t / T_*`, with `r = S_U`, `V_S = r^d det A_U` and `T_* = U r²`. -/
def Level.visitVolume (F : Level d n S) (r t : ℝ) : ℝ := r ^ d * F.A.det * (t / (F.U * r ^ 2))

/-! ## Trips -/

/-- The law of the number of trips: `ℙ(g = q + 1) = p (1 - p)^q`. -/
def tripLaw (p : ℝ) : ℕ → ℝ≥0∞
  | 0 => 0
  | q + 1 => ENNReal.ofReal (p * (1 - p) ^ q)

/-- The largest number `n_* = ⌊1 + T^δ t / T_*⌋` of trips on the good event. -/
def tripNumber (T δ t t₀ : ℝ) : ℕ := ⌊1 + T ^ δ * t / t₀⌋₊

end

end HDHC
