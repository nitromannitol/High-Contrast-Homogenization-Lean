module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.Walk.Pairs
public import HDHC.Defs.Walk.Variance

/-!
# The start of three dimensions: weights, moments of a cell, and the price of the adjoint

The physical map of a cell is `√U 𝖠`. So the price of a cube at level `U` is `cubePrice` for the
maps `physMap U (A z)`, and the effective matrix `D₀` is `T + K` for the matrices of
`WalkEnv.IsMeanMatrix`. The other orientation is the transposed environment, with `T - K`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-! ## Weights on the cells -/

/-- Deterministic weights at side `r`, as in T3.3: the support is in a cube of side `C₀ r`, and the
values are at most `C₀ r^{-d}`. -/
structure IsBoundedWeight (C₀ r : ℝ) (θ : (Fin d → ℤ) → ℝ) : Prop where
  support : ∃ lo : Fin d → ℤ, ∀ z, θ z ≠ 0 → ∀ i, lo i ≤ z i ∧ (z i : ℝ) ≤ lo i + C₀ * r
  size : ∀ z, |θ z| ≤ C₀ * r ^ (-(d : ℝ))

/-- Regular weights, section 1 of the node file: also the differences have the sum `C₀ / r`. The sum
over `z` is finite because of the support. -/
structure IsRegularWeight (C₀ r : ℝ) (θ : (Fin d → ℤ) → ℝ) : Prop extends
    IsBoundedWeight C₀ r θ where
  diff : ∑ i, ∑' z, |θ (z + Pi.single i 1) - θ z| ≤ C₀ / r

/-! ## Physical maps and moments -/

/-- The physical map `√U 𝖠` of a cell. -/
def physMap (U : ℝ) (A : CellMap d n) : CellMap d n := √U • A

/-- `F_C(v) = j_C(√U 𝖠 v) - D₀ g_C(v)`, T3.7: the current of `v` minus the effective response to its
slope. -/
def fluxDefect (U : ℝ) (D₀ : Mat d) (A : CellMap d n) (v : Terminal d n → ℝ) : Vec d :=
  cellMoment (physMap U A *ᵥ v) - D₀ *ᵥ cellSlope v

/-- The bound `M_{U,F} ≤ (1 + ε) G_U` for one sample and all loads. -/
def IsGoodCube (U ε : ℝ) (A : (Fin d → ℤ) → CellMap d n) (T Km : Mat d)
    (F : Finset (Fin d → ℤ)) : Prop :=
  ∀ p q : Vec d, cubePrice (fun z => physMap U (A z)) F (p, q) ≤ (1 + ε) * meanForm T Km p q

/-! ## The adjoint solution of an observation -/

/-- `𝓑 = Σ_C E_C(w - l_C) + μ ‖w‖²_m`, T3.12: the sum of the costs (6.2) without the part that
contains the data only. -/
def Observation.adjointEnergy (κ₀ U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ)
    (o : Observation d) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal
      (energy (A z) (cellVolt (o.adjoint κ₀ U t A m) z - cellFlatVolt (o.slope z))) +
    ENNReal.ofReal t⁻¹ * massNormSq m (o.adjoint κ₀ U t A m)

/-- The cells at maximum distance at least `r` from all cells of `B`. -/
def farCells (B : Set (Fin d → ℤ)) (r : ℝ) : Set (Fin d → ℤ) :=
  {z | ∀ z' ∈ B, r ≤ latticeSize (z - z')}

/-- The two random moments of T3.9 against the weights `θ`: the vectors `Σ_z θ_z (g_{C_z}(u) - p)`
and `Σ_z θ_z (j_{C_z}(u) - D₀ p)`, as the sum of their squares. -/
def WalkEnv.momentError {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (U : ℝ) (D₀ : Mat d)
    (p : Vec d) (u : Sample d S → Contact d n → ℝ) (θ : (Fin d → ℤ) → ℝ) (x : Sample d S) : ℝ :=
  vecNormSq (∑' z, θ z • (cellSlope (cellVolt (u x) z) - p)) +
    vecNormSq (∑' z, θ z • (cellMoment (E.physCurrent U u x z) - D₀ *ᵥ p))

end

end HDHC
