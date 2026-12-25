module

public import HDHC.Defs.Network.Price
public import HDHC.Defs.Response
public import HDHC.Defs.Coefficient
public import Mathlib.Data.Int.Interval

/-!
# Pairs on a cube of cells and their least price

The cells are given by a finite set `F` of indices `z ∈ ℤ^d`; the paper uses cubes, `cubeCells z₀
L`, and for the centered cube `Q_L`, `L` odd, `z₀ = centeredBase d L`. A pair gives every cell a
voltage and a current on its terminals. Both are functions on all of `ℤ^d`; their values outside
`F` are not used.
-/

@[expose] public section

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-- The step from a cell to its neighbor across the face of the terminal `x`: `± e_i`. The terminal
`x` of `C_z` is the terminal `x.opposite` of `C_{z + x.step}`. -/
def Terminal.step (x : Terminal d n) : Fin d → ℤ := Pi.single x.dir (if x.positive then 1 else -1)

/-- The cells of the cube of side `L` whose cell with the least coordinates is `C_{z₀}`. -/
def cubeCells (z₀ : Fin d → ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (z₀ i) (z₀ i + L)

/-- The least cell of the centered cube `Q_L`, for odd `L`. -/
def centeredBase (d L : ℕ) : Fin d → ℤ := fun _ => -((L : ℤ) / 2)

/-- The cube of side `L` as a set of `ℝ^d`. -/
def cubeOfCells (z₀ : Fin d → ℤ) (L : ℕ) : Cube d := ⟨fun i => z₀ i + ((L : ℝ) - 1) / 2, L⟩

/-- For odd `L` the cells of `centeredBase d L` form the cube `Q_L`. -/
theorem cubeOfCells_centeredBase {L : ℕ} (hL : Odd L) :
    cubeOfCells (centeredBase d L) L = centeredCube d L := by
  obtain ⟨k, rfl⟩ := hL
  have h : ((2 * k + 1 : ℕ) : ℤ) / 2 = k := by omega
  simp only [cubeOfCells, centeredBase, centeredCube, h]
  congr 1
  funext i
  push_cast
  simp

/-- The voltage `p · x` in the cell `C_z`. -/
def flatVolt (p : Vec d) (z : Fin d → ℤ) (x : Terminal d n) : ℝ := vecDot p (intVec z + x.point)

theorem flatVolt_eq (p : Vec d) (z : Fin d → ℤ) (x : Terminal d n) :
    flatVolt p z x = vecDot p (intVec z) + cellFlatVolt p x := by
  simp only [flatVolt, cellFlatVolt, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- An admissible pair at the load `b = (p, q)`: every cell current has total zero; a terminal
shared by two cells of `F` has one voltage and opposite currents; at an exterior terminal, of
position `x`, the voltage is `p · x` and the current `ω_x q · n`. -/
structure IsAdmissiblePair (F : Finset (Fin d → ℤ)) (b : BlockVec d)
    (f h : (Fin d → ℤ) → Terminal d n → ℝ) : Prop where
  zeroTotal : ∀ z ∈ F, IsZeroTotal (h z)
  voltage_shared : ∀ z ∈ F, ∀ x, z + x.step ∈ F → f (z + x.step) x.opposite = f z x
  current_shared : ∀ z ∈ F, ∀ x, z + x.step ∈ F → h (z + x.step) x.opposite = -h z x
  voltage_exterior : ∀ z ∈ F, ∀ x, z + x.step ∉ F → f z x = flatVolt b.1 z x
  current_exterior : ∀ z ∈ F, ∀ x, z + x.step ∉ F → h z x = flatCurrent b.2 x

/-- The prices `|F|⁻¹ Σ_{z ∈ F} 𝒬_{Λ_z}(f_z, h_z)` of the admissible pairs at the load `b`. -/
def admissiblePrices (Λ : (Fin d → ℤ) → CellMap d n) (F : Finset (Fin d → ℤ)) (b : BlockVec d) :
    Set ℝ :=
  {r | ∃ f h : (Fin d → ℤ) → Terminal d n → ℝ, IsAdmissiblePair F b f h ∧
    r = (F.card : ℝ)⁻¹ * ∑ z ∈ F, price (Λ z) (f z) (h z)}

/-- The number `M_{Λ,L}[b]`: the least price per cell of an admissible pair. It is attained for
irreducible networks, `CubeWellPosed.Stmt`. -/
def cubePrice (Λ : (Fin d → ℤ) → CellMap d n) (F : Finset (Fin d → ℤ)) (b : BlockVec d) : ℝ :=
  sInf (admissiblePrices Λ F b)

/-- The matrix of the quadratic form `M_{Λ,L}`, by polarization, as for `responseMatrix`. -/
def cubeMatrix (Λ : (Fin d → ℤ) → CellMap d n) (F : Finset (Fin d → ℤ)) : BlockMat d :=
  blockMatOf fun α β =>
    if α = β then cubePrice Λ F (blockBasis α)
    else (cubePrice Λ F (blockBasis α + blockBasis β) - cubePrice Λ F (blockBasis α) -
      cubePrice Λ F (blockBasis β)) / 2

end

end HDHC
