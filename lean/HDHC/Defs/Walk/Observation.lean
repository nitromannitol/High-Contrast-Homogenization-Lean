module

public import HDHC.Defs.Network.Price
public import HDHC.Defs.Walk.Space

/-!
# Observations, their costs, and the transfer between two samples

Everything is for fixed samples.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-! ## Prices at a level

The flat data `l_C(x) = a · (x - z_C)` and `k_C(x) = ω_x c · n_C(x)` are `cellFlatVolt a` and
`flatCurrent c` of `Defs/Network/Price.lean`. -/

/-- `Q_U(v, h) = 𝒬_{𝖠}(v, h / √U)`. -/
def unitPrice (U : ℝ) (A : CellMap d n) (v h : Terminal d n → ℝ) : ℝ := price A v ((√U)⁻¹ • h)

/-- The two cells that contain a terminal. -/
def contactCells (x : Contact d n) : Finset (Fin d → ℤ) := {x.1, x.1 + Pi.single x.2.1 1}

/-- A pair on `𝒳`, D5.3: the currents have total zero on every cell and cancel at every terminal.
The voltage is any function on `𝒳`. -/
def IsCurrentField (h : (Fin d → ℤ) → Terminal d n → ℝ) : Prop :=
  (∀ z, IsZeroTotal (h z)) ∧ ∀ x, glueSum h x = 0

/-! ## Observations -/

/-- The data of the two observations of (6.1). -/
inductive Observation (d : ℕ) where
  /-- `F_m`, with the numbers `r_z`. -/
  | mass (r : (Fin d → ℤ) → ℝ)
  /-- `F_b`, with the slopes `a_C` and the vectors `c_C`. -/
  | flux (a c : (Fin d → ℤ) → Vec d)

namespace Observation

/-- The data vanish off the set `B` of cells. -/
def SupportedIn (B : Set (Fin d → ℤ)) : Observation d → Prop
  | mass r => ∀ z ∉ B, r z = 0
  | flux a c => ∀ z ∉ B, a z = 0 ∧ c z = 0

/-- The functional `𝓕(v) = Σ_C (⟨𝖠_C v, l_C⟩ + ⟨k_C, v⟩ / √U)`. -/
def fluxValue (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (a c : (Fin d → ℤ) → Vec d)
    (v : Contact d n → ℝ) : ℝ :=
  ∑' z, ((A z *ᵥ cellVolt v z) ⬝ᵥ cellFlatVolt (a z) +
    (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt v z))

/-- The observation for the voltage `u` and a function `φ`; in (6.1) they are `u_t` and `φ_t`. -/
def value (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m u φ : Contact d n → ℝ) :
    Observation d → ℝ
  | mass r => ∑' z, r z * faceSum z fun x => m x * φ x
  | flux a c => fluxValue U A a c u

/-- The source `g` of the adjoint equation: `m r`, or `𝓕` as a function on the terminals. -/
def source (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) :
    Observation d → Contact d n → ℝ
  | mass r => fun x => m x * r x.1
  | flux a c => glueSum fun z => (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c z)

/-- The adjoint solution `w = t R*_t (m⁻¹ g)`, D6.2. -/
def adjoint (κ₀ U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ)
    (o : Observation d) (x : Contact d n) : ℝ :=
  t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y => o.source U A m y / m y) x

/-- The slope of the datum `l_C`; it is zero for a mass observation. -/
def slope : Observation d → (Fin d → ℤ) → Vec d
  | mass _ => 0
  | flux a _ => a

/-- The part of the local cost (6.2) that contains only the data. -/
def dataCost (U t : ℝ) : Observation d → (Fin d → ℤ) → ℝ
  | mass r => fun z => t * r z ^ 2
  | flux a c => fun z => ∑ i, ∑ e : Bool,
      let z' := z + Pi.single i (if e then 1 else -1)
      (vecNormSq (a z - a z') + U⁻¹ * vecNormSq (c z - c z'))

/-- The local costs `d_z` of (6.2). -/
def cost (κ₀ U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (o : Observation d)
    (z : Fin d → ℤ) : ℝ :=
  energy (A z) (cellVolt (o.adjoint κ₀ U t A m) z - cellFlatVolt (o.slope z)) +
    t⁻¹ * faceSum z (fun x => m x * o.adjoint κ₀ U t A m x ^ 2) + o.dataCost U t z

end Observation

/-! ## Interpolation and transfer -/

/-- The function on `ℝ^d` that is continuous, multilinear on each cell, and has the value `f q` at
the corner `q - (1/2, …, 1/2)`; the corners of the cell `C_z` are those with `q - z ∈ {0, 1}^d`. -/
def cornerInterp (f : (Fin d → ℤ) → ℝ) (y : Vec d) : ℝ :=
  ∑' q : Fin d → ℤ, (∏ i, max 0 (1 - |y i - (q i - 1 / 2)|)) * f q

/-- The cells that have the corner `q`. -/
def cornerCells (q : Fin d → ℤ) : Finset (Fin d → ℤ) := Finset.Icc (q - 1) q

/-- `𝓟v`, D6.3: the value at a corner is the average of the area means of the `2^d` cells there. -/
def interp (v : Contact d n → ℝ) : Vec d → ℝ :=
  cornerInterp fun q => (2 ^ d : ℝ)⁻¹ * ∑ z ∈ cornerCells q, areaMean (cellVolt v z)

open Classical in
/-- `χ_O`: one at the corners of the cells of `O`, zero at all other corners. -/
def cellCutoff (O : Set (Fin d → ℤ)) : Vec d → ℝ :=
  cornerInterp fun q => if ∃ z ∈ cornerCells q, z ∈ O then 1 else 0

/-- `𝒯v = (1 - χ) v + χ 𝓟v`. -/
def transfer (O : Set (Fin d → ℤ)) (v : Contact d n → ℝ) : Contact d n → ℝ := fun x =>
  (1 - cellCutoff O x.point) * v x + cellCutoff O x.point * interp v x.point

/-- `D_C(u, v) = ⟨𝖠_{1,C} 𝒯u, v⟩ - ⟨𝖠_{2,C} u, 𝒯v⟩`. -/
def transferCell (O : Set (Fin d → ℤ)) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ)
    (u v : Contact d n → ℝ) : ℝ :=
  (A₁ z *ᵥ cellVolt (transfer O u) z) ⬝ᵥ cellVolt v z -
    (A₂ z *ᵥ cellVolt u z) ⬝ᵥ cellVolt (transfer O v) z

/-- `D_{m,z}(u, v) = Σ_{P_z} m₁ (𝒯u) v - Σ_{P_z} m₂ u (𝒯v)`. -/
def transferMass (O : Set (Fin d → ℤ)) (m₁ m₂ : Contact d n → ℝ) (z : Fin d → ℤ)
    (u v : Contact d n → ℝ) : ℝ :=
  faceSum z (fun x => m₁ x * transfer O u x * v x) -
    faceSum z fun x => m₂ x * u x * transfer O v x

/-- The set `O` contains every change of the cell maps and of the masses. -/
def ContainsChanges (O : Set (Fin d → ℤ)) (A₁ A₂ : (Fin d → ℤ) → CellMap d n)
    (m₁ m₂ : Contact d n → ℝ) : Prop :=
  ∀ z ∉ O, A₁ z = A₂ z ∧ ∀ s, m₁ (z, s) = m₂ (z, s)

/-- `u_t` for one sample, (5.10). -/
def affineVolt (κ₀ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (p : Vec d) :
    Contact d n → ℝ := (fieldWalk κ₀ A m t).resolvent fun y => vecDot p y.point

/-- `φ_t = u_t - f` for one sample. -/
def affineCorr (κ₀ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (p : Vec d) :
    Contact d n → ℝ := fun y => affineVolt κ₀ t A m p y - vecDot p y.point

/-- `e_z = E_{C_z}(u_t) + μ Σ_{P_z} m φ_t²`, (6.7). -/
def localEnergy (κ₀ t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (p : Vec d)
    (z : Fin d → ℤ) : ℝ :=
  cellE A z (affineVolt κ₀ t A m p) + t⁻¹ * faceSum z fun x => m x * affineCorr κ₀ t A m p x ^ 2

end

end HDHC
