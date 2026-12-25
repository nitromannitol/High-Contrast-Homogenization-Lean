module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.Compact.Decay
public import HDHC.Defs.Compact.SampleVariance

/-!
# Oscillation in the directions of an ellipsoid
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-! ## Solutions with a load, C14 -/

/-- The cell that contains `y`; at the boundary of a cell the one with the larger index. -/
def cellIndex (y : Vec d) : Fin d → ℤ := fun i => ⌊y i + 1 / 2⌋

/-- The function `b` of C14: on each cell the area mean of `v`. -/
def cellStep (v : Contact d n → ℝ) (y : Vec d) : ℝ := areaMean (cellVolt v (cellIndex y))

/-- `𝒰 + L B(0,1)`. -/
def enlarge (𝒰 : Set (Vec d)) (L : Mat d) : Set (Vec d) := {y | ∃ u ∈ 𝒰, y ∈ ellipsoid u L}

/-- `𝖠v = L₁ + m f` at the terminals of the cells that meet `O`, with
`L₁(y) = Σ_C (⟨𝖠_C^T y, l_C⟩ + ⟨k_C, y⟩ / √U)`, and `k_C` of total zero. -/
def SolvesLoaded (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m v f : Contact d n → ℝ)
    (l k : (Fin d → ℤ) → Terminal d n → ℝ) (O : Set (Vec d)) : Prop :=
  (∀ z, IsZeroTotal (k z)) ∧ ∀ z ∈ cellsMeeting O, ∀ a : Terminal d n,
    (globalNet A).op v (glue z a) =
      glueSum (fun z' => A z' *ᵥ l z' + (√U)⁻¹ • k z') (glue z a) + m (glue z a) * f (glue z a)

/-- The number `H₁` of C14 for the cells that meet `O`. The price of `(l, k)` is that of `𝖠ᵀ`. A
terminal is counted once for each of these cells that contains it. -/
def loadedEnergy (U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m v f : Contact d n → ℝ)
    (l k : (Fin d → ℤ) → Terminal d n → ℝ) (O : Set (Vec d)) : ℝ≥0∞ :=
  ∑' z : cellsMeeting O, ENNReal.ofReal (cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) +
    t * ∑ a, m (glue z a) * f (glue z a) ^ 2)

/-- `H(v, B) = Σ_{C ∈ Cells(B)} E_C(v) + t⁻¹ Σ_x m_x v(x)²`, with the terminals counted as above. -/
def massiveEnergy (t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m v : Contact d n → ℝ)
    (O : Set (Vec d)) : ℝ≥0∞ :=
  ∑' z : cellsMeeting O, ENNReal.ofReal
    (cellE A z v + t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2)

/-! ## Boxes in the eigenvectors, C17 -/

/-- The columns of `O` are an orthonormal basis of eigenvectors of `A` with the eigenvalues `a`. -/
def IsEigenbasis (A O : Mat d) (a : Fin d → ℝ) : Prop := Oᵀ * O = 1 ∧ A = O * diagonal a * Oᵀ

/-- The box with center `y₀`, half-sides `r i`, and faces orthogonal to the columns of `O`. -/
def frameBox (O : Mat d) (y₀ : Vec d) (r : Fin d → ℝ) : Set (Vec d) :=
  {y | ∀ i, |(Oᵀ *ᵥ (y - y₀)) i| ≤ r i}

/-! ## Measurements at a lower level, C18 -/

/-- The weight `ψ(z) = V_n⁻¹ χ((n A_Z)⁻¹ (y - z))`, `V_n = n^d det A_Z`. -/
def sampleWeight (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) (z : Fin d → ℤ) : ℝ :=
  L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z))

/-- The observation of the test load `b₁` with the weight `ψ`. -/
def testFlux (ψ : (Fin d → ℤ) → ℝ) (b₁ : BlockVec d) : Observation d :=
  .flux (fun z => ψ z • b₁.1) fun z => ψ z • b₁.2

/-- The second derivatives `∂_i ∇θ`. -/
def hessCol (θ : Vec d → ℝ) (i : Fin d) (y : Vec d) : Vec d :=
  fderiv ℝ (vecGrad θ) y (Pi.single i 1)

end

end HDHC
