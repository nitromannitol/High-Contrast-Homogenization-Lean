module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Three.Tests

/-!
# The parts of the estimate for a change of the networks on ellipsoids

The definitions serve the four statements into which the proof of `EllipsoidChange` is divided:
`CorrectedObservation`, `SmoothedVoltage`, `SlopeCorrection` and `TransferPair`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-! ## A test with its correction, step 1 -/

/-- The data of a corrected test in one sample: `l_C`, `k_C` on the cells and `g` on the terminals.
The functional is `v ↦ Σ_C (⟨𝖠_C v, l_C⟩ + ⟨k_C, v⟩ / √U) + ⟨g, φ⟩_m`, (th:repr). -/
structure CorrectedData (d n : ℕ) where
  l : (Fin d → ℤ) → Terminal d n → ℝ
  k : (Fin d → ℤ) → Terminal d n → ℝ
  g : Contact d n → ℝ

namespace CorrectedData

variable (Y : CorrectedData d n)

/-- The part of the functional that belongs to the cell `z` and to `P_z`. -/
def term (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m v φ : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  (A z *ᵥ cellVolt v z) ⬝ᵥ Y.l z + (√U)⁻¹ * (Y.k z ⬝ᵥ cellVolt v z) +
    faceSum z fun y => m y * Y.g y * φ y

/-- The solution `w` of `(𝖠ᵀ + μ m) w = 𝓛 + m g`, (th:w). -/
def adjoint (κ₀ U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) :
    Contact d n → ℝ := fun x =>
  t * (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent (fun y =>
    (glueSum (fun z => (A z)ᵀ *ᵥ Y.l z + (√U)⁻¹ • Y.k z) y + m y * Y.g y) / m y) x

/-- The price `Q_C(l_C, k_C) + t Σ_{P_z} m g²` of the data. -/
def price (U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  unitPrice U (A z) (Y.l z) (Y.k z) + t * faceSum z fun y => m y * Y.g y ^ 2

/-- `E_{C_z}(w) + μ Σ_{P_z} m w²` and the price of the data: `G_{1,z}` of (th:G) without the
deterministic term `p⁰_z`. -/
def cost (κ₀ U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  cellE A z (Y.adjoint κ₀ U t A m) +
    t⁻¹ * faceSum z (fun y => m y * Y.adjoint κ₀ U t A m y ^ 2) + Y.price U t A m z

end CorrectedData

/-! ## The energy that controls a voltage, step 2 -/

/-- The quantity in the cell `z` that controls a solution `v` of `𝖠v = L₁ + m f`, where `L₁` has the
data `l`, `k`: the number of `loadedEnergy`, `μ Σ m (v - p · x)²` and `μ |p|²`. For `u` it is at
most `2 G_{2,z}`, for `w`, with `p = 0`, at most `3 G_{1,z}`. -/
def sourceEnergy (U t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m v f : Contact d n → ℝ)
    (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (z : Fin d → ℤ) : ℝ :=
  cellE A z v + unitPrice U (A z)ᵀ (l z) (k z) + t * faceSum z (fun y => m y * f y ^ 2) +
    t⁻¹ * faceSum z (fun y => m y * (v y - vecDot p y.point) ^ 2) + t⁻¹ * vecNormSq p

/-! ## The cutoff and the smoothing, steps 2 and 3 -/

/-- `χ = P_L 1_𝒰`, `𝒰 = ⋃_{z ∈ D} (z + 2 L B(0,1))`. -/
def ellipsoidCut (χ₀ : Vec d → ℝ) (L : Mat d) (D : Set (Fin d → ℤ)) : Vec d → ℝ :=
  kernelMean χ₀ L (Set.indicator (⋃ z ∈ D, ellipsoid (intVec z) ((2 : ℝ) • L)) 1)

/-- A cutoff: one on the closed cells of `D`, zero on the closed cells off `N`, with Lipschitz
constant `b`. -/
structure IsCellCut (D N : Set (Fin d → ℤ)) (b : ℝ) (χ : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  nonneg : ∀ y, 0 ≤ χ y
  le_one : ∀ y, χ y ≤ 1
  eq_one : ∀ z ∈ D, ∀ y, y - intVec z ∈ closedCell d → χ y = 1
  eq_zero : ∀ z ∉ N, ∀ y, y - intVec z ∈ closedCell d → χ y = 0
  lipschitz : ∀ y y', |χ y - χ y'| ≤ b * eucDist y y'

/-- The slope `a_v(C) = χ(z_C) ∇v̂(z_C) + (v̂(z_C) - c_C) ∇χ(z_C)`, `c_C` the area mean of `v` over
the boundary of the cell; `v̂` is written `s`. -/
def cutSlope (χ s : Vec d → ℝ) (v : Contact d n → ℝ) (z : Fin d → ℤ) : Vec d :=
  χ (intVec z) • vecGrad s (intVec z) +
    (s (intVec z) - areaMean (cellVolt v z)) • vecGrad χ (intVec z)

/-- `χ (v̂ - c_C)` minus its linear part `a_v(C) · (x - z_C)`, on the terminals of the cell. It is
the remainder `r_v` of (th:onecell) up to a constant. -/
def cutError (χ s : Vec d → ℝ) (v : Contact d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  χ (intVec z + a.point) * (s (intVec z + a.point) - areaMean (cellVolt v z)) -
    cellFlatVolt (cutSlope χ s v z) a

/-- The field `χ ∇v̂ + (v̂ - 𝓟v) ∇χ`; with the skew matrix in front it is `κ_v` of step 6 (E). -/
def cutGrad (χ s : Vec d → ℝ) (v : Contact d n → ℝ) (y : Vec d) : Vec d :=
  χ y • vecGrad s y + (s y - interp v y) • vecGrad χ y

/-- The bounds for a smoothing `s` of the voltage `v` under the cutoff `χ`, all with the number `P`:
the mass term with the mass `m'` of the receiving sample; the remainders (th:rem); and the
oscillation (th:osc) of the skew field over a cell and between neighbors. The powers `U / S² ≤ 1`
are estimated by one. -/
structure IsCutSmoothing (K : Mat d) (p : Vec d) (t P : ℝ) (χ s : Vec d → ℝ)
    (m' v : Contact d n → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ s
  mass_le : ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun y =>
    m' y * (χ y.point * (s y.point - vecDot p y.point)) ^ 2) ≤ ENNReal.ofReal P
  oscillation : ∃ ρ : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ ρ z) ∧
    ∑' z, ENNReal.ofReal (ρ z ^ 2) ≤ ENNReal.ofReal P ∧ ∀ z,
      HasLipBound (cutError χ s v z) (ρ z) ∧
      (∀ y, y - intVec z ∈ closedCell d →
        vecNormSq (K *ᵥ (cutGrad χ s v y - cutSlope χ s v z)) ≤ ρ z ^ 2) ∧
      ∀ z' ∈ latticeBox 1 z, vecNormSq (K *ᵥ (cutSlope χ s v z - cutSlope χ s v z')) ≤ ρ z ^ 2

/-! ## The corrections of the slopes, step 4 -/

/-- A correction `(y, h)`, supported in `N`, of the flat data with slopes `a_C` and currents `c_C`,
with price and mass at most `P`, (th:tprice). -/
structure IsSlopeCorrection (U t P : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ)
    (a c : (Fin d → ℤ) → Vec d) (N : Set (Fin d → ℤ)) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) : Prop where
  isCorrection : IsCorrection N y h
  price_le : ∑' z, ENNReal.ofReal (unitPrice U (A z) (cellFlatVolt (a z) + cellVolt y z)
    (flatCurrent (c z) + h z)) ≤ ENNReal.ofReal P
  mass_le : ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun x => m x * y x ^ 2) ≤
    ENNReal.ofReal P

/-- The skew matrix that belongs to an orientation: `K_U`, and `-K_U` for the transposed one. -/
def Level.sideSkew {S : Type*} (F : Level d n S) : Bool → Mat d
  | false => F.Km
  | true => -F.Km

/-- The transferred voltage `ṽ = (1 - χ) v + χ v̂ + y`. -/
def cutVolt (χ s : Vec d → ℝ) (v y : Contact d n → ℝ) : Contact d n → ℝ := fun x =>
  (1 - χ x.point) * v x + χ x.point * s x.point + y x

end

end HDHC
