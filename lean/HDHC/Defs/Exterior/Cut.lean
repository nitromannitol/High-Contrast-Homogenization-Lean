module

public import HDHC.Defs.Exterior.Blocks
public import HDHC.Defs.Exterior.ThinSetting
public import Mathlib.Order.Interval.Set.ProjIcc

/-!
# The conductor that is cut at the gaps

The phase `λ` is a fixed number. The planes `v · (x - x₀) = λ + j b̂` have the numbers `|j| ≤ N`, `N
= ⌈U^20⌉`; so their number does not depend on `λ`, and they cover more than the paper needs. The
modified field and mass are functions of the array on the cells outside the gaps, by definition.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

/-- `D_{0,C} y = ω (y - ȳ) / √U`, `ȳ` the area mean. -/
def flatMap (d n : ℕ) (U : ℝ) : CellMap d n := fun a b =>
  (√U)⁻¹ * (contactArea d n * ((if a = b then 1 else 0) - contactArea d n / (2 * d)))

namespace ThinData

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- `b̂ = U^{3/5}`. -/
def spacing : ℝ := D.F.U ^ (3 / 5 : ℝ)

/-- `N = ⌈U^20⌉`. -/
def planes : ℕ := ⌈D.F.U ^ 20⌉₊

/-- `v · (z - x₀)`. -/
def coord (z : Fin 4 → ℤ) : ℝ := vecDot (D.e 0) (intVec z - D.x₀)

/-- The gaps: the cells at distance at most `r₀` from one of the planes, in the direction `v`. -/
def gaps (lam : ℝ) (r₀ : ℕ) : Set (Fin 4 → ℤ) :=
  {z | ∃ j : ℤ, |j| ≤ D.planes ∧ |D.coord z - lam - j * D.spacing| ≤ r₀}

/-- The cells outside the gaps. -/
abbrev CutIndex (lam : ℝ) (r₀ : ℕ) := {z : Fin 4 → ℤ // z ∉ D.gaps lam r₀}

/-- `D_C = Λ_1 / √U` in the orientation of the observation, as a function of the data. -/
def companion (s : S) : CellMap 4 n :=
  if D.side then ((√D.F.U)⁻¹ • D.G.net s)ᵀ else (√D.F.U)⁻¹ • D.G.net s

end ThinData

/-- The phase, the width `r₀` of the gaps, the width `r₁` of the collars, a bound for the rates and
the modified mass `m'`. -/
structure ThinCut {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S) where
  lam : ℝ
  r₀ : ℕ
  r₁ : ℕ
  κ₁ : ℝ
  mass : (D.CutIndex lam r₀ → S) → Contact 4 n → ℝ

namespace ThinCut

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} (C : ThinCut D)

/-- The arrays `X = (X_i)` on the cells outside the gaps. -/
abbrev Input := D.CutIndex C.lam C.r₀ → S

/-- The part `X` of a sample. -/
def restrict (x : Sample 4 S) : C.Input := fun z => x z.1

/-- The law of `X`. -/
def law : Measure C.Input := D.V.law.map C.restrict

/-- The number of the slab of a cell: the number `j` of the last plane below it, `-N - 1 ≤ j ≤ N`.
The first and the last slab are the two end regions. -/
def slab (z : D.CutIndex C.lam C.r₀) : Set.Icc (-(D.planes : ℤ) - 1) D.planes :=
  Set.projIcc _ _ (by omega) ⌊(D.coord z.1 - C.lam) / D.spacing⌋

/-- Two cells outside the gaps have distance less than two. -/
def near (z z' : D.CutIndex C.lam C.r₀) : Prop := latticeNear 4 2 z.1 z'.1

open Classical in
/-- `𝖠'`: `D_0` in the gaps, `D_C` in the collars, `𝖠_C` elsewhere. -/
def field (X : C.Input) (z : Fin 4 → ℤ) : CellMap 4 n :=
  if h : z ∈ D.gaps C.lam C.r₀ then flatMap 4 n D.F.U
  else if z ∈ latticeNbhd C.r₁ (D.gaps C.lam C.r₀) then D.companion (X ⟨z, h⟩)
  else D.env.map (X ⟨z, h⟩)

open Classical in
/-- `H'`: one in the gaps and `H_z` elsewhere. -/
def weights (X : C.Input) (z : Fin 4 → ℤ) : ℝ :=
  if h : z ∈ D.gaps C.lam C.r₀ then 1 else D.V.weight (X ⟨z, h⟩)

open Classical in
/-- The two fields of the assignments for `m'`: `D_0` for both in the gaps, and elsewhere the maps
`𝖠_C` (`false`) and `D_C` (`true`) of the first orientation. A mass is the same for both. -/
def listMap (X : C.Input) (second : Bool) (z : Fin 4 → ℤ) : CellMap 4 n :=
  if h : z ∈ D.gaps C.lam C.r₀ then flatMap 4 n D.F.U
  else (√D.F.U)⁻¹ • (if second then D.G.net (X ⟨z, h⟩) else D.F.net (X ⟨z, h⟩))

/-! ## The primed objects -/

/-- `u' = R'_t f₀`. -/
def volt (X : C.Input) : Contact 4 n → ℝ :=
  (fieldWalk C.κ₁ (C.field X) (C.mass X) D.t).resolvent D.datum

/-- `F' = 𝓕'(u')`. -/
def value (X : C.Input) : ℝ :=
  Observation.fluxValue D.F.U (C.field X) D.slopes D.loads (C.volt X)

/-- `d'_z`. -/
def cost (X : C.Input) (z : Fin 4 → ℤ) : ℝ :=
  (Observation.flux D.slopes D.loads).cost C.κ₁ D.F.U D.t (C.field X) (C.mass X) z

/-- `e'_z`, with the enlargement `k`. -/
def energy (k : ℕ) (X : C.Input) (z : Fin 4 → ℤ) : ℝ :=
  datumEnergy D.t (C.field X) (C.mass X) (C.volt X) D.datum (D.datumSize k) z

/-- `F'` cut off at `U^{3α}`. The paper uses the conditional expectation of the clipped `F₀`; at a
fixed phase this function has the same properties. -/
def clipped (X : C.Input) : ℝ := Exterior.clip (D.F.U ^ (3 * Exterior.alp)) (C.value X)

/-- `H_{(j)}`: the maximum of `H'` at distance at most `k` from the cell `z`. -/
def localWeight (k : ℕ) (X : C.Input) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  max 1 ((latticeBox k z).sup fun z' => ENNReal.ofReal (C.weights X z'))

/-- `a_j = V_t (d'_j)^+` with the power `w` of the weights. -/
def costPart (k : ℕ) (w : ℝ) (X : C.Input) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal D.vol * (C.localWeight k X z ^ w *
    ∑ z' ∈ latticeBox k z, ENNReal.ofReal (C.cost X z'))

/-- `b_j = V_t⁻¹ (e'_j)^+` with the power `w` of the weights. -/
def energyPart (k : ℕ) (w : ℝ) (X : C.Input) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal D.vol⁻¹ * (C.localWeight k X z ^ w *
    ∑ z' ∈ latticeBox k z, ENNReal.ofReal (C.energy k X z'))

/-- The near set (`true`) and the far set (`false`) outside the gaps. -/
def part : Bool → Set (D.CutIndex C.lam C.r₀)
  | true => {z | z.1 ∈ D.nearCells}
  | false => {z | z.1 ∈ D.farCells}

end ThinCut

/-! ## Properties of a cut -/

/-- E43: the mass `m'` is (5.4) for the two fields of `listMap`; `𝖠'` is a network field and `m'` a
speed mass, with constants that do not depend on the widths, and `m' = m` far from the gaps. The
existence, with all of these properties, is the statement `CutExists`. The mass is not admissible
for `𝖠'`. -/
structure IsCut {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} (c : ℝ) (k : ℕ)
    (C : ThinCut D) : Prop where
  measurable_mass : ∀ y, Measurable fun X => C.mass X y
  mass_local : ∀ X X' y, (∀ z : D.CutIndex C.lam C.r₀, z.1 ∈ latticeBox k y.1 → X z = X' z) →
    C.mass X y = C.mass X' y
  pairMass : ∀ᵐ X ∂C.law, IsPairMass (C.listMap X false) (C.listMap X true) (C.mass X)
  networkField : ∀ᵐ X ∂C.law, IsNetworkField D.F.U c C.κ₁ (C.field X) (C.weights X)
  isSpeedMass : ∀ᵐ X ∂C.law, IsSpeedMass c k (C.field X) (C.weights X) (C.mass X)
  mass_eq : ∀ᵐ x ∂D.V.law, ∀ z, (∀ z' ∈ latticeBox k z, z' ∉ D.gaps C.lam C.r₀) →
    ∀ s, C.mass (C.restrict x) (z, s) = D.m x (z, s)

/-- (11.2) at a fixed phase: `d'_z ≤ C d_z + s_z` and `e'_z ≤ C e_z + r_z`, where the sums of `s_z`
and `r_z` have small means, also with the power `w` of the maximal weight, and `F'` is close to
`F₀`. The existence of a phase with these properties is the statement `GoodPhase`. -/
structure IsGoodCut {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} (k : ℕ)
    (w B δ : ℝ) (C : ThinCut D) : Prop where
  costs : ∃ s : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞, (∀ z, Measurable (s z)) ∧
    (∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.cost (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.cost x z) + s z x) ∧
    ∫⁻ x, D.maxWeight x ^ w * ∑' z, s z x ∂D.V.law ≤
      lossFactor D.K D.F.U B δ * ENNReal.ofReal (D.F.U ^ (-(1 / 10) : ℝ) / D.testVol)
  energies : ∃ r : (Fin 4 → ℤ) → Sample 4 S → ℝ≥0∞, (∀ z, Measurable (r z)) ∧
    (∀ᵐ x ∂D.V.law, ∀ z, ENNReal.ofReal (C.energy k (C.restrict x) z) ≤
      ENNReal.ofReal (B * D.energy k x z) + r z x) ∧
    ∫⁻ x, D.maxWeight x ^ w * ∑' z, r z x ∂D.V.law ≤ lossFactor D.K D.F.U B δ *
      ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 12 * Exterior.tau) * D.vol)
  value : ∫⁻ x, ENNReal.ofReal ((D.value x - C.value (C.restrict x)) ^ 2) ∂D.V.law ≤
    lossFactor D.K D.F.U B δ * ENNReal.ofReal (D.F.U ^ (-(1 / 10) + 3 * Exterior.alp))

end

end HDHC
