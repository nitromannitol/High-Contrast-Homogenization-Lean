module

public import HDHC.Defs.Walk.Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Environments: the walk in a stationary field of cell maps

* A sample is an array `x : (Fin d → ℤ) → S` of cell data. Random variables are functions of the
  sample. The network, the weight and the mass are functions of the sample; the cell map of `C_z`
  is the same function of `x z` in every cell.
* Energies and squares are taken in `[0, ∞]`, so no integrability is needed to state a bound. Means
  of functions with a sign are Bochner integrals, and the statements assert integrability.
* `WalkConst` collects the structure constants `𝔰`. A statement quantifies over them before `K`, the
  law, the mesh `n`, the level `U` and the rate bound `κ₀`; so its constants depend on `𝔰` only.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

noncomputable section

/-! ## Samples -/

/-- The samples: arrays of cell data. -/
abbrev Sample (d : ℕ) (S : Type*) := (Fin d → ℤ) → S

variable {d n : ℕ} {S : Type*}

/-- The shift of a sample. -/
def shiftSample (a : Fin d → ℤ) (x : Sample d S) : Sample d S := fun z => x (z + a)

/-- The shift of a terminal. -/
def shiftContact (a : Fin d → ℤ) (y : Contact d n) : Contact d n := (y.1 + a, y.2)

/-- The structure constants `𝔰` of node 0.2: `c` serves as `c₁, c₂, c₃`, the range `k` is that of
(M1) and of the locality of the mass, `N` bounds the list of plate maps, and `cH a` is the exponent
of the moment `a` of the weights. -/
structure WalkConst where
  c : ℝ
  k : ℕ
  N : ℕ
  cH : ℝ → ℝ

/-- The data of an environment: the law of the array, the cell map and the weight as functions of
the data of one cell, the mass as a function of the array, and the rate bound. -/
structure WalkEnv (d n : ℕ) (S : Type*) [MeasurableSpace S] where
  law : Measure (Sample d S)
  map : S → CellMap d n
  weight : S → ℝ
  mass : Sample d S → Contact d n → ℝ
  rateBound : ℝ

namespace WalkEnv

variable [MeasurableSpace S] (E : WalkEnv d n S)

/-- The field of cell maps of a sample. -/
def field (x : Sample d S) : (Fin d → ℤ) → CellMap d n := fun z => E.map (x z)

/-- The weights of a sample. -/
def weights (x : Sample d S) : (Fin d → ℤ) → ℝ := fun z => E.weight (x z)

/-- (E1)-(E4) of D5.8 and a speed mass that is local, measurable and commutes with the shifts. The
two almost sure properties are samplewise; the moments of the weights are the only quantitative
hypothesis on the law. -/
structure IsEnvironment (s : WalkConst) (K U : ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure E.law
  stationary : ∀ a, E.law.map (shiftSample a) = E.law
  rangeDependent : IsRangeDependent (latticeNear d 2) E.law
  measurable_map : ∀ a b, Measurable fun y => E.map y a b
  measurable_weight : Measurable E.weight
  isNetworkField : ∀ᵐ x ∂E.law, IsNetworkField U s.c E.rateBound (E.field x) (E.weights x)
  moment : ∀ a : ℝ, 1 ≤ a →
    ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ a ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ s.cH a)
  measurable_mass : ∀ y, Measurable fun x => E.mass x y
  mass_shift : ∀ a x y, E.mass (shiftSample a x) y = E.mass x (shiftContact a y)
  mass_local : ∀ x x' y, (∀ z ∈ latticeBox s.k y.1, x z = x' z) → E.mass x y = E.mass x' y
  isSpeedMass : ∀ᵐ x ∂E.law, IsSpeedMass s.c s.k (E.field x) (E.weights x) (E.mass x)

/-- The mass is almost surely an admissible mass, D5.5. -/
def HasAdmissibleMass (s : WalkConst) (U : ℝ) : Prop :=
  ∀ᵐ x ∂E.law, ∃ D : MassData d n s.N,
    D.IsAdmissible U s.c (E.field x) (E.weights x) ∧ E.mass x = D.mass

/-- The environment with the reversed walk: all cell maps transposed, the same mass. -/
def transpose : WalkEnv d n S := { E with map := fun y => (E.map y)ᵀ }

/-! ## The massive voltage -/

/-- The walk in a sample, with mean lifetime `t`. -/
def walk (t : ℝ) (x : Sample d S) : KilledWalk (Fin d → ℤ) (Contact d n) :=
  fieldWalk E.rateBound (E.field x) (E.mass x) t

/-- `u_t(x) = 𝔼_x f(X_N)` for `f(x) = p · x`, (5.10). -/
def volt (p : Vec d) (t : ℝ) (x : Sample d S) : Contact d n → ℝ :=
  (E.walk t x).resolvent fun y => vecDot p y.point

/-- `φ_t = u_t - f`, (5.10). -/
def corr (p : Vec d) (t : ℝ) (x : Sample d S) : Contact d n → ℝ :=
  fun y => E.volt p t x y - vecDot p y.point

/-! ## Stationary means -/

/-- `𝒟(v) = 𝔼 E_{C_0}(v)`. -/
def meanEnergy (v : Sample d S → Contact d n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (v x)) ∂E.law

/-- `[v²]_m = 𝔼 Σ_{x ∈ P_0} m_x v(x)²`. -/
def meanSq (v : Sample d S → Contact d n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (faceSum 0 fun y => E.mass x y * v x y ^ 2) ∂E.law

/-- `[v]_m = 𝔼 Σ_{x ∈ P_0} m_x v(x)`; meaningful if the sum is integrable. -/
def meanVal (v : Sample d S → Contact d n → ℝ) : ℝ :=
  ∫ x, faceSum 0 (fun y => E.mass x y * v x y) ∂E.law

/-- `e_t = 𝒟(u_t) + t⁻¹ [φ_t²]_m`. -/
def slopeEnergy (p : Vec d) (t : ℝ) : ℝ≥0∞ :=
  E.meanEnergy (E.volt p t) + ENNReal.ofReal t⁻¹ * E.meanSq (E.corr p t)

/-- The mass average `F_m = Σ_z r_z Σ_{x ∈ P_z} m_x φ_t(x)`, (6.1). -/
def massAverage (p : Vec d) (t : ℝ) (r : (Fin d → ℤ) → ℝ) (x : Sample d S) : ℝ :=
  ∑' z, r z * faceSum z fun y => E.mass x y * E.corr p t x y

end WalkEnv

/-- A stationary function: it commutes with the shifts of the sample and of the terminals, for
almost every sample. -/
def IsStationaryFun [MeasurableSpace S] (Q : Measure (Sample d S))
    (v : Sample d S → Contact d n → ℝ) : Prop :=
  ∀ a, ∀ᵐ x ∂Q, ∀ y, v (shiftSample a x) y = v x (shiftContact a y)

/-- The differences of `v` are stationary. -/
def HasStationaryDiff [MeasurableSpace S] (Q : Measure (Sample d S))
    (v : Sample d S → Contact d n → ℝ) : Prop :=
  ∀ a, ∀ᵐ x ∂Q, ∀ y y', v (shiftSample a x) y - v (shiftSample a x) y' =
    v x (shiftContact a y) - v x (shiftContact a y')

/-- A family of random currents on the cells is stationary. -/
def IsStationaryCurrent [MeasurableSpace S] (Q : Measure (Sample d S))
    (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) : Prop :=
  ∀ a, ∀ᵐ x ∂Q, ∀ z b, h (shiftSample a x) z b = h x (z + a) b

/-! ## Norms and losses -/

/-- The norm `‖Z‖_{L^q}` of a random variable with values in `[0, ∞]`. -/
def lqNorm {Ω : Type*} [MeasurableSpace Ω] (q : ℝ) (Z : Ω → ℝ≥0∞) (Q : Measure Ω) : ℝ≥0∞ :=
  (∫⁻ x, Z x ^ q ∂Q) ^ (1 / q)

/-- The factor `(2K)^c T^δ` of a bound with loss, node 0.3. The sign `X ≲_T Y [list]` is always
written as `∀ δ > 0, ∃ c, ∀ K …, X ≤ lossFactor K T c δ * Y`, with `list` quantified before `δ`. -/
def lossFactor (K T c δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ c * T ^ δ)

/-- A loss profile, node 0.4: `‖Z‖_{L^q} ≤ (2K)^{𝔠(q, δ)} T^δ Y` for all `q ≥ 1`, `δ > 0`. The
function `𝔠` is quantified before `K`. -/
def HasLossProfile {Ω : Type*} [MeasurableSpace Ω] (prof : ℝ → ℝ → ℝ) (K T : ℝ) (Z : Ω → ℝ≥0∞)
    (Y : ℝ≥0∞) (Q : Measure Ω) : Prop :=
  ∀ q δ : ℝ, 1 ≤ q → 0 < δ → lqNorm q Z Q ≤ lossFactor K T (prof q δ) δ * Y

end

end HDHC
