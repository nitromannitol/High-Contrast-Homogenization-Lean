module

public import HDHC.Defs.Walk.Pairs
public import Mathlib.Probability.Moments.Variance

/-!
# The dyadic times of Lemma 6.2

Means of squares are in `[0, ∞]`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace HDHC

noncomputable section

/-! ## The numbers of the bootstrap -/

/-- `κ_i = (1 - 2^{-(1 - s_{i+1})/2})^{-2}`. -/
def bootFactor (s : ℕ → ℝ) (i : ℕ) : ℝ := (1 - 2 ^ (-(1 - s (i + 1)) / 2)) ^ (-2 : ℤ)

/-- `M_0 = 1`, `M_{i+1} = max(1, κ_i η_i M_i)`. -/
def bootConst (s η : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => max 1 (bootFactor s i * η i * bootConst s η i)

/-- `ϑ(s) = (1 - 2^{-s/2})² / 8`. -/
def bootTarget (s : ℝ) : ℝ := (1 - 2 ^ (-s / 2)) ^ 2 / 8

/-- The exponents `0 = s_0 < s_1 < … < s_n < 1`, `n ≥ 1`. -/
structure IsBootExponents (n : ℕ) (s : ℕ → ℝ) : Prop where
  pos : 1 ≤ n
  zero : s 0 = 0
  lt_succ : ∀ i < n, s i < s (i + 1)
  lt_one : s n < 1

/-- (SMALL): `κ_{n-1} η_{n-1} M_{n-1} ≤ ϑ(s_n)`. -/
def IsBootSmall (n : ℕ) (s η : ℕ → ℝ) : Prop :=
  bootFactor s (n - 1) * η (n - 1) * bootConst s η (n - 1) ≤ bootTarget (s n)

/-! ## The massive voltages at dyadic times -/

/-- `T_j = 2^j T_0`. -/
def dyadicTime (T₀ : ℝ) (j : ℕ) : ℝ := 2 ^ j * T₀

namespace WalkEnv

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (p : Vec d) (T₀ : ℝ)

/-- `v_0 = φ_0`, `v_j = φ_j - φ_{j-1}`. -/
def increment : ℕ → Sample d S → Contact d n → ℝ
  | 0 => E.corr p T₀
  | j + 1 => fun x y => E.corr p (dyadicTime T₀ (j + 1)) x y - E.corr p (dyadicTime T₀ j) x y

/-- `x_j = [φ_j²]_m / T_j`. -/
def corrLevel (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (dyadicTime T₀ j)⁻¹ * E.meanSq (E.corr p (dyadicTime T₀ j))

/-- `V_j = [v_j²]_m / T_j`. -/
def incrLevel (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (dyadicTime T₀ j)⁻¹ * E.meanSq (E.increment p T₀ j)

/-- `N_J² = max_{j ≤ J} e_{T_j}`. -/
def energyMax (J : ℕ) : ℝ≥0∞ :=
  (Finset.range (J + 1)).sup fun j => E.slopeEnergy p (dyadicTime T₀ j)

/-- `T_j⁻¹ 𝔼 Σ_z π_z Σ_{x ∈ P_z} m_x |v_j(x) - b|²` for a random variable `b`. -/
def spread (π : (Fin d → ℤ) → ℝ) (j : ℕ) (b : Sample d S → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dyadicTime T₀ j)⁻¹ * ∫⁻ x, ∑' z, ENNReal.ofReal (π z *
    faceSum z fun y => E.mass x y * (E.increment p T₀ j x y - b x) ^ 2) ∂E.law

/-- `Var F_π(t)` in `[0, ∞]`, `F_π(t) = Σ_z π_z Σ_{P_z} m φ_t`. -/
def averageVar (π : (Fin d → ℤ) → ℝ) (t : ℝ) : ℝ≥0∞ := evariance (E.massAverage p t π) E.law

/-- The maximum `H_{0,k}` of the weights at distance at most `k` from the cell `C_0`. -/
def nearWeight (k : ℕ) (x : Sample d S) : ℝ≥0∞ :=
  (latticeBox k 0).sup fun z => ENNReal.ofReal (E.weights x z)

end WalkEnv

/-- Deterministic weights of finite support and sum one. -/
structure IsAverageWeight {d : ℕ} (π : (Fin d → ℤ) → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ π z
  finite : π.support.Finite
  sum : ∑' z, π z = 1

/-- The hypotheses (OSC), (VAR), (EXP), (SMALL) of (6.14)-abs for the weights `π i j` and the
numbers `O i j`, `Ξ i j`, `η i`. -/
structure IsIterationData {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (p : Vec d)
    (T₀ : ℝ) (N : ℕ) (s : ℕ → ℝ) (π : ℕ → ℕ → (Fin d → ℤ) → ℝ) (O Ξ : ℕ → ℕ → ℝ) (η : ℕ → ℝ) :
    Prop where
  weight : ∀ i < N, ∀ j, IsAverageWeight (π i j)
  nonneg : ∀ i < N, ∀ j, 0 ≤ O i j ∧ 0 ≤ Ξ i j ∧ 0 ≤ η i
  osc : ∀ i < N, ∀ (J : ℕ) (M : ℝ), 1 ≤ M →
    (∀ l ≤ J, E.corrLevel p T₀ l ≤ ENNReal.ofReal (M * 2 ^ (-(s i * l))) * E.energyMax p T₀ J) →
    ∀ j ≤ J, ∃ b : Sample d S → ℝ, Measurable b ∧ MemLp b 2 E.law ∧
      E.spread p T₀ (π i j) j b ≤ ENNReal.ofReal (M * O i j) * E.energyMax p T₀ J
  var : ∀ i < N, ∀ j,
    ENNReal.ofReal (dyadicTime T₀ j)⁻¹ * E.averageVar p (π i j) (dyadicTime T₀ j) ≤
    ENNReal.ofReal (Ξ i j) * E.slopeEnergy p (dyadicTime T₀ j)
  var_pred : ∀ i < N, ∀ j, ENNReal.ofReal (dyadicTime T₀ (j + 1))⁻¹ *
      E.averageVar p (π i (j + 1)) (dyadicTime T₀ j) ≤
    ENNReal.ofReal (Ξ i (j + 1)) * E.slopeEnergy p (dyadicTime T₀ j)
  exp : ∀ i < N, ∀ j : ℕ, O i j + 4 * Ξ i j ≤ η i * 2 ^ (-(s (i + 1) * j))
  small : IsBootSmall N s η

/-- The conclusions 1-4 of (6.14)-abs for the limit voltage `u`, `σ = s_n`. The constants are: `c`
in the bound for `|p|²`, `cw a r k δ` in the bounds with weights, and `c₄`, `δ₁` in the higher
moment. Items 2 and 3 are read with `e = 𝒟(u)`. -/
structure IsIterationLimit {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S)
    (K U σ T₀ : ℝ) (p : Vec d) (c : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (δ₁ c₄ : ℝ)
    (u : Sample d S → Contact d n → ℝ) : Prop where
  measurable : ∀ y, Measurable fun x => u x y
  stationary : HasStationaryDiff E.law fun x y => u x y - vecDot p y.point
  tendsto : ∀ y y', Tendsto (fun j => ∫⁻ x, ENNReal.ofReal
    ((E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y' -
      (u x y - u x y')) ^ 2) ∂E.law)
    atTop (𝓝 0)
  isSolution : E.IsSolution U p u
  op_eq_zero : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (u x) y = 0
  energy_lt_top : E.meanEnergy u < ∞
  energy_le : ∀ j, E.slopeEnergy p (dyadicTime T₀ j) ≤ 3 * E.meanEnergy u
  decay : ∀ j, E.corrLevel p T₀ j +
      E.meanEnergy (fun x y => E.volt p (dyadicTime T₀ j) x y - u x y) ≤
    ENNReal.ofReal (2 ^ (-(σ * j))) * E.meanEnergy u
  slope_le : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ c * U) * E.meanEnergy u
  weighted : ∀ (a r δ : ℝ) (k : ℕ), 0 < a → a < σ → 1 ≤ r → 0 < δ →
    (∀ j, ∫⁻ x, E.nearWeight k x ^ r *
        (ENNReal.ofReal
            (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) +
          ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
            faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ cw a r k δ * U ^ δ * 2 ^ (-(a * j))) * E.meanEnergy u) ∧
    ∫⁻ x, E.nearWeight k x ^ r * ENNReal.ofReal (cellE (E.field x) 0 (u x)) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ cw a r k δ * U ^ δ) * E.meanEnergy u
  higher : E.meanEnergy u ≠ 0 →
    ∫⁻ x, (ENNReal.ofReal (cellE (E.field x) 0 (u x)) / E.meanEnergy u) ^ (1 + δ₁) ∂E.law ≤
      ENNReal.ofReal ((2 * K * U) ^ c₄)

end

end HDHC
