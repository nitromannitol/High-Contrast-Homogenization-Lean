module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Basic

/-!
# The discrete chain with holding and geometric killing

* `V` is a countable set of terminals and `ι` a countable set of cells. A network is given by its
  rates `j_c(x, y)`, `c : ι`.
* The killed path is an element of a countable type: the list of its steps. A step is a pair
  `(c, y)`: a jump to `y` through the cell `c`, or, if `c` is `none`, the walk stays where it is.
  The number `N` of steps is the length of the list. So the law of the killed walk from `x` is a
  weight on lists, an expectation is a sum, and there is no measure on infinite paths.
* No estimate depends on the clock rate `κ`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

noncomputable section

/-! ## Networks on a countable set -/

/-- The rates `j_c(x, y)` of the cells `c` between terminals. -/
structure RateNetwork (ι V : Type*) where
  rate : ι → V → V → ℝ≥0

namespace RateNetwork

variable {ι V : Type*}

/-- The network with reversed rates, `𝖠^T`. -/
def transpose (L : RateNetwork ι V) : RateNetwork ι V := ⟨fun c x y => L.rate c y x⟩

/-- `𝖠(x, x)`, the sum of all rates out of `x`. -/
def totalRate (L : RateNetwork ι V) (x : V) : ℝ≥0∞ := ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ≥0∞)

/-- At every terminal only finitely many rates, in and out, are not zero; no rate from a terminal to
itself; and the rates out and in have the same sum (balance). -/
structure IsRegular (L : RateNetwork ι V) : Prop where
  finite_out : ∀ x, {e : ι × V | L.rate e.1 x e.2 ≠ 0}.Finite
  finite_in : ∀ x, {e : ι × V | L.rate e.1 e.2 x ≠ 0}.Finite
  rate_self : ∀ c x, L.rate c x x = 0
  balance : ∀ x, L.totalRate x = L.transpose.totalRate x

/-- `𝖠v(x) = Σ_c Σ_y j_c(x, y) (v(x) - v(y))`. The sum is finite for a regular network. -/
def op (L : RateNetwork ι V) (v : V → ℝ) (x : V) : ℝ :=
  ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) * (v x - v e.2)

/-- `Γ_L(h)(x) = ½ Σ_y j(x, y) (h(x) - h(y))²`. -/
def gamma (L : RateNetwork ι V) (h : V → ℝ) (x : V) : ℝ :=
  1 / 2 * ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2

/-- The energy `E_c(v) = ½ Σ_{x, y} j_c(x, y) (v(x) - v(y))²` of one cell, in `[0, ∞]`. -/
def cellEnergy (L : RateNetwork ι V) (c : ι) (v : V → ℝ) : ℝ≥0∞ :=
  ∑' p : V × V, ENNReal.ofReal (1 / 2 * (L.rate c p.1 p.2 : ℝ) * (v p.1 - v p.2) ^ 2)

/-- The energy `E(v) = Σ_c E_c(v)`, in `[0, ∞]`. -/
def energySum (L : RateNetwork ι V) (v : V → ℝ) : ℝ≥0∞ := ∑' c, L.cellEnergy c v

end RateNetwork

/-- `‖v‖²_m = Σ_x m_x v(x)²`, in `[0, ∞]`. -/
def massNormSq {V : Type*} (m v : V → ℝ) : ℝ≥0∞ := ∑' x, ENNReal.ofReal (m x * v x ^ 2)

/-! ## Killed paths -/

/-- One step of the chain: `(some c, y)` is a jump to `y` through the cell `c`, and `(none, x)`
means that the chain stays at `x`. -/
abbrev WalkStep (ι V : Type*) := Option ι × V

namespace WalkPath

variable {ι V : Type*}

/-- The last position `X_N` of a path that starts at `x`. -/
def endpoint : V → List (WalkStep ι V) → V
  | x, [] => x
  | _, s :: l => endpoint s.2 l

/-- The positions `X_0, X_1, …, X_N`. -/
def positions (x : V) (l : List (WalkStep ι V)) : List V := x :: l.map Prod.snd

/-- The steps of the reversed path, which starts at `endpoint x l`. -/
def reverse : V → List (WalkStep ι V) → List (WalkStep ι V)
  | _, [] => []
  | x, s :: l => reverse s.2 l ++ [(s.1, x)]

/-- The set of indices `cell X_i`, `0 ≤ i ≤ N`; for `cell x = z` on `P_z` this is `𝓡_t`. -/
def visited {I : Type*} (cell : V → I) (x : V) (l : List (WalkStep ι V)) : Set I :=
  {z | ∃ y ∈ positions x l, cell y = z}

/-- The sum `Σ_{i=0}^N g(X_i)`. -/
def occupation (g : V → ℝ) (x : V) (l : List (WalkStep ι V)) : ℝ := ((positions x l).map g).sum

/-- The sum over the jumps `X_{i-1} → X_i` through `c` of `l_c(X_{i-1}) - l_c(X_i)`. -/
def jumpSum (a : ι → V → ℝ) : V → List (WalkStep ι V) → ℝ
  | _, [] => 0
  | x, s :: l => s.1.elim 0 (fun c => a c x - a c s.2) + jumpSum a s.2 l

/-- The start of the trip `i` (counted from zero) of the path `L` of trips. -/
def tripStart (x : V) (L : List (List (WalkStep ι V))) (i : ℕ) : V :=
  endpoint x (L.take i).flatten

/-- There are at most `n` trips, and each one visits only cells in (cell of its start) + `Q`. -/
def IsGoodTrips {G : Type*} [AddCommGroup G] (cell : V → G) (n : ℕ) (Q : Finset G) (x : V)
    (L : List (List (WalkStep ι V))) : Prop :=
  L.length ≤ n ∧ ∀ i < L.length, ∀ z ∈ visited cell (tripStart x L i) (L.getD i []),
    z - cell (tripStart x L i) ∈ Q

end WalkPath

/-! ## The killed walk -/

/-- The data of a killed walk: a network, the mass `m`, the clock rate `κ` and the mean lifetime
`t`. -/
structure KilledWalk (ι V : Type*) where
  net : RateNetwork ι V
  mass : V → ℝ
  clock : ℝ
  time : ℝ

namespace KilledWalk

variable {ι V : Type*}

/-- The conditions of D5.6: the network is regular, `m > 0`, `t > 0`, `κ > 0` and
`κ ≥ sup_x 𝖠(x, x) / m_x`. -/
structure IsAdmissible (W : KilledWalk ι V) : Prop where
  regular : W.net.IsRegular
  mass_pos : ∀ x, 0 < W.mass x
  clock_pos : 0 < W.clock
  time_pos : 0 < W.time
  rate_le : ∀ x, W.net.totalRate x ≤ ENNReal.ofReal (W.clock * W.mass x)

/-- The reversed walk: `𝖠^T` in place of `𝖠`, the same mass. -/
def transpose (W : KilledWalk ι V) : KilledWalk ι V := { W with net := W.net.transpose }

/-- `θ = κ / (κ + μ)`, `μ = 1/t`: the probability of one more step. -/
def theta (W : KilledWalk ι V) : ℝ := W.clock / (W.clock + 1 / W.time)

open Classical in
/-- The transition probability: a jump to `y` through `c` has probability `j_c(x, y) / (κ m_x)`, and
the chain stays with the remaining probability. -/
def stepWeight (W : KilledWalk ι V) (x : V) : WalkStep ι V → ℝ≥0∞
  | (some c, y) => W.net.rate c x y / ENNReal.ofReal (W.clock * W.mass x)
  | (none, y) =>
      if y = x then 1 - W.net.totalRate x / ENNReal.ofReal (W.clock * W.mass x) else 0

/-- The probability that the killed walk from `x` has exactly the given steps. -/
def pathWeight (W : KilledWalk ι V) : V → List (WalkStep ι V) → ℝ≥0∞
  | _, [] => ENNReal.ofReal (1 - W.theta)
  | x, s :: l => ENNReal.ofReal W.theta * W.stepWeight x s * W.pathWeight s.2 l

/-- The expectation `𝔼_x Φ` of a function with values in `[0, ∞]`. -/
def lexpect (W : KilledWalk ι V) (x : V) (Φ : List (WalkStep ι V) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' l, W.pathWeight x l * Φ l

open Classical in
/-- The probability `ℙ_x(A)`. -/
def prob (W : KilledWalk ι V) (x : V) (A : Set (List (WalkStep ι V))) : ℝ≥0∞ :=
  W.lexpect x fun l => if l ∈ A then 1 else 0

/-- `𝔼_x |Φ| < ∞`. -/
def Integrable (W : KilledWalk ι V) (x : V) (Φ : List (WalkStep ι V) → ℝ) : Prop :=
  W.lexpect x (fun l => ENNReal.ofReal |Φ l|) < ∞

/-- The expectation `𝔼_x Φ` of a real function; meaningful if `W.Integrable x Φ`. -/
def expect (W : KilledWalk ι V) (x : V) (Φ : List (WalkStep ι V) → ℝ) : ℝ :=
  ∑' l, (W.pathWeight x l).toReal * Φ l

/-- The resolvent `R_t g(x) = 𝔼_x g(X_N)`, D5.7. -/
def resolvent (W : KilledWalk ι V) (g : V → ℝ) (x : V) : ℝ :=
  W.expect x fun l => g (WalkPath.endpoint x l)

/-- The resolvent on functions with values in `[0, ∞]`. -/
def lresolvent (W : KilledWalk ι V) (g : V → ℝ≥0∞) (x : V) : ℝ≥0∞ :=
  W.lexpect x fun l => g (WalkPath.endpoint x l)

/-- The probability of the steps of `q` successive independent lifetimes; each one starts where the
one before ended. The weight is zero on lists of another length. -/
def lifetimesWeight (W : KilledWalk ι V) : ℕ → V → List (List (WalkStep ι V)) → ℝ≥0∞
  | 0, _, [] => 1
  | 0, _, _ :: _ => 0
  | _ + 1, _, [] => 0
  | q + 1, x, l :: L => W.pathWeight x l * W.lifetimesWeight q (WalkPath.endpoint x l) L

/-- The expectation over `q` successive lifetimes, for functions with values in `[0, ∞]`. The
functions see all steps, joined to one list. -/
def lexpectLifetimes (W : KilledWalk ι V) (q : ℕ) (x : V)
    (Φ : List (WalkStep ι V) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' L : List (List (WalkStep ι V)), W.lifetimesWeight q x L * Φ L.flatten

/-- The expectation over `g` successive lifetimes of mean `t₀`, where `g ≥ 1` is geometric:
`ℙ(g = q + 1) = p (1 - p)^q`, `p = t₀ / t`. The function sees the list of the trips. -/
def tripExpect (W : KilledWalk ι V) (t₀ : ℝ) (x : V)
    (Φ : List (List (WalkStep ι V)) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' q : ℕ, ENNReal.ofReal (t₀ / W.time * (1 - t₀ / W.time) ^ q) *
    ∑' L, ({ W with time := t₀ } : KilledWalk ι V).lifetimesWeight (q + 1) x L * Φ L

/-- `(κ + μ)⁻¹ Σ_{i=0}^N g(X_i)`, the time integral of `g` along the path, D5.6. -/
def timeIntegral (W : KilledWalk ι V) (g : V → ℝ) (x : V) (l : List (WalkStep ι V)) : ℝ :=
  (W.clock + 1 / W.time)⁻¹ * WalkPath.occupation g x l

/-! ## The mark of a path -/

/-- The functional `𝓕 = Σ_c 𝖠_c^T l_c + k` as a function on the terminals, for the data `l_c`, `k`,
where `𝖠_c` is the network of the **forward** walk. So for the walk `W` of the mark, which is the
reversed one, `𝓕(x) = Σ_c Σ_y j^W_c(x, y) (l_c(x) - l_c(y)) + k(x)`. -/
def markSource (W : KilledWalk ι V) (a : ι → V → ℝ) (k : V → ℝ) (x : V) : ℝ :=
  ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * (a e.1 x - a e.1 e.2) + k x

/-- The mark `Z` of (6.13). In the paper `k(x) = Σ_{C ∋ x} k_C(x) / √U`. -/
def mark (W : KilledWalk ι V) (a : ι → V → ℝ) (k : V → ℝ) (x : V)
    (l : List (WalkStep ι V)) : ℝ :=
  WalkPath.jumpSum a x l + W.timeIntegral (fun y => k y / W.mass y) x l

/-- The solution `w = t R_t (m⁻¹ 𝓕)` of D6.2, for the walk of the mark. -/
def markMean (W : KilledWalk ι V) (a : ι → V → ℝ) (k : V → ℝ) (x : V) : ℝ :=
  W.time * W.resolvent (fun y => W.markSource a k y / W.mass y) x

end KilledWalk

/-! ## Plates -/

/-- The hypotheses on the plates `h_z`: `0 ≤ h_z ≤ 1`, `h_z = 1` on `P_z`, `h_z 𝖠h_z ≥ 0`, at most
`c₀` plates are not zero at a given terminal, and `2 Σ_z Γ(h_z) ≤ m`. -/
structure IsPlateFamily {ι V I : Type*} (W : KilledWalk ι V) (cell : V → I) (h : I → V → ℝ)
    (c₀ : ℝ) : Prop where
  nonneg : ∀ z x, 0 ≤ h z x
  le_one : ∀ z x, h z x ≤ 1
  eq_one : ∀ x, h (cell x) x = 1
  mul_op_nonneg : ∀ z x, 0 ≤ h z x * W.net.op (h z) x
  finite : ∀ x, {z | h z x ≠ 0}.Finite
  card_le : ∀ x, ({z | h z x ≠ 0}.ncard : ℝ) ≤ c₀
  gamma_le : ∀ x, ∑' z, ENNReal.ofReal (2 * W.net.gamma (h z) x) ≤ ENNReal.ofReal (W.mass x)

end

end HDHC
