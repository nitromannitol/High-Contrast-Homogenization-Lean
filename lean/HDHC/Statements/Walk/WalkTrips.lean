module

public import HDHC.Defs.Walk.Chain
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# One lifetime as a geometric number of shorter ones
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise

namespace HDHC

/-- (5.5)-trips. `W` has the mean lifetime `t`, and `1 ≤ t₀ ≤ t`; `W.tripExpect t₀ x Φ` is the
expectation over a number `g` of successive lifetimes of mean `t₀`, where `g ≥ 1` is geometric with
the parameter `p = t₀ / t`. Clause 1: the joined trips are the walk `W`. Clause 2: the start of trip
`i` (counted from zero) has the density `(1 - p)^i` with respect to `m`. Clause 3: the tail of `g`.
Clause 4: the event `IsGoodTrips n Q` that there are at most `n` trips and each one visits only
cells in (cell of its start) + `Q`; the sums over the exceptional starts and over the visits near a
cell. The index set of the cells is any countable commutative group. -/
def WalkTrips.Stmt : Prop :=
  ∀ (ι V G : Type) [Countable ι] [Countable V] [Countable G] [AddCommGroup G] [DecidableEq G]
    (W : KilledWalk ι V), W.IsAdmissible → ∀ t₀ : ℝ, 1 ≤ t₀ → t₀ ≤ W.time →
    let W₀ : KilledWalk ι V := { W with time := t₀ }
    let p := t₀ / W.time
    let M : V → ℝ≥0∞ := fun x => ENNReal.ofReal (W.mass x)
    (∀ x (Φ : List (WalkStep ι V) → ℝ≥0∞),
      W.tripExpect t₀ x (fun L => Φ L.flatten) = W.lexpect x Φ) ∧
    (∀ (i : ℕ) (Ψ : V → List (WalkStep ι V) → ℝ≥0∞),
      ∑' x, M x * W.tripExpect t₀ x (fun L =>
          if i < L.length then Ψ (WalkPath.tripStart x L i) (L.getD i []) else 0) =
        ENNReal.ofReal ((1 - p) ^ i) * ∑' y, M y * W₀.lexpect y (Ψ y)) ∧
    (∀ x (n : ℕ), W.tripExpect t₀ x (fun L => if n < L.length then 1 else 0) =
        ENNReal.ofReal ((1 - p) ^ n) ∧ (1 - p) ^ n ≤ Real.exp (-(n * p))) ∧
    ∀ (cell : V → G) (Q : Finset G) (n : ℕ), 0 ∈ Q → 1 ≤ n →
      (∀ (x : V) (L : List (List (WalkStep ι V))), WalkPath.IsGoodTrips cell n Q x L →
        (WalkPath.visited cell x L.flatten).ncard ≤ n * Q.card) ∧
      (∀ B : Finset G,
        ∑' x : {x // cell x ∈ B}, M x *
            W.tripExpect t₀ x ({L | ¬ WalkPath.IsGoodTrips cell n Q x L}.indicator 1) ≤
          (∑' x : {x // cell x ∈ B}, M x) * ENNReal.ofReal ((1 - p) ^ n) +
            n * ∑' y : {y // cell y ∈ (fun C => C + Q)^[n - 1] B}, M y *
              W₀.prob y {l | ∃ z ∈ WalkPath.visited cell (y : V) l, z - cell y ∉ Q}) ∧
      ∀ (Q' : Finset G) (z : G),
        ∑' x, M x * W.tripExpect t₀ x ({L | WalkPath.IsGoodTrips cell n Q x L ∧
            ∃ z' ∈ WalkPath.visited cell x L.flatten, z - z' ∈ Q'}.indicator 1) ≤
          n * ∑' y : {y // ∃ a ∈ Q, ∃ b ∈ Q', cell y = z - a - b}, M y

end HDHC
