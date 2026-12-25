module

public import HDHC.Defs.Walk.Chain

/-!
# The number of visited cells, for an abstract family of plates

The geometry enters only through the functions `h_z`: they are one on `P_z = {cell = z}`, at most
`c₀` of them are not zero at a given terminal, and `2 Σ_z Γ(h_z) ≤ m`, which is (M2) of D5.5.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- (5.5). The first two clauses bound the number `|𝓡_t|` of visited cells uniformly in the start,
with explicit constants. They come from `HittingBound` for `D = P_z`. The last clause is for `q ≥ 1`
successive lifetimes: the first moment, the tail, and the bound summed over the starts with the
mass. For `q = 0` the path is empty but still visits the cell of its start, so `q ≥ 1` is needed. In
the tail the shift `⌈log₂ q⌉` is replaced by the larger `q`; the constant depends on `c₀` and `q`. -/
def VisitedCells.Stmt : Prop :=
  ∀ (ι V I : Type) [Countable ι] [Countable V] [Countable I] (W : KilledWalk ι V),
    W.IsAdmissible → 1 ≤ W.time →
    ∀ (cell : V → I) (h : I → V → ℝ) (c₀ : ℝ), IsPlateFamily W cell h c₀ →
      (∀ x, ∑' z, W.prob x {l | z ∈ WalkPath.visited cell x l} ≤ ENNReal.ofReal (c₀ + W.time)) ∧
      (∀ (x : V) (n : ℕ),
        W.prob x {l | n * ⌈2 * (c₀ + W.time)⌉₊ < (WalkPath.visited cell x l).ncard} ≤
          (1 / 2) ^ n) ∧
      ∀ q : ℕ, 1 ≤ q →
        (∀ x, ∑' z, W.lexpectLifetimes q x ({l | z ∈ WalkPath.visited cell x l}.indicator 1) ≤
          ENNReal.ofReal (q * (c₀ + W.time))) ∧
        (∀ (x : V) (n : ℕ),
          W.lexpectLifetimes q x ({l | q * (n + q) * ⌈2 * (c₀ + W.time)⌉₊ <
            (WalkPath.visited cell x l).ncard}.indicator 1) ≤ (1 / 2) ^ n) ∧
        ∀ z : I,
          ∑' x, ENNReal.ofReal (W.mass x) * W.lexpectLifetimes q x
              ({l | z ∈ WalkPath.visited cell x l}.indicator 1) ≤
            q * (massNormSq W.mass (h z) + ENNReal.ofReal (2 * W.time) * W.net.energySum (h z))

end HDHC
