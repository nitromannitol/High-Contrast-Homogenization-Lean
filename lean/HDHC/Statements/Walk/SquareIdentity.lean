module

public import HDHC.Defs.Walk.Chain

/-!
# The square identity
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- `⟨g, Γ_{L^T}(v) - v L^T v⟩ = -½ ⟨v², L g⟩ = ⟨v², Γ_L(h) - (h - a) L h⟩` for `g = (h - a)²`. One
of the functions `v`, `h - a` has finite support; then all sums are finite. If `(h - a) L h ≥ 0`
where `v ≠ 0`, the first sum is at most `⟨v², Γ_L(h)⟩`, which is the inequality of the paper; if the
product is zero there, it is equal to it. -/
def SquareIdentity.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (L : RateNetwork ι V), L.IsRegular →
    ∀ (h v : V → ℝ) (a : ℝ), v.support.Finite ∨ (fun x => h x - a).support.Finite →
      (∑' x, (h x - a) ^ 2 * (L.transpose.gamma v x - v x * L.transpose.op v x) =
        -(1 / 2) * ∑' x, v x ^ 2 * L.op (fun y => (h y - a) ^ 2) x) ∧
      -(1 / 2) * ∑' x, v x ^ 2 * L.op (fun y => (h y - a) ^ 2) x =
        ∑' x, v x ^ 2 * (L.gamma h x - (h x - a) * L.op h x) ∧
      ((∀ x, v x ≠ 0 → 0 ≤ (h x - a) * L.op h x) →
        ∑' x, (h x - a) ^ 2 * (L.transpose.gamma v x - v x * L.transpose.op v x) ≤
          ∑' x, v x ^ 2 * L.gamma h x) ∧
      ((∀ x, v x ≠ 0 → (h x - a) * L.op h x = 0) →
        ∑' x, (h x - a) ^ 2 * (L.transpose.gamma v x - v x * L.transpose.op v x) =
          ∑' x, v x ^ 2 * L.gamma h x)

end HDHC
