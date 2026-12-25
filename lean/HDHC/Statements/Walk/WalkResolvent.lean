module

public import HDHC.Defs.Walk.Chain

/-!
# The resolvent of the killed walk
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- The function `R_t g(x) = 𝔼_x g(X_N)` solves `(𝖠 + μ m) R_t g = μ m g`, for every `g` with
`𝔼_x |g(X_N)| < ∞` for all `x`; for bounded `g` it is the only bounded solution; it does not depend
on the clock rate; and the expected time integral of `g` is `t R_t g`. -/
def WalkResolvent.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    (∀ g : V → ℝ, (∀ x, W.lresolvent (fun y => ENNReal.ofReal |g y|) x < ∞) → ∀ x,
      W.net.op (W.resolvent g) x + 1 / W.time * W.mass x * W.resolvent g x =
        1 / W.time * W.mass x * g x) ∧
    (∀ g v : V → ℝ, (∃ b, ∀ x, |g x| ≤ b) → (∃ b, ∀ x, |v x| ≤ b) →
      (∀ x, W.net.op v x + 1 / W.time * W.mass x * v x = 1 / W.time * W.mass x * g x) →
        v = W.resolvent g) ∧
    (∀ κ' : ℝ, ({ W with clock := κ' } : KilledWalk ι V).IsAdmissible → ∀ g : V → ℝ≥0∞,
      ({ W with clock := κ' } : KilledWalk ι V).lresolvent g = W.lresolvent g) ∧
    (∀ (g : V → ℝ≥0∞) (x : V),
      W.lexpect x (fun l => ((WalkPath.positions x l).map g).sum) =
        ENNReal.ofReal ((W.clock + 1 / W.time) * W.time) * W.lresolvent g x) ∧
    ∀ g : V → ℝ, ∀ x, W.lresolvent (fun y => ENNReal.ofReal |g y|) x < ∞ →
      W.Integrable x (W.timeIntegral g x) ∧
        W.expect x (W.timeIntegral g x) = W.time * W.resolvent g x

end HDHC
