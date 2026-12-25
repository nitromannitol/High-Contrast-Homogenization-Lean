module

public import HDHC.Defs.Walk.Chain

/-!
# The conditional variance of the displacement, samplewise

The pointwise identity in the proof.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- For `u = R_t f` and `v = R_t f² - u²` one has `(𝖠 + μ m) v = μ m (u - f)² + 2 Γ(u)`, and
`𝔼_x |f(X_N) - f(x)|² = v(x) + (u(x) - f(x))²`. The only hypothesis on `f` is that `f(X_N)` has a
finite second moment from every start. -/
def WalkVariance.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    ∀ f : V → ℝ, (∀ x, W.lresolvent (fun y => ENNReal.ofReal (f y ^ 2)) x < ∞) →
      let u := W.resolvent f
      let v := fun x => W.resolvent (fun y => f y ^ 2) x - u x ^ 2
      (∀ x, W.net.op v x + 1 / W.time * W.mass x * v x =
        1 / W.time * W.mass x * (u x - f x) ^ 2 + 2 * W.net.gamma u x) ∧
      ∀ x, W.lexpect x (fun l => ENNReal.ofReal ((f (WalkPath.endpoint x l) - f x) ^ 2)) =
        ENNReal.ofReal (v x + (u x - f x) ^ 2)

end HDHC
