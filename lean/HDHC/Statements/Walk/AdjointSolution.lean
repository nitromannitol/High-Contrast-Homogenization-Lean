module

public import HDHC.Defs.Walk.Chain

/-!
# The solution of the massive equation with a source of finite support

The polynomial moments of `w` and part (c) need the geometry and are in a statement of their own. -/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- For `g` of finite support, `w = t R_t (m⁻¹ g)` solves `(𝖠 + μ m) w = g`; it is bounded, in
`ℓ¹(m)` and in `ℓ²(m)`, it is the only solution in `ℓ²(m)`, and `E(w) + μ ‖w‖²_m = ⟨g, w⟩`. In the
paper this is used for the reversed walk. -/
def AdjointSolution.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    ∀ g : V → ℝ, g.support.Finite →
      let w := fun x => W.time * W.resolvent (fun y => g y / W.mass y) x
      (∀ x, W.net.op w x + 1 / W.time * W.mass x * w x = g x) ∧
      (∃ b, ∀ x, |w x| ≤ b) ∧
      ∑' x, ENNReal.ofReal (W.mass x * |w x|) < ∞ ∧
      massNormSq W.mass w < ∞ ∧
      (∀ v : V → ℝ, massNormSq W.mass v < ∞ →
        (∀ x, W.net.op v x + 1 / W.time * W.mass x * v x = g x) → v = w) ∧
      W.net.energySum w + ENNReal.ofReal (1 / W.time) * massNormSq W.mass w =
        ENNReal.ofReal (∑' x, g x * w x)

end HDHC
