module

public import HDHC.Defs.Walk.Chain

/-!
# The mark of a path
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- (6.13). `W` is the walk on which the mark is formed, in the paper the reversed walk. The data
are functions `a c = l_c` on the terminals and a function `k`, both finite in the sense that only
finitely many jumps have `l_c(x) ≠ l_c(y)` and only finitely many terminals have `k ≠ 0`. The mark
has the mean `w`, and `Σ_x m_x 𝔼_x Z² + (t / (κ + μ)) Σ_x k(x)² / m_x = 2 t (Σ_c E_c(w - l_c) + μ
‖w‖²_m)`, with both sides finite. In particular the mean square is at most the right side; this is
all that is used. In continuous time the second term on the left is absent. The last clause: the
mark is zero on a path that makes no jump through a cell `c` with `l_c(X_{i-1}) ≠ l_c(X_i)` and
visits no terminal with `k ≠ 0`. This holds in particular if the path visits no terminal of a cell
in which the data are not zero. -/
def WalkMark.Stmt : Prop :=
  ∀ (ι V : Type) [Countable ι] [Countable V] (W : KilledWalk ι V), W.IsAdmissible →
    ∀ (a : ι → V → ℝ) (k : V → ℝ),
      {e : ι × V × V | W.net.rate e.1 e.2.1 e.2.2 ≠ 0 ∧ a e.1 e.2.1 ≠ a e.1 e.2.2}.Finite →
      k.support.Finite →
      (∀ x, W.Integrable x (W.mark a k x) ∧ W.expect x (W.mark a k x) = W.markMean a k x) ∧
      ∑' x, ENNReal.ofReal (W.mass x) *
            W.lexpect x (fun l => ENNReal.ofReal (W.mark a k x l ^ 2)) +
          ENNReal.ofReal (W.time / (W.clock + 1 / W.time)) *
            ∑' x, ENNReal.ofReal (k x ^ 2 / W.mass x) =
        ENNReal.ofReal (2 * W.time) *
          (∑' c, W.net.cellEnergy c (fun x => W.markMean a k x - a c x) +
            ENNReal.ofReal (1 / W.time) * massNormSq W.mass (W.markMean a k)) ∧
      ∑' c, W.net.cellEnergy c (fun x => W.markMean a k x - a c x) +
        ENNReal.ofReal (1 / W.time) * massNormSq W.mass (W.markMean a k) < ∞ ∧
      ∀ (x : V) (l : List (WalkStep ι V)),
        (∀ (l₁ l₂ : List (WalkStep ι V)) (c : ι) (y : V), l = l₁ ++ (some c, y) :: l₂ →
          a c (WalkPath.endpoint x l₁) = a c y) →
        (∀ y ∈ WalkPath.positions x l, k y = 0) → W.mark a k x l = 0

end HDHC
