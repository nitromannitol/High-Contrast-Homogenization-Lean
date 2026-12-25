module

public import HDHC.Defs.Cell.RefinedNodes
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The further vertices of a level tree
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The levels below a vertex at level `U₀` with the network `Λ`. For `d = 4` this is applied to
the networks of `CellNetworks.Stmt`. If `Λ` and the weight `H` are functions of the field in the
cell, and `Λ` is in the class with the constant `C H^C` on a set `G` of fields, there are maps `net
p` for the paths `p` of levels below `U₀`, functions of the field in the cell, `net [] = Λ`, in the
class with constants `c_k H^{c_k}` on `G` at the end of a path with `k` steps, and (4.3) holds at
each step with the constant 2000. The map of a path does not depend on the other paths. -/
def LevelsBelow.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ C : ℝ, 1 ≤ C → ∃ c : ℕ → ℝ, (∀ k, 1 ≤ c k) ∧
    ∀ (n : ℕ) (U₀ : ℝ), 1 ≤ U₀ → ∀ (H : CoeffSpace d → ℝ) (Λ : CoeffSpace d → CellMap d n)
      (G : Set (CoeffSpace d)), Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] H →
      Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] Λ → (∀ a, 1 ≤ H a) →
      (∀ a ∈ G, InClass (√U₀) (C * H a ^ C) (Λ a)) →
        ∃ net : List ℝ → CoeffSpace d → CellMap d n, net [] = Λ ∧
          (∀ p, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (net p)) ∧
          ∀ a ∈ G, ∀ p : List ℝ, IsLevelPath U₀ p →
            InClass (√(pathLevel U₀ p)) (c p.length * H a ^ c p.length) (net p a) ∧
            ∀ U : ℝ, 1 ≤ U → U < pathLevel U₀ p →
              IsCompared 2000 U (pathLevel U₀ p) (net (U :: p) a) (net p a)

end HDHC
