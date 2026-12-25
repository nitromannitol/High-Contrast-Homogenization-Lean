import HDHCPlane.Defs.Boundary

/-!
# The cut-off functions exist

Inputs: mollification (Mathlib).
-/

namespace HDHC.Plane

/-- There is a numerical constant `C` such that the functions `t` and `η` exist for every `L ≥ 5`.
In the text `t` is the mollification of `max(2, dist)` at scale `1/2`. -/
def Cutoffs.Stmt : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 5 ≤ L → ∃ t η : Vec 2 → ℝ, IsCutoff C L t η

end HDHC.Plane
