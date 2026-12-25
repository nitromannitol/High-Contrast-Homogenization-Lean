module

public import HDHC.Defs.Network.Price
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The class of cell maps that is preserved by a change of contrast

The conditions are written for the scaled map `P = l Λ`, as in Appendix A: `IsTestRegular l B P`.
The class `𝓡(l, B)` of maps `Λ` is `InClass l B Λ`.
-/

@[expose] public section

namespace HDHC

noncomputable section

/-- Vector voltages with `m` components, with the Euclidean norm. -/
abbrev Volt (m : ℕ) := EuclideanSpace ℝ (Fin m)

section Test

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A voltage gradient on `Q̄ × V`: at every point `x` of `Q̄`, `G(x, ·)` is the gradient of a
function of the voltage. Nothing is assumed on this function in `x`. -/
def IsVoltageGradient (G : Vec d → V → V) : Prop :=
  ∃ Φ : Vec d → V → ℝ, ∀ x ∈ closedCell d, ∀ a, HasGradientAt (Φ x) (G x a) a

/-- The test functions of (4.1) and (11): voltage gradients with Lipschitz constant at most `L` in
the voltage and `|G(x, a) - G(y, a)| ≤ κ |x - y| (δ + |a|)`. -/
structure IsTestFunction (κ L δ : ℝ) (G : Vec d → V → V) : Prop where
  isGradient : IsVoltageGradient G
  lipschitz : ∀ x ∈ closedCell d, ∀ a b, ‖G x a - G x b‖ ≤ L * ‖a - b‖
  spatial : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ a,
    ‖G x a - G y a‖ ≤ κ * eucDist x y * (δ + ‖a‖)

end Test

variable {d n : ℕ}

/-- The conditions (10)-(12) of Appendix A on a scaled map `P` at the scale `l` with the
constant `B`. The second one holds for every number `m` of components. -/
structure IsTestRegular (l B : ℝ) (P : CellMap d n) : Prop where
  isNetwork : IsNetwork P
  mean : ∀ z : Terminal d n → ℝ, areaNormSq (fun x => z x - areaMean z) ≤ B * energy P z
  test : ∀ (m : ℕ) (z : Terminal d n → Volt m) (δ : ℝ) (G : Vec d → Volt m → Volt m), 0 ≤ δ →
    IsTestFunction (B * l)⁻¹ 1 δ G →
      |pairing P (fun x => G x.point (z x)) z| ≤ 4 * (energy P z + ‖areaMean z‖ ^ 2 + δ ^ 2)

/-- The class `𝓡(l, B)` of (4.1): the map `P = l Λ` satisfies (10)-(12) at the scale `l`. -/
def InClass (l B : ℝ) (Λ : CellMap d n) : Prop := IsTestRegular l B (l • Λ)

/-! ## Levels

An auxiliary map is reached from the map at the top level `R` by finitely many reductions. It is
indexed by the list of the levels on the way, the last one first; the empty list is the map at level
`R`. A tree of levels is a set of such lists, and the maps of a vertex do not depend on the rest of
the tree. -/

/-- The level at the end of a path from the top level `R`. -/
def pathLevel (R : ℝ) : List ℝ → ℝ
  | [] => R
  | U :: _ => U

/-- The levels on the path are at least one and decrease strictly, starting below `R`. -/
def IsLevelPath (R : ℝ) : List ℝ → Prop
  | [] => True
  | U :: p => 1 ≤ U ∧ U < pathLevel R p ∧ IsLevelPath R p

end

end HDHC
