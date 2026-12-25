import HDHCPlane.Defs.Ellipse

/-!
# Stream functions

It is used in the proof of `Data.Stmt`, where the stream functions of `W_{e_1}` and `W_{e_2}` are
part of the data.

Inputs: mollification, closed 1-forms (Mathlib).
-/

open MeasureTheory

namespace HDHC.Plane

/-- A field `g ∈ L²_loc(ℝ²; ℝ²)` with `div g = 0` is `R ∇σ` for a function `σ ∈ H¹_loc(ℝ²)`. (The
text adds that `σ` is unique up to a constant. This is not used: the averages do not depend on the
choice.) -/
def StreamFunction.Stmt : Prop :=
  ∀ g : Vec 2 → Vec 2,
    (∀ K : Set (Vec 2), IsCompact K → MemLp g 2 (volume.restrict K)) →
    (∀ φ : Vec 2 → ℝ, IsLocalTest Set.univ φ → ∫ x, vecDot (g x) (grad φ x) = 0) →
      ∃ (σ : Vec 2 → ℝ) (dσ : Vec 2 → Vec 2), IsH1Loc Set.univ σ dσ ∧
        g =ᵐ[volume] fun x => matVecMul rot (dσ x)

end HDHC.Plane
