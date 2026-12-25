module

public import HDHC.Defs.Cell.Boundary

/-!
# Uniqueness of traces and normal traces

Used without a statement. Ruling:
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The trace of `u` depends only on the class of `u`, and is unique almost everywhere for the
surface measure. So is the normal trace of a field, also when it is defined off a part `Γ` of the
boundary that is closed up to a null set. Conversely a function equal to a trace almost everywhere
is a trace. -/
def TraceUnique.Stmt : Prop :=
  ∀ (d : ℕ) (O : Box d), O.IsNondegenerate →
    (∀ (u v : H1Function O.toSet) (g h : Vec d → ℝ), IsTrace O u g → IsTrace O v h →
      u.toFun =ᵐ[volume.restrict O.toSet] v.toFun → g =ᵐ[O.surface] h) ∧
    (∀ (u v : H1Function O.toSet) (g h : Vec d → ℝ), IsTrace O u g →
      u.toFun =ᵐ[volume.restrict O.toSet] v.toFun → g =ᵐ[O.surface] h → IsTrace O v h) ∧
    (∀ (i j : Vec d → Vec d) (b c : Vec d → ℝ), IsNormalTrace O i b → IsNormalTrace O j c →
      i =ᵐ[volume.restrict O.toSet] j → b =ᵐ[O.surface] c) ∧
    ∀ (Γ : Set (Vec d)) (i j : Vec d → Vec d) (b c : Vec d → ℝ),
      O.surface (closure Γ \ Γ) = 0 →
        IsNormalTraceOff O Γ i b → IsNormalTraceOff O Γ j c →
          i =ᵐ[volume.restrict O.toSet] j → b =ᵐ[O.surface.restrict Γᶜ] c

end HDHC
