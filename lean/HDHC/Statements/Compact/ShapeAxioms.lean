module

public import HDHC.Defs.Compact.Level

/-!
# The shape axioms
-/

@[expose] public section


namespace HDHC

/-- C1a: there are numbers `E₀(e, c)`, nondecreasing in `c`, with the shape axioms 1-5. -/
def ShapeAxioms.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase), 3 ≤ d → 2000 ≤ 𝔟.compare → ∃ E₀, IsThreshold d 𝔟 E₀

end HDHC
