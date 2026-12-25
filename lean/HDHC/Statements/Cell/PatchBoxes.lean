module

public import HDHC.Defs.Cell.Patch

/-!
# Boxes that enclose the patches
-/

@[expose] public section


namespace HDHC

/-- For a `(κ, N)`-family at side `r` there are boxes `O_i` as in `IsPatchCover`, with a number
`N'` that depends on `d` and `κ` only. They lie in the balls `B(y_i, 10 d κ r)`, which gives the
overlap. -/
def PatchBoxes.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ κ : ℝ, 1 ≤ κ → ∃ N' : ℕ, ∀ (N k : ℕ) (z : Fin d → ℤ) (ι : Type) [Fintype ι]
    (ψ : ι → Vec d → ℝ) (y : ι → Vec d), IsPatchFamily (unitCell z) κ N (mesh k) ψ y →
      ∃ O : ι → Box d, IsPatchCover (unitCell z) N N' (mesh k) ψ O

end HDHC
