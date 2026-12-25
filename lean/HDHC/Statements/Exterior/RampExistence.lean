module

public import HDHC.Defs.Exterior.Trial

/-!
# Ramps
-/

@[expose] public section


namespace HDHC

/-- X4: ramps exist, with constants that depend on the dimension only. The ramp is the product over
the `2d` faces of one smooth function of the distance to the face divided by `a`. If the cube is so
small that `innerBox z₀ L (2a)` is empty, zero is allowed. -/
def RampExistence.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ M : ℕ → ℝ, ∀ (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ), 0 < a →
    ∃ r, IsRamp z₀ L a M r

end HDHC
