module

public import HDHC.Defs.Compact.Fields

/-!
# FLAT(13/8) for d ≥ 4
-/

@[expose] public section


namespace HDHC

/-- C7 (ii): `FirstAverages` with `l = U^{13/8}`, `T₀ ≈ U³`, `a = 9/10`, `t ≈ U^{17/4}`. For `d = 3`
the statement `StartFlat` takes its place. -/
def FlatFour.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c : ℝ), 4 ≤ d → 1 ≤ c → HasFlat d 𝔟 (13 / 8) c

end HDHC
