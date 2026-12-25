module

public import HDHC.Defs.Compact.Fields

/-!
# TAIL(1/2) for d ≥ 4
-/

@[expose] public section


namespace HDHC

/-- C8. The kernels need two derivatives, so `h ≥ 1`. For `d = 3` the statement `StartTail` takes
its place. -/
def TailFour.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (h : ℕ) (c : ℝ), 4 ≤ d → 1 ≤ h → 1 ≤ c → HasTail d 𝔟 h (1 / 2) c

end HDHC
