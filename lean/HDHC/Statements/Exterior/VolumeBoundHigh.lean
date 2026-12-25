module

public import HDHC.Defs.Exterior.Class

/-!
# The bound (9.3) for d ≥ 5
-/

@[expose] public section

namespace HDHC

/-- E24a: for `d ≥ 5` the bound (9.3) holds for all levels. The volume `l^d det A_W` of the
ellipsoid is large enough in C18.2; for `U ≤ (2K)^C` it is C18.1. The kernels are in `𝔎_{h+1}`, `h =
m₀ + d + 1`. -/
def VolumeBoundHigh.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ), 5 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → 2 ≤ m₀ → CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀ →
    HasVarianceBound d 𝔟 E₀ (LevelClass.all d) (m₀ + d + 2)

end HDHC
