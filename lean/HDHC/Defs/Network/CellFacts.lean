module

public import HDHC.Defs.Network.Facts

/-!
# The bounds (4.2) are monotone in their constants
-/

@[expose] public section

open Matrix

namespace HDHC

variable {d n : ℕ}

theorem HasCellBounds.mono {U c c' M M' : ℝ} {A : CellMap d n} (h : HasCellBounds U c M A)
    (hA : IsNetwork A) (hU : 0 ≤ U) (hc : c ≤ c') (hM : M ≤ M') : HasCellBounds U c' M' A where
  mean v := (h.mean v).trans (by have := hA.energy_nonneg v; gcongr)
  voltage ℓ b hb hℓ := (h.voltage ℓ b hb hℓ).trans (by gcongr)
  product ℓ v b s hb hℓ hs := (h.product ℓ v b s hb hℓ hs).trans (by
    have := hA.energy_nonneg v
    have := areaNormSq_nonneg v
    gcongr)
  comm ℓ v w b hb hℓ := (h.comm ℓ v w b hb hℓ).trans (by gcongr)

end HDHC
