module

public import HDHC.Defs.Walk.Space
public import HDHC.Defs.Walk.Companion

/-!
# The reversed field

Helper for `AdjointFar.Stmt`: a speed mass stays one for the transposed maps. For the network field
this is `IsNetworkField.transpose`.
-/

public section

open Matrix

namespace HDHC.T4

variable {d n : ℕ}

theorem speedMass_reverse {c : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (h : IsSpeedMass c k A H m) :
    IsSpeedMass c k (fun z => (A z)ᵀ) H m where
  area_le := h.area_le
  mass_le := h.mass_le
  plates := h.plates_transpose
  plates_transpose := by simpa only [transpose_transpose] using h.plates

end HDHC.T4
