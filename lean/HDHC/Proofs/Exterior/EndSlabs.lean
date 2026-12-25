module

public import HDHC.Defs.Exterior.Cut
import Mathlib.Tactic.Linarith

/-!
# Cells near the centre are in no end slab

For a phase in one period, a cell whose coordinate along `v` is small against the number of planes
lies in a slab between two planes. For `SlabCosts` (Section 11), where the near cells must avoid
the two end slabs.
-/

public section

open MeasureTheory Matrix

namespace HDHC

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

/-- For a phase in `[0, b̂)` a cell with `|v · (z - x₀)| < (N - 1) b̂` is in neither end slab. -/
theorem slab_ne_end (hb : 0 < D.spacing) (C : ThinCut D) (h0 : 0 ≤ C.lam)
    (h1 : C.lam < D.spacing) (z : D.CutIndex C.lam C.r₀)
    (h : |D.coord z.1| < (D.planes - 1) * D.spacing) :
    ((C.slab z : Set.Icc (-(D.planes : ℤ) - 1) D.planes) : ℤ) ≠ -(D.planes : ℤ) - 1 ∧
      ((C.slab z : Set.Icc (-(D.planes : ℤ) - 1) D.planes) : ℤ) ≠ D.planes := by
  obtain ⟨h2, h3⟩ := abs_lt.1 h
  have h4 : -(D.planes : ℤ) ≤ ⌊(D.coord z.1 - C.lam) / D.spacing⌋ := by
    rw [Int.le_floor, le_div_iff₀ hb]; push_cast; linarith
  have h5 : ⌊(D.coord z.1 - C.lam) / D.spacing⌋ < (D.planes : ℤ) := by
    rw [Int.floor_lt, div_lt_iff₀ hb]; push_cast; linarith
  unfold ThinCut.slab
  rw [Set.projIcc_of_mem _ ⟨by omega, h5.le⟩]
  exact ⟨by simp only; omega, by simp only; omega⟩

end HDHC
