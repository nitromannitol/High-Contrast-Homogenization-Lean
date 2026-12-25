module

public import HDHC.Defs.Walk.Record
public import HDHC.Defs.Walk.Space

/-!
# Neighborhoods of sets of cells

The room between nested sets of cells. The neighborhoods `latticeNbhd k B` grow with `k` and with
`B`, and compose.
-/

public section

namespace HDHC.ExtF

variable {d : ℕ}

theorem subset_nbhd (k : ℕ) (B : Set (Fin d → ℤ)) : B ⊆ latticeNbhd k B :=
  fun z hz => ⟨z, hz, fun i => by simp⟩

theorem nbhd_mono {a b : ℕ} (h : a ≤ b) {B B' : Set (Fin d → ℤ)} (hB : B ⊆ B') :
    latticeNbhd a B ⊆ latticeNbhd b B' := by
  rintro z ⟨z', hz', hd⟩
  exact ⟨z', hB hz', fun i => (hd i).trans (by exact_mod_cast h)⟩

theorem nbhd_nbhd (a b : ℕ) (B : Set (Fin d → ℤ)) :
    latticeNbhd a (latticeNbhd b B) ⊆ latticeNbhd (a + b) B := by
  rintro z ⟨z', ⟨z'', hz'', h2⟩, h1⟩
  refine ⟨z'', hz'', fun i => ?_⟩
  have := abs_sub_le (z i) (z' i) (z'' i)
  have := h1 i
  have := h2 i
  push_cast
  omega

/-- The box of radius `k` around a cell of a neighborhood lies in the neighborhood larger by `k`. -/
theorem nbhd_box {k l : ℕ} {B : Set (Fin d → ℤ)} {z z' : Fin d → ℤ}
    (hz : z ∈ latticeNbhd l B) (h : z' ∈ latticeBox k z) : z' ∈ latticeNbhd (k + l) B := by
  refine nbhd_nbhd k l B ⟨z, hz, fun i => ?_⟩
  have h1 := Finset.mem_Icc.1 h
  have h2 : z i - k ≤ z' i := h1.1 i
  have h3 : z' i ≤ z i + k := h1.2 i
  rw [abs_le]
  constructor <;> omega

end HDHC.ExtF
