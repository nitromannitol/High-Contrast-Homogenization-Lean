module

public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Defs.Walk.Companion

/-!
# The two orientations

The same event serves both orientations. For the transposed maps the price at the load `(p, q)` is
the price at `(p, -q)`, and the mean form changes in the same way when `K` is replaced by `-K`.
-/

@[expose] public section

open Matrix

namespace HDHC

variable {d n : ℕ}

theorem flatCurrent_neg (q : Vec d) (x : Terminal d n) :
    flatCurrent (-q) x = -flatCurrent q x := by
  simp [flatCurrent, vecDot]

theorem IsAdmissiblePair.neg {F : Finset (Fin d → ℤ)} {p q : Vec d}
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (H : IsAdmissiblePair F (p, q) f h) :
    IsAdmissiblePair F (p, -q) f (-h) where
  zeroTotal z hz := by
    have := H.zeroTotal z hz
    simpa [IsZeroTotal] using this
  voltage_shared := H.voltage_shared
  current_shared z hz x hx := by simp [H.current_shared z hz x hx]
  voltage_exterior := H.voltage_exterior
  current_exterior z hz x hx := by
    simp only [Pi.neg_apply, H.current_exterior z hz x hx, flatCurrent_neg]

theorem admissiblePrices_transpose_subset (Λ : (Fin d → ℤ) → CellMap d n)
    (F : Finset (Fin d → ℤ)) (p q : Vec d) :
    admissiblePrices (fun z => (Λ z)ᵀ) F (p, q) ⊆ admissiblePrices Λ F (p, -q) := by
  rintro r ⟨f, h, H, rfl⟩
  exact ⟨f, -h, H.neg, by simp only [price_transpose, Pi.neg_apply]⟩

theorem cubePrice_transpose (Λ : (Fin d → ℤ) → CellMap d n) (F : Finset (Fin d → ℤ))
    (p q : Vec d) :
    cubePrice (fun z => (Λ z)ᵀ) F (p, q) = cubePrice Λ F (p, -q) := by
  refine congrArg sInf (Set.Subset.antisymm (admissiblePrices_transpose_subset Λ F p q) ?_)
  have h := admissiblePrices_transpose_subset (fun z => (Λ z)ᵀ) F p (-q)
  simpa only [transpose_transpose, neg_neg] using h

theorem meanForm_neg (T Km : Mat d) (p q : Vec d) :
    meanForm T (-Km) p q = meanForm T Km p (-q) := by
  have h : -q - Km *ᵥ p = -(q - (-Km) *ᵥ p) := by rw [neg_mulVec]; abel
  rw [meanForm, meanForm, h, mulVec_neg, neg_dotProduct_neg]

/-- One event serves both orientations. -/
theorem IsGoodCube.transpose {U ε : ℝ} {A : (Fin d → ℤ) → CellMap d n} {T Km : Mat d}
    {F : Finset (Fin d → ℤ)} (h : IsGoodCube U ε A T Km F) :
    IsGoodCube U ε (fun z => (A z)ᵀ) T (-Km) F := fun p q => by
  have h1 := h p (-q)
  rw [← cubePrice_transpose, ← meanForm_neg] at h1
  simpa only [physMap, transpose_smul] using h1

/-! ## The transposed environment -/

section Environment

variable {S : Type*} [MeasurableSpace S]

theorem WalkEnv.transpose_transpose (E : WalkEnv d n S) : E.transpose.transpose = E := rfl

/-- The matrices of the transposed environment are `T` and `-K`. So every statement for `E` and
`T + K` gives the statement for the other orientation and `T - K`. -/
theorem WalkEnv.IsMeanMatrix.transpose {E : WalkEnv d n S} {U : ℝ} {T Km : Mat d}
    (h : E.IsMeanMatrix U T Km) : E.transpose.IsMeanMatrix U T (-Km) where
  posDef := h.posDef
  skew := by rw [transpose_neg, h.skew]
  current p u hu := (h.current_transpose p u hu).trans (by rw [sub_eq_add_neg])
  current_transpose p u hu := (h.current p u hu).trans (by rw [sub_neg_eq_add])
  energy E' hE' := h.energy E' (by rwa [E.transpose_transpose, Set.pair_comm] at hE')

end Environment

end HDHC
