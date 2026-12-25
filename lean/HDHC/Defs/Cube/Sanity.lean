module

public import HDHC.Defs.Cube.Basic

/-!
# The flat pair is admissible

So the set of prices in `M_{Λ,L}[b]` is never empty, and the signs and positions in
`IsAdmissiblePair` fit together.
-/

@[expose] public section

namespace HDHC

variable {d n : ℕ}

theorem Terminal.intVec_step (x : Terminal d n) : intVec x.step = x.normal := by
  funext j
  by_cases h : j = x.dir
  · subst h
    cases hp : x.positive <;> simp [intVec, Terminal.step, Terminal.normal, Terminal.sign, hp]
  · simp [intVec, Terminal.step, Terminal.normal, h]

theorem Terminal.normal_opposite (x : Terminal d n) : x.opposite.normal = -x.normal := by
  funext j
  by_cases h : j = x.dir
  · subst h
    cases hp : x.positive <;> simp [Terminal.opposite, Terminal.normal, Terminal.sign, hp]
  · simp [Terminal.opposite, Terminal.normal, h]

theorem flatCurrent_opposite (q : Vec d) (x : Terminal d n) :
    flatCurrent q x.opposite = -flatCurrent q x := by
  simp only [flatCurrent, Terminal.normal_opposite, vecDot, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

theorem isZeroTotal_flatCurrent (q : Vec d) :
    IsZeroTotal (flatCurrent q : Terminal d n → ℝ) := by
  let e : Terminal d n ≃ Terminal d n :=
    ⟨Terminal.opposite, Terminal.opposite, Terminal.opposite_opposite, Terminal.opposite_opposite⟩
  have h : ∑ x : Terminal d n, flatCurrent q x.opposite = ∑ x : Terminal d n, flatCurrent q x :=
    e.sum_comp (flatCurrent q)
  simp only [flatCurrent_opposite, Finset.sum_neg_distrib] at h
  rw [IsZeroTotal]
  linarith

theorem flatVolt_step (p : Vec d) (z : Fin d → ℤ) (x : Terminal d n) :
    flatVolt p (z + x.step) x.opposite = flatVolt p z x := by
  have h : intVec (z + x.step) + x.opposite.point = intVec z + x.point := by
    rw [← Terminal.point_sub_normal, ← Terminal.intVec_step]
    funext j
    simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_add]
    ring
  rw [flatVolt, h, flatVolt]

/-- The flat pair at the load `b` is admissible, on every finite set of cells. -/
theorem isAdmissiblePair_flat (F : Finset (Fin d → ℤ)) (b : BlockVec d) :
    IsAdmissiblePair (n := n) F b (flatVolt b.1) fun _ => flatCurrent b.2 where
  zeroTotal _ _ := isZeroTotal_flatCurrent b.2
  voltage_shared z _ x _ := flatVolt_step b.1 z x
  current_shared _ _ x _ := flatCurrent_opposite b.2 x
  voltage_exterior _ _ _ _ := rfl
  current_exterior _ _ _ _ := rfl

end HDHC
