module

public import HDHC.Defs.Walk.Observation
public import HDHC.Defs.Walk.Pairs
public import HDHC.Proofs.ThreeStart.FluxResponse.Cell

/-!
# Sums over the cells of a set, grouped by terminals

Helpers of `FluxResponse.Stmt`. A sum over all terminals of the cells of a set `Q` is the sum over
the interior contacts of the two values there, plus the sum over the exterior terminals.
-/

public section

open Matrix

namespace HDHC.ThreeT2

variable {d n : ℕ}

theorem step_posT (s : FacePlace d n) : (posT s).step = Pi.single s.1 1 := rfl

theorem step_negT (s : FacePlace d n) : (negT s).step = -Pi.single s.1 1 := by
  change (Pi.single s.1 (-1) : Fin d → ℤ) = -Pi.single s.1 1
  exact Pi.single_neg s.1 1

theorem opposite_posT (s : FacePlace d n) : (posT s).opposite = negT s := rfl

theorem opposite_negT (s : FacePlace d n) : (negT s).opposite = posT s := rfl

theorem glue_posT (z : Fin d → ℤ) (s : FacePlace d n) : glue z (posT s) = (z, s) := by
  simp [glue, posT]

theorem glue_negT (z : Fin d → ℤ) (s : FacePlace d n) :
    glue (z + Pi.single s.1 1) (negT s) = (z, s) := by
  simp [glue, negT]

/-- The two cells of a contact are in `Q`, if the first one is. -/
theorem contactCells_subset_iff (Q : Finset (Fin d → ℤ)) (x : Contact d n) :
    contactCells x ⊆ Q ↔ x.1 ∈ Q ∧ x.1 + Pi.single x.2.1 1 ∈ Q := by
  simp [contactCells, Finset.insert_subset_iff]

theorem sum_cells_eq (Q : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → Terminal d n → ℝ) :
    ∑ z ∈ Q, ∑ a, g z a =
      (∑ z ∈ Q, ∑ s : FacePlace d n,
        if z + Pi.single s.1 1 ∈ Q then g z (posT s) + g (z + Pi.single s.1 1) (negT s) else 0) +
      ∑ z ∈ Q, ∑ a, if z + a.step ∈ Q then 0 else g z a := by
  have hsplit : ∑ z ∈ Q, ∑ a, g z a = (∑ z ∈ Q, ∑ a, if z + a.step ∈ Q then g z a else 0) +
      ∑ z ∈ Q, ∑ a, if z + a.step ∈ Q then 0 else g z a := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hsplit]
  congr 1
  have hshift : ∀ s : FacePlace d n,
      (∑ z ∈ Q, if z + (negT s).step ∈ Q then g z (negT s) else 0) =
        ∑ z ∈ Q, if z + Pi.single s.1 1 ∈ Q then g (z + Pi.single s.1 1) (negT s) else 0 := by
    intro s
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun z => z - Pi.single s.1 1) (fun z => z + Pi.single s.1 1)
      (fun z hz => ?_) (fun z hz => ?_) (fun z _ => sub_add_cancel z _)
      (fun z _ => add_sub_cancel_right z _) (fun z _ => by rw [sub_add_cancel])
    · rw [Finset.mem_filter, step_negT, ← sub_eq_add_neg] at hz
      rw [Finset.mem_filter, sub_add_cancel]
      exact ⟨hz.2, hz.1⟩
    · rw [Finset.mem_filter] at hz
      rw [Finset.mem_filter, step_negT, add_neg_cancel_right]
      exact ⟨hz.2, hz.1⟩
  simp only [sum_terminal_eq]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_add_distrib, hshift s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [step_posT]
  split_ifs <;> simp

/-- A terminal and the terminal of the neighbor on the same face are one contact. -/
theorem glue_step_opposite (z : Fin d → ℤ) (a : Terminal d n) :
    glue (z + a.step) a.opposite = glue z a := by
  obtain ⟨i, b, t⟩ := a
  cases b
  · change glue (z + (negT (⟨i, t⟩ : FacePlace d n)).step) (posT ⟨i, t⟩) =
      glue z (negT ⟨i, t⟩)
    have h : glue (z - Pi.single i 1 + Pi.single i 1) (negT (⟨i, t⟩ : FacePlace d n)) =
        (z - Pi.single i 1, ⟨i, t⟩) := glue_negT _ _
    rw [sub_add_cancel] at h
    rw [glue_posT, h, step_negT, ← sub_eq_add_neg]
  · change glue (z + Pi.single i 1) (negT (⟨i, t⟩ : FacePlace d n)) = glue z (posT ⟨i, t⟩)
    rw [glue_negT z ⟨i, t⟩, glue_posT]

/-- The sum over the two cells of a contact. -/
theorem glueSum_contact (g : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ)
    (s : FacePlace d n) :
    glueSum g (z, s) = g z (posT s) + g (z + Pi.single s.1 1) (negT s) := by
  have h : ∀ z' : Fin d → ℤ, (∑ a, if glue z' a = (z, s) then g z' a else 0) =
      (if z' = z then g z (posT s) else 0) +
        if z' = z + Pi.single s.1 1 then g (z + Pi.single s.1 1) (negT s) else 0 := by
    intro z'
    have hpos : ∀ t : FacePlace d n, glue z' (posT t) = (z, s) ↔ t = s ∧ z' = z := fun t => by
      rw [glue_posT, Prod.mk.injEq, and_comm]
    have hneg : ∀ t : FacePlace d n, glue z' (negT t) = (z, s) ↔
        t = s ∧ z' = z + Pi.single s.1 1 := fun t => by
      have e : glue z' (negT t) = (z' - Pi.single t.1 1, t) := by
        have := glue_negT (z' - Pi.single t.1 1) t
        rwa [sub_add_cancel] at this
      rw [e, Prod.mk.injEq, and_comm]
      refine and_congr_right fun ht => ?_
      rw [ht, sub_eq_iff_eq_add]
    rw [sum_terminal_eq, Finset.sum_add_distrib]
    simp only [hpos, hneg, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    · split_ifs with h1
      · rw [h1]
      · rfl
    · split_ifs with h1
      · rw [h1]
      · rfl
  have hne : z ≠ z + Pi.single s.1 1 := fun e => by
    have := congrFun e s.1
    simp at this
  rw [glueSum, tsum_eq_sum (s := {z, z + Pi.single s.1 1}) fun z' hz' => ?_,
    Finset.sum_pair hne, h, h]
  · simp [hne, hne.symm]
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    rw [h, ite_eq_right hz'.1, ite_eq_right hz'.2, add_zero]

/-- The flat voltage against a current of total zero is the load against its moment. -/
theorem sum_flatVolt_mul (p : Vec d) (z : Fin d → ℤ) {h : Terminal d n → ℝ} (hh : IsZeroTotal h) :
    ∑ a, flatVolt p z a * h a = vecDot p (cellMoment h) := by
  have h1 : ∀ a : Terminal d n, flatVolt p z a * h a =
      vecDot p (intVec z) * h a + ∑ i, p i * (a.point i * h a) := fun a => by
    rw [flatVolt_eq, add_mul, cellFlatVolt]
    congr 1
    rw [vecDot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← Finset.mul_sum, hh,
    mul_zero, zero_add, Finset.sum_comm, vecDot]
  exact Finset.sum_congr rfl fun i _ => by rw [cellMoment, Finset.mul_sum]

/-- A voltage with one value on the shared terminals, against a current with opposite values there:
if the products vanish at the exterior terminals, the sum vanishes. -/
theorem sum_shared_mul_anti (Q : Finset (Fin d → ℤ)) (f h : (Fin d → ℤ) → Terminal d n → ℝ)
    (hf : ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∈ Q → f (z + a.step) a.opposite = f z a)
    (hh : ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∈ Q → h (z + a.step) a.opposite = -h z a)
    (hext : ∀ z ∈ Q, ∀ a : Terminal d n, z + a.step ∉ Q → f z a * h z a = 0) :
    ∑ z ∈ Q, ∑ a, f z a * h z a = 0 := by
  rw [sum_cells_eq Q fun z a => f z a * h z a]
  have h1 : (∑ z ∈ Q, ∑ s : FacePlace d n, if z + Pi.single s.1 1 ∈ Q then
      f z (posT s) * h z (posT s) +
        f (z + Pi.single s.1 1) (negT s) * h (z + Pi.single s.1 1) (negT s) else 0) = 0 := by
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hs
    · have e1 := hf z hz (posT s) hs
      have e2 := hh z hz (posT s) hs
      rw [step_posT, opposite_posT] at e1 e2
      rw [e1, e2]
      ring
    · rfl
  have h2 : (∑ z ∈ Q, ∑ a : Terminal d n,
      if z + a.step ∈ Q then 0 else f z a * h z a) = 0 := by
    refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · rfl
    · exact hext z hz a ha
  rw [h1, h2, add_zero]

end HDHC.ThreeT2
