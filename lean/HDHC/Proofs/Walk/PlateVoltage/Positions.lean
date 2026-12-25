module

public import HDHC.Proofs.Walk.GlobalNetwork.Glue

/-!
# Positions of the contacts near a cell

Helpers for `PlateVoltage.Stmt` and `PlateMassSpeed.Stmt`. A terminal of the cell `z'` is within
`1/2` of `z'` in the maximum norm.
-/

public section

namespace HDHC.W3

variable {d n : ℕ}

theorem abs_point_le (z : Fin d → ℤ) (a : Terminal d n) (i : Fin d) :
    |(glue z a).point i - z i| ≤ 1 / 2 := by
  rw [glue_point]
  simpa [intVec] using Terminal.point_mem a i

/-- A cell with a terminal within distance `r` of `z` is at distance at most `k` from `z`. -/
theorem mem_latticeBox_of_dist {z z' : Fin d → ℤ} {a : Terminal d n} {r : ℝ} {k : ℕ}
    (h : ‖(glue z' a).point - intVec z‖ ≤ r) (hk : r + 1 / 2 < k + 1) : z' ∈ latticeBox k z := by
  rw [mem_latticeBox]
  intro i
  have h1 : |(glue z' a).point i - z i| ≤ r := by
    have := (norm_le_pi_norm ((glue z' a).point - intVec z) i).trans h
    simpa [intVec, Real.norm_eq_abs] using this
  have h2 := abs_point_le z' a i
  have h3 : |((z' i - z i : ℤ) : ℝ)| < ((k + 1 : ℤ) : ℝ) := by
    push_cast
    refine lt_of_le_of_lt ?_ hk
    have h4 := abs_sub_le ((z' i : ℝ)) ((glue z' a).point i) (z i)
    rw [abs_sub_comm ((z' i : ℝ)) ((glue z' a).point i)] at h4
    linarith only [h1, h2, h4]
  rw [← Int.cast_abs, Int.cast_lt, Int.lt_add_one_iff, abs_le] at h3
  omega

/-- The contacts within a bounded distance of a cell form a finite set. -/
theorem finite_contacts_dist (z : Fin d → ℤ) (r : ℝ) :
    {x : Contact d n | ‖x.point - intVec z‖ ≤ r}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt (r + 1 / 2)
  have hf : (Set.image2 (fun z' (a : Terminal d n) => glue z' a)
      (latticeBox k z : Set (Fin d → ℤ)) Set.univ).Finite :=
    (Finset.finite_toSet _).image2 _ Set.finite_univ
  refine hf.subset fun x hx => ?_
  refine ⟨nextCell x, ?_, negTerm x, Set.mem_univ _, glue_negTerm x⟩
  refine mem_latticeBox_of_dist (a := negTerm x) (r := r) ?_ (by linarith only [hk])
  rwa [glue_negTerm]

theorem infinite_contact (hd : 1 ≤ d) : Infinite (Contact d n) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine Infinite.of_injective
    (fun k : ℤ => ((Pi.single i₀ k, ⟨i₀, fun _ => ⟨0, by positivity⟩⟩) : Contact d n)) ?_
  intro k l h
  have := congrArg (fun x : Contact d n => x.1 i₀) h
  simpa using this

/-- The sum over the contacts of a function times a glued sum is the sum over the cells. -/
theorem sum_mul_glueSum {F : Finset (Contact d n)} {B : Finset (Fin d → ℤ)}
    {η : Contact d n → ℝ} (hη : ∀ x ∉ F, η x = 0) (hB : ∀ z a, glue z a ∈ F → z ∈ B)
    (f : (Fin d → ℤ) → Terminal d n → ℝ) :
    ∑ x ∈ F, η x * glueSum f x = ∑ z ∈ B, ∑ a, η (glue z a) * f z a := by
  classical
  have h1 : ∀ x ∈ F, η x * glueSum f x =
      ∑ z ∈ B, ∑ a, if glue z a = x then η x * f z a else 0 := by
    intro x hx
    rw [glueSum, tsum_eq_sum (s := B), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun z _ => by simp [Finset.mul_sum, mul_ite]
    · intro z hz
      exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h : glue z a = x => hz (hB z a (h ▸ hx))
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [hη _ h, zero_mul]

end HDHC.W3
