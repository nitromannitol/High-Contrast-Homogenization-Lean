module

public import HDHC.Defs.Three.Basic
public import HDHC.Defs.Walk.Record
public import Mathlib.Probability.Independence.Basic

/-!
# The interiors of the boxes of a grid

Helpers for `SeparatedInteriors.Stmt`. Two interiors are not near each other, a cell is near
finitely many, and under a 2-dependent law the parts of the array on the interiors are independent.
-/

public section

open MeasureTheory ProbabilityTheory

namespace HDHC.SeparatedInteriors

variable {d l : ℕ} {b : Fin d → ℤ}

theorem not_near_of_mem (hl : 2 ≤ l) {j j' : Fin d → ℤ} (h : j ≠ j') :
    ∀ i ∈ gridInterior l b j, ∀ i' ∈ gridInterior l b j', ¬ latticeNear d 2 i i' := by
  intro i hi i' hi' hn
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  have h1 := hi k
  have h2 := hi' k
  have h3 := abs_lt.1 (hn k)
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  rcases lt_or_gt_of_ne hk with h4 | h4
  · have : (l : ℤ) * (j k + 1) ≤ l * j' k := by gcongr; lia
    push_cast at h3
    rw [mul_add] at this
    lia
  · have : (l : ℤ) * (j' k + 1) ≤ l * j k := by gcongr; lia
    push_cast at h3
    rw [mul_add] at this
    lia

theorem disjoint_gridInterior (hl : 2 ≤ l) {j j' : Fin d → ℤ} (h : j ≠ j') :
    Disjoint (gridInterior l b j) (gridInterior l b j') :=
  Set.disjoint_left.2 fun i hi hi' => not_near_of_mem hl h i hi i hi' fun k => by simp

theorem finite_near_gridInterior (hl : 2 ≤ l) (i : Fin d → ℤ) :
    {j | ∃ i' ∈ gridInterior l b j, latticeNear d 2 i' i}.Finite := by
  refine (Set.Finite.pi' fun k => Set.finite_Icc (-(|i k| + |b k| + l + 2))
    (|i k| + |b k| + l + 2)).subset ?_
  rintro j ⟨i', h1, h2⟩ k
  have h3 := h1 k
  have h4 := abs_lt.1 (h2 k)
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  push_cast at h4
  have a1 := abs_le.1 (le_refl |i k|)
  have a2 := abs_le.1 (le_refl |b k|)
  have a3 : |(l : ℤ) * j k| ≤ |i k| + |b k| + l + 2 := abs_le.2 (by lia)
  have a4 : |j k| ≤ |(l : ℤ) * j k| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_nonneg] <;> lia)
  exact Set.mem_Icc.2 (abs_le.1 (a4.trans a3))

/-- The parts of the array on the interiors are independent. -/
theorem iIndepFun_restrictTo_gridInterior {S : Type*} [MeasurableSpace S] (hl : 2 ≤ l)
    (Q : Measure ((Fin d → ℤ) → S)) [IsProbabilityMeasure Q]
    (hQ : IsRangeDependent (latticeNear d 2) Q) :
    iIndepFun (fun (j : Fin d → ℤ) x => restrictTo (S := fun _ => S) (gridInterior l b j) x) Q := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on with
  | empty => intro sets _; simp
  | insert j s hj ih =>
    intro sets H
    rw [Finset.prod_insert hj, ← ih (fun i hi => H i (Finset.mem_insert_of_mem hi)),
      Finset.set_biInter_insert]
    let B : Set (Fin d → ℤ) := ⋃ i ∈ s, gridInterior l b i
    have hB : ∀ i ∈ s, ∀ z ∈ gridInterior l b i, z ∈ B := fun i hi z hz => Set.mem_biUnion hi hz
    let T : Set (B → S) :=
      {w | ∀ i : s, (fun z : gridInterior l b i => w ⟨z, hB i i.2 z z.2⟩) ∈ sets i}
    have hT : MeasurableSet T := by
      have : T = ⋂ i : s,
          (fun w : B → S => fun z : gridInterior l b i => w ⟨z, hB i i.2 z z.2⟩) ⁻¹' sets i := by
        ext w; simp [T]
      rw [this]
      refine MeasurableSet.iInter fun i => ?_
      exact (Measurable.of_eval fun z : gridInterior l b i =>
        measurable_pi_apply (⟨z, hB i i.2 z z.2⟩ : B)) (H i (Finset.mem_insert_of_mem i.2))
    have e : (⋂ i ∈ s, (fun x => restrictTo (S := fun _ => S) (gridInterior l b i) x) ⁻¹' sets i) =
        restrictTo (S := fun _ => S) B ⁻¹' T := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, T, Set.mem_ofPred_eq, Subtype.forall]
      rfl
    rw [e]
    refine (hQ (gridInterior l b j) B ?_).measure_inter_preimage_eq_mul _ _
      (H j (Finset.mem_insert_self _ _)) hT
    intro a ha a' ha'
    simp only [B, Set.mem_iUnion, exists_prop] at ha'
    obtain ⟨i, hi, hia⟩ := ha'
    exact not_near_of_mem hl (fun h : j = i => hj (h ▸ hi)) a ha a' hia

end HDHC.SeparatedInteriors
