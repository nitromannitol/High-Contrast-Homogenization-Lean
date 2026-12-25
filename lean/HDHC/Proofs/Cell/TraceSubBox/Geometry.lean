module

public import HDHC.Proofs.Cell.TraceUnique.Faces

/-!
# Faces of a box in a box

Used for the target `HDHC.TraceSubBox.Stmt`. For a box `O` in a box `Q` the surface measures agree
on the common part of the boundaries, and so do the normals.
-/

public section

open MeasureTheory Set

namespace HDHC.TraceBasic

variable {d : ℕ} {O Q : Box d}

theorem corners_le (hO : O.IsNondegenerate) (h : O.toSet ⊆ Q.toSet) (i : Fin d) :
    Q.lo i ≤ O.lo i ∧ O.hi i ≤ Q.hi i := by
  have hc : closure O.toSet ⊆ closure Q.toSet := closure_mono h
  have hcl : ∀ P : Box d, P.IsNondegenerate → closure P.toSet = P.closedSet := by
    intro P hP
    rw [P.toSet_eq_pi, closure_pi_set, P.closedSet_eq_Icc, ← pi_univ_Icc]
    exact pi_congr rfl fun j _ => closure_Ioo (hP j).ne
  have hQ : closure Q.toSet ⊆ Q.closedSet :=
    closure_minimal Q.toSet_subset_closedSet Q.isCompact_closedSet.isClosed
  rw [hcl O hO] at hc
  have h1 : O.lo ∈ O.closedSet := fun j => ⟨le_rfl, (hO j).le⟩
  have h2 : O.hi ∈ O.closedSet := fun j => ⟨(hO j).le, le_rfl⟩
  exact ⟨(hQ (hc h1) i).1, (hQ (hc h2) i).2⟩

private theorem faceBase_subset (h : ∀ i, Q.lo i ≤ O.lo i ∧ O.hi i ≤ Q.hi i) (i : Fin d) :
    O.faceBase i ⊆ Q.faceBase i := fun _ hy j _ =>
  ⟨(h j).1.trans_lt (hy j trivial).1, (hy j trivial).2.trans_le (h j).2⟩

private theorem measurableSet_boundary (P : Box d) : MeasurableSet P.boundary :=
  P.isCompact_closedSet.measurableSet.diff P.measurableSet_toSet

private theorem faceMeasure_restrict (P : Box d) (i : Fin d) (t : ℝ) {S : Set (Vec d)}
    (hS : MeasurableSet S) :
    (P.faceMeasure i t).restrict S =
      (volume.restrict (facePoint i t ⁻¹' S ∩ P.faceBase i)).map (facePoint i t) := by
  rw [Box.faceMeasure, Measure.restrict_map (measurable_facePoint i t) hS,
    Measure.restrict_restrict (hS.preimage (measurable_facePoint i t))]

private theorem faceVal_mem (hO : O.IsNondegenerate)
    (h : ∀ i, Q.lo i ≤ O.lo i ∧ O.hi i ≤ Q.hi i) (i : Fin d) (b : Bool) :
    faceVal O i b ∈ Icc (Q.lo i) (Q.hi i) := by
  cases b
  · exact ⟨(h i).1, (hO i).le.trans (h i).2⟩
  · exact ⟨(h i).1.trans (hO i).le, (h i).2⟩

/-- A face of `O` lies in `∂Q` or misses it, according to whether it lies in the face of `Q` on the
same side. -/
private theorem restrict_face_left (hO : O.IsNondegenerate)
    (h : ∀ i, Q.lo i ≤ O.lo i ∧ O.hi i ≤ Q.hi i) (i : Fin d) (b : Bool) :
    (O.faceMeasure i (faceVal O i b)).restrict Q.boundary =
      if faceVal O i b = faceVal Q i b then O.faceMeasure i (faceVal O i b) else 0 := by
  set t := faceVal O i b with ht
  have hmem : ∀ y ∈ O.faceBase i, (facePoint i t y ∈ Q.boundary ↔ t = faceVal Q i b) := by
    intro y hy
    have hyQ := faceBase_subset h i hy
    have hcl : facePoint i t y ∈ Q.closedSet :=
      facePoint_mem_closedSet (faceVal_mem hO h i b) hyQ
    have hop : facePoint i t y ∈ Q.toSet ↔ t ∈ Ioo (Q.lo i) (Q.hi i) := by
      rw [facePoint_mem_toSet]
      exact and_iff_left hyQ
    have h1 := (h i).1
    have h2 := (h i).2
    have h3 := hO i
    have h4 := faceVal_mem hO h i b
    change _ ∧ _ ↔ _
    rw [and_iff_right hcl, hop, mem_Ioo]
    cases b <;> simp only [faceVal, Bool.false_eq_true, ↓reduceIte] at ht h4 ⊢
    · constructor
      · intro hn
        refine le_antisymm (le_of_not_gt fun h5 => hn ⟨h5, by rw [ht]; linarith⟩) h4.1
      · intro he h5
        exact h5.1.ne' he
    · constructor
      · intro hn
        refine le_antisymm h4.2 (le_of_not_gt fun h5 => hn ⟨by rw [ht]; linarith, h5⟩)
      · intro he h5
        exact h5.2.ne he
  rw [faceMeasure_restrict O i t (measurableSet_boundary Q)]
  split_ifs with hc
  · rw [Box.faceMeasure,
      inter_eq_right.2 (show O.faceBase i ⊆ facePoint i t ⁻¹' Q.boundary from
        fun y hy => (hmem y hy).2 hc)]
  · have he : facePoint i t ⁻¹' Q.boundary ∩ O.faceBase i = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hc ((hmem y hy.2).1 hy.1)
    rw [he, Measure.restrict_empty, Measure.map_zero]

private theorem restrict_face_right (hO : O.IsNondegenerate) (hQ : Q.IsNondegenerate)
    (h : ∀ i, Q.lo i ≤ O.lo i ∧ O.hi i ≤ Q.hi i) (i : Fin d) (b : Bool) :
    (Q.faceMeasure i (faceVal Q i b)).restrict O.boundary =
      if faceVal O i b = faceVal Q i b then O.faceMeasure i (faceVal O i b) else 0 := by
  set t := faceVal Q i b with ht
  have hmem : ∀ y ∈ Q.faceBase i, (facePoint i t y ∈ O.boundary ↔
      faceVal O i b = t ∧ ∀ j : {j : Fin d // j ≠ i}, y j ∈ Icc (O.lo j) (O.hi j)) := by
    intro y _
    have h1 := (h i).1
    have h2 := (h i).2
    have h3 := hO i
    have h4 := hQ i
    have htb : (t ∈ Icc (O.lo i) (O.hi i)) ↔ faceVal O i b = t := by
      cases b <;> simp only [faceVal, Bool.false_eq_true, ↓reduceIte, mem_Icc] at ht ⊢
      · constructor
        · exact fun a => le_antisymm a.1 (by rw [ht]; exact h1)
        · exact fun a => ⟨a.le, a ▸ h3.le⟩
      · constructor
        · exact fun a => le_antisymm (by rw [ht]; exact h2) a.2
        · exact fun a => ⟨a ▸ h3.le, a.ge⟩
    have hop : facePoint i t y ∉ O.toSet := by
      rw [facePoint_mem_toSet]
      rintro ⟨a, -⟩
      cases b <;> simp only [faceVal, Bool.false_eq_true, ↓reduceIte] at ht
      · rw [ht] at a
        exact absurd a.1 (not_lt.2 h1)
      · rw [ht] at a
        exact absurd a.2 (not_lt.2 h2)
    change _ ∧ _ ↔ _
    rw [and_iff_left hop, ← htb]
    constructor
    · intro hc
      refine ⟨by simpa [facePoint_self] using hc i, fun j => ?_⟩
      simpa [facePoint_ne i t y j.2] using hc j.1
    · rintro ⟨a, c⟩ j
      by_cases hj : j = i
      · subst hj
        simpa [facePoint_self] using a
      · simpa [facePoint_ne i t y hj] using c ⟨j, hj⟩
  rw [faceMeasure_restrict Q i t (measurableSet_boundary O)]
  split_ifs with hc
  · have he : facePoint i t ⁻¹' O.boundary ∩ Q.faceBase i =
        (univ.pi fun j : {j : Fin d // j ≠ i} => Icc (O.lo j) (O.hi j)) ∩ Q.faceBase i := by
      ext y
      refine and_congr_left fun hy => ?_
      rw [mem_preimage, hmem y hy, mem_univ_pi]
      exact and_iff_right hc
    have hae : ((univ.pi fun j : {j : Fin d // j ≠ i} => Icc (O.lo j) (O.hi j)) ∩
        Q.faceBase i : Set ({j : Fin d // j ≠ i} → ℝ)) =ᵐ[volume] O.faceBase i := by
      have h1 : (O.faceBase i : Set ({j : Fin d // j ≠ i} → ℝ)) =ᵐ[volume]
          univ.pi fun j : {j : Fin d // j ≠ i} => Icc (O.lo j) (O.hi j) := by
        rw [pi_univ_Icc]
        exact Measure.univ_pi_Ioo_ae_eq_Icc
      have h2 := h1.symm.inter (Filter.EventuallyEq.refl (ae volume) (Q.faceBase i))
      exact h2.trans (Filter.EventuallyEq.of_eq (inter_eq_left.2 (faceBase_subset h i)))
    rw [he, Measure.restrict_congr_set hae, Box.faceMeasure, hc]
  · have he : facePoint i t ⁻¹' O.boundary ∩ Q.faceBase i = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hc ((hmem y hy.2).1 hy.1).1
    rw [he, Measure.restrict_empty, Measure.map_zero]

/-- The surface measures of a box `O` in a box `Q` agree on the common part of the boundaries. -/
theorem surface_restrict_boundary (hO : O.IsNondegenerate) (hQ : Q.IsNondegenerate)
    (hOQ : O.toSet ⊆ Q.toSet) :
    O.surface.restrict Q.boundary = Q.surface.restrict O.boundary := by
  have h := corners_le hO hOQ
  rw [surface_restrict_eq_sum, surface_restrict_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [restrict_face_left hO h, restrict_face_right hO hQ h]

/-- The outer normals agree almost everywhere on the common part of the boundaries. -/
theorem outerNormal_ae_eq (hO : O.IsNondegenerate) (hQ : Q.IsNondegenerate)
    (hOQ : O.toSet ⊆ Q.toSet) :
    ∀ᵐ x ∂O.surface.restrict Q.boundary, O.outerNormal x = Q.outerNormal x := by
  have h := corners_le hO hOQ
  rw [ae_restrict_iff' (measurableSet_boundary Q), ae_surface_iff]
  intro i b
  filter_upwards [O.ae_faceMeasure i (faceVal O i b)] with x hx hxQ
  have hj : ∀ j ≠ i, Q.lo j < x j ∧ x j < Q.hi j := fun j hj =>
    ⟨(h j).1.trans_lt (hx.2 j hj).1, (hx.2 j hj).2.trans_le (h j).2⟩
  have hi : ¬ (Q.lo i < x i ∧ x i < Q.hi i) := fun hi => by
    refine hxQ.2 fun j => ?_
    by_cases hji : j = i
    · subst hji; exact hi
    · exact hj j hji
  funext j
  by_cases hji : j = i
  · subst hji
    have h1 := (h j).1
    have h2 := (h j).2
    have h3 := hO j
    have h4 := hQ j
    cases b
    · have hx1 : x j = O.lo j := hx.1
      have e : Q.lo j = O.lo j := le_antisymm h1 (le_of_not_gt fun h5 =>
        hi ⟨hx1 ▸ h5, by rw [hx1]; linarith⟩)
      have n1 : x j ≠ O.hi j := by rw [hx1]; exact h3.ne
      have n2 : x j ≠ Q.hi j := by rw [hx1]; exact (h3.trans_le h2).ne
      simp [Box.outerNormal, hx1, e, h3.ne, (h3.trans_le h2).ne]
    · have hx1 : x j = O.hi j := hx.1
      have e : O.hi j = Q.hi j := le_antisymm h2 (le_of_not_gt fun h5 =>
        hi ⟨by rw [hx1]; linarith, hx1 ▸ h5⟩)
      simp [Box.outerNormal, hx1, e]
  · have n1 := hx.2 j hji
    have n2 := hj j hji
    simp [Box.outerNormal, n1.1.ne', n1.2.ne, n2.1.ne', n2.2.ne]

end HDHC.TraceBasic
