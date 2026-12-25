module

public import HDHC.Defs.Walk.Record
public import HDHC.Defs.Foundation
public import HDHC.Defs.SanityUnit

/-!
# Cell data of a law with (P2) are range dependent

If the data `X_z` of the cell `C_z` are a function of the field in `C_z`, then the law of the array
`(X_z)` has the property (E2) with `g = 2`. So the statements on records and redraws apply to every
law with (P2). Neither the law of the field nor the law of the array has to be a product measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace HDHC

variable {d : ℕ}

theorem coeffSigma_mono {U V : Set (Vec d)} (h : U ⊆ V) : coeffSigma d U ≤ coeffSigma d V := by
  refine MeasurableSpace.generateFrom_mono ?_
  rintro s ⟨e, e', φ, hφ, ht⟩
  exact ⟨e, e', φ, ⟨hφ.contDiff, hφ.hasCompactSupport, hφ.tsupport_subset.trans h⟩, ht⟩

/-- Cells at distance at least two in the maximum norm of `ℤ^d` have distance at least one. -/
theorem unitSeparated_iUnion_unitCell {A B : Set (Fin d → ℤ)}
    (h : ∀ z ∈ A, ∀ z' ∈ B, ¬ latticeNear d 2 z z') :
    UnitSeparated (⋃ z ∈ A, (unitCell z).toSet) (⋃ z ∈ B, (unitCell z).toSet) := by
  intro x y hx hy
  simp only [Set.mem_iUnion, exists_prop] at hx hy
  obtain ⟨z, hz, hx⟩ := hx
  obtain ⟨z', hz', hy⟩ := hy
  have h1 := h z hz z' hz'
  simp only [latticeNear, not_forall, not_lt] at h1
  obtain ⟨i, hi⟩ := h1
  refine le_trans ?_ (norm_le_pi_norm (x - y) i)
  have hi' : (2 : ℝ) ≤ |(z i : ℝ) - z' i| := by exact_mod_cast hi
  have hxi := hx i
  have hyi := hy i
  simp only [unitCell, intVec] at hxi hyi
  rw [Real.norm_eq_abs, Pi.sub_apply]
  rcases le_abs.1 hi' with h2 | h2
  · exact le_abs.2 (Or.inl (by linarith only [h2, hxi.1, hyi.2]))
  · exact le_abs.2 (Or.inr (by linarith only [h2, hxi.2, hyi.1]))

/-- (P2) gives (E2) with `g = 2` for the array of the cell data. -/
theorem isRangeDependent_of_isUnitRangeLaw {P : Measure (CoeffSpace d)} (hP : IsUnitRangeLaw P)
    {S : (Fin d → ℤ) → Type*} [∀ z, MeasurableSpace (S z)] (X : ∀ z, CoeffSpace d → S z)
    (hX : ∀ z, Measurable[coeffSigma d (unitCell z).toSet] (X z)) :
    IsRangeDependent (latticeNear d 2) (P.map fun a z => X z a) := by
  intro A B hAB
  have hm : ∀ D : Set (Fin d → ℤ), Measurable[coeffSigma d (⋃ z ∈ D, (unitCell z).toSet)]
      fun a => restrictTo (S := S) D fun z => X z a := by
    intro D
    refine @Measurable.of_eval _ _ _ (_) _ _ fun z => ?_
    exact (hX z).mono (coeffSigma_mono (Set.subset_biUnion_of_mem
      (u := fun z => (unitCell z).toSet) z.2)) le_rfl
  have hX' : Measurable fun a z => X z a :=
    Measurable.of_eval fun z => (hX z).mono (coeffSigma_le _) le_rfl
  have hr : ∀ D : Set (Fin d → ℤ), Measurable (restrictTo (S := S) D) :=
    fun D => Measurable.of_eval fun z => measurable_pi_apply _
  have hU : ∀ D : Set (Fin d → ℤ), MeasurableSet (⋃ z ∈ D, (unitCell z).toSet) :=
    fun D => MeasurableSet.biUnion D.to_countable fun z _ => (unitCell z).measurableSet
  have hind := hP _ _ (hU A) (hU B) (unitSeparated_iUnion_unitCell hAB)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Measure.map_apply hX' ((hr A hs).inter (hr B ht)), Measure.map_apply hX' (hr A hs),
    Measure.map_apply hX' (hr B ht)]
  exact (Indep_iff _ _ _).1 hind _ _ (hm A hs) (hm B ht)

end HDHC
