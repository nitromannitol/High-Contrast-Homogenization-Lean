module

public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Almost sure properties under an image law

Helper for `CutExists`: an almost sure property of `f x` holds almost surely for the image law,
without any measurability of the property.
-/

public section

open MeasureTheory ProbabilityTheory

namespace HDHC.X10

/-- An almost sure property of `f x` holds almost surely for the image law, without any
measurability of the property. -/
theorem ae_map_of_ae_comp {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β] [MeasurableEq β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → β}
    (hf : Measurable f) {p : β → Prop} (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ y ∂μ.map f, p y := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have : μ = 0 := Subsingleton.elim _ _
    simp [this]
  have h1 : (μ.map f).compProd (condDistrib id f μ) = μ.map fun a => (f a, id a) := by
    exact compProd_map_condDistrib (X := f) (Y := (id : Ω → Ω)) (μ := μ) hf.aemeasurable
      measurable_id.aemeasurable
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hG : MeasurableSet {q : β × Ω | q.1 = f q.2 ∧ q.2 ∉ N} :=
    (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)).inter
      (measurable_snd hNm.compl)
  have h2 : ∀ᵐ q ∂(μ.map f).compProd (condDistrib id f μ), q.1 = f q.2 ∧ q.2 ∉ N := by
    rw [h1, ae_map_iff (hf.prodMk measurable_id).aemeasurable hG]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact ⟨rfl, hx⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with y hy
  obtain ⟨x, hx1, hx2⟩ := hy.exists
  have hx1 : y = f x := hx1
  by_contra hp
  exact hx2 (hN (by simpa [← hx1] using hp))

end HDHC.X10
