module

public import Mathlib.Probability.Independence.Basic

/-!
# Two facts on independent variables

Helper for `RedrawBlocks.Stmt` (node R2-blocks): grouping two independences, and adding an
independent seed.
-/

public section

open MeasureTheory ProbabilityTheory

namespace HDHC.RecordW1

variable {Ω α β γ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace Ξ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

/-- If `X` is independent of `(Y, Z)` and `Y` of `Z`, then `(X, Y)` is independent of `Z`. -/
theorem indepFun_prodMk_left_of_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h₁ : IndepFun X (fun ω => (Y ω, Z ω)) μ) (h₂ : IndepFun Y Z μ) :
    IndepFun (fun ω => (X ω, Y ω)) Z μ := by
  have hXY : IndepFun X Y μ := h₁.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY]
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
    (hY.prodMk hZ).aemeasurable).1 h₁
  rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 h₂] at h1
  have hcomp : (fun ω => ((X ω, Y ω), Z ω)) =
      MeasurableEquiv.prodAssoc.symm ∘ fun ω => (X ω, (Y ω, Z ω)) := rfl
  rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (hX.prodMk (hY.prodMk hZ)), h1, ← Measure.prodAssoc_prod,
    MeasurableEquiv.map_symm_map]

/-- A seed with a product measure can be added to one of two independent variables. -/
theorem indepFun_prod_seed {ν : Measure Ξ} [IsProbabilityMeasure ν] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hZ : Measurable Z) (h : IndepFun X Z μ) :
    IndepFun (fun p : Ξ × Ω => (p.1, X p.2)) (fun p => Z p.2) (ν.prod μ) := by
  have hXs : Measurable fun p : Ξ × Ω => (p.1, X p.2) :=
    measurable_fst.prodMk (hX.comp measurable_snd)
  have hZs : Measurable fun p : Ξ × Ω => Z p.2 := hZ.comp measurable_snd
  have h1 : (ν.prod μ).map (fun p => (p.1, X p.2)) = ν.prod (μ.map X) := by
    have := Measure.map_prod_map ν μ measurable_id hX
    rw [Measure.map_id] at this
    exact this.symm
  have h2 : (ν.prod μ).map (fun p => Z p.2) = μ.map Z := by
    have hc : (fun p : Ξ × Ω => Z p.2) = Z ∘ Prod.snd := rfl
    rw [hc, ← Measure.map_map hZ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have h3 : (ν.prod μ).map (fun p => (p.1, (X p.2, Z p.2))) =
      ν.prod ((μ.map X).prod (μ.map Z)) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).1 h]
    have := Measure.map_prod_map ν μ measurable_id (hX.prodMk hZ)
    rw [Measure.map_id] at this
    exact this.symm
  rw [indepFun_iff_map_prod_eq_prod_map_map hXs.aemeasurable hZs.aemeasurable, h1, h2]
  have hcomp : (fun p : Ξ × Ω => ((p.1, X p.2), Z p.2)) =
      MeasurableEquiv.prodAssoc.symm ∘ fun p => (p.1, (X p.2, Z p.2)) := rfl
  have h4 : Measurable fun p : Ξ × Ω => (p.1, (X p.2, Z p.2)) :=
    measurable_fst.prodMk ((hX.comp measurable_snd).prodMk (hZ.comp measurable_snd))
  rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable h4, h3,
    ← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map]

end HDHC.RecordW1
