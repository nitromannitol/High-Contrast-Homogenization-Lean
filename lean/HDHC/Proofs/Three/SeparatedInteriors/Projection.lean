module

public import HDHC.Defs.Walk.Record
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Projections on records with the same joint law

Helpers for `SeparatedInteriors.Stmt`. If `(Y', g W')` has the law of `(Y, W)`, then the projection
of `G Y` on `W` is not larger in `L²` than that of `G Y'` on `W'`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.SeparatedInteriors

theorem lintegral_ofReal_sq_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- Projections of a function of `Y` on two records with the same joint law with `Y`. -/
theorem lintegral_condExp_sq_le_of_map_eq {Ω Ω' T R R' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    [MeasurableSpace R] [MeasurableSpace R']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    {Y : Ω → T} {Y' : Ω' → T} {W : Ω → R} {W' : Ω' → R'} {g : R' → R}
    (hY : Measurable Y) (hY' : Measurable Y') (hW : Measurable W) (hW' : Measurable W')
    (hg : Measurable g)
    (h : μ'.map (fun p => (Y' p, g (W' p))) = μ.map (fun p => (Y p, W p)))
    {G : T → ℝ} (hG : Measurable G) (hG2 : MemLp (fun p => G (Y p)) 2 μ)
    (hG2' : MemLp (fun p => G (Y' p)) 2 μ') :
    ∫⁻ x, ENNReal.ofReal ((μ[fun p => G (Y p) | MeasurableSpace.comap W inferInstance]) x ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal
        ((μ'[fun p => G (Y' p) | MeasurableSpace.comap W' inferInstance]) x ^ 2) ∂μ' := by
  have hgW : Measurable fun p => g (W' p) := hg.comp hW'
  have hs : μ'.map (fun p => (g (W' p), Y' p)) = μ.map (fun p => (W p, Y p)) := by
    have := congrArg (Measure.map Prod.swap) h
    rwa [Measure.map_map measurable_swap (hY'.prodMk hgW),
      Measure.map_map measurable_swap (hY.prodMk hW)] at this
  have hk : condDistrib Y' (fun p => g (W' p)) μ' = condDistrib Y W μ := by
    rw [condDistrib, condDistrib]; congr 1
  have hW1 : μ'.map (fun p => g (W' p)) = μ.map W := by
    have := congrArg (Measure.map Prod.fst) hs
    rwa [Measure.map_map measurable_fst (hgW.prodMk hY'),
      Measure.map_map measurable_fst (hW.prodMk hY)] at this
  have e1 := condExp_ae_eq_integral_condDistrib (μ := μ) hW hY.aemeasurable hG.stronglyMeasurable
    (hG2.integrable (by norm_num))
  have e2 := condExp_ae_eq_integral_condDistrib (μ := μ') hgW hY'.aemeasurable
    hG.stronglyMeasurable (hG2'.integrable (by norm_num))
  have hm : Measurable fun w => ENNReal.ofReal ((∫ y, G y ∂condDistrib Y W μ w) ^ 2) := by
    have : StronglyMeasurable fun w => ∫ y, G y ∂condDistrib Y W μ w :=
      hG.stronglyMeasurable.integral_kernel
    exact (this.measurable.pow_const 2).ennreal_ofReal
  have a1 : ∫⁻ x, ENNReal.ofReal
        ((μ[fun p => G (Y p) | MeasurableSpace.comap W inferInstance]) x ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal ((μ'[fun p => G (Y' p) |
          MeasurableSpace.comap (fun p => g (W' p)) inferInstance]) x ^ 2) ∂μ' := by
    calc _ = ∫⁻ x, ENNReal.ofReal ((∫ y, G y ∂condDistrib Y W μ (W x)) ^ 2) ∂μ :=
          lintegral_congr_ae (e1.mono fun x hx => by simp only [hx])
      _ = ∫⁻ w, ENNReal.ofReal ((∫ y, G y ∂condDistrib Y W μ w) ^ 2) ∂μ.map W :=
          (lintegral_map hm hW).symm
      _ = ∫⁻ w, ENNReal.ofReal ((∫ y, G y ∂condDistrib Y W μ w) ^ 2)
          ∂μ'.map fun p => g (W' p) := by rw [hW1]
      _ = ∫⁻ x, ENNReal.ofReal ((∫ y, G y ∂condDistrib Y W μ (g (W' x))) ^ 2) ∂μ' :=
          lintegral_map hm hgW
      _ = _ := lintegral_congr_ae (e2.mono fun x hx => by simp only [hx, hk])
  rw [a1, lintegral_ofReal_sq_eq _ _ integrable_condExp.aestronglyMeasurable,
    lintegral_ofReal_sq_eq _ _ integrable_condExp.aestronglyMeasurable]
  have hle : MeasurableSpace.comap (fun p => g (W' p)) inferInstance ≤
      MeasurableSpace.comap W' inferInstance := by
    rintro s ⟨t, ht, rfl⟩
    exact ⟨g ⁻¹' t, hg ht, rfl⟩
  have tow := condExp_condExp_of_le (μ := μ') (f := fun p => G (Y' p)) hle hW'.comap_le
  gcongr
  rw [← eLpNorm_congr_ae tow]
  exact eLpNorm_condExp_le_eLpNorm _ (by norm_num)

end HDHC.SeparatedInteriors
