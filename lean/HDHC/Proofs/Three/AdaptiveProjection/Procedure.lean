module

public import HDHC.Proofs.Three.AdaptiveProjection.FixedSeeds
public import HDHC.Proofs.Three.AdaptiveProjection.Reader
public import HDHC.Proofs.Walk.RecordLocality
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The record of one procedure

Helpers for `AdaptiveProjection.Stmt`. For a procedure which stops with all queries in `A`, the
second moment of `E[F | record]` is at most `Σ_{i∈A} E[incr i ²]`, the increments being those of the
reading `reads P A ξ` (`integral_sq_condExp_record_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

variable {I : Type} [DecidableEq I] [Countable I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
  {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, S i) → ℝ} {A : Finset I}
  {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {P : Procedure Ξ S}

/-- **The record sees no more than the increments.** -/
theorem integral_sq_condExp_record_le (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hF0 : ∫ x, F x ∂Measure.infinitePi μ = 0)
    (hstop : P.StopsAE ν (Measure.infinitePi μ))
    (hquer : ∀ᵐ q ∂ν.prod (Measure.infinitePi μ), (P.recordMap q).queried ⊆ (A : Set I)) :
    ∫ q, ((ν.prod (Measure.infinitePi μ))[fun q => F q.2 |
        MeasurableSpace.comap P.recordMap inferInstance]) q ^ 2 ∂ν.prod (Measure.infinitePi μ) ≤
      ∑ i ∈ A, ∫ ξ, ∫ x, incr μ F A (fun x => reads P A ξ x A.card) i x ^ 2
        ∂Measure.infinitePi μ ∂ν := by
  classical
  set Q := Measure.infinitePi μ
  set ρ := ν.prod Q
  obtain ⟨hmr, hstopm, hloc, -, -⟩ := RecordLocality.proof I Ξ S P
  let L : Ξ → (∀ i, S i) → List I := fun ξ x => reads P A ξ x A.card
  have hL : ∀ ξ, IsReading A (L ξ) := fun ξ => isReading_reads P A ξ
  have hm : ∀ l, MeasurableSet {q : Ξ × ∀ i, S i | L q.1 q.2 = l} := fun l =>
    measurableSet_reads (P := P) (A := A) A.card l
  have hmξ : ∀ ξ l, MeasurableSet {x | L ξ x = l} := fun ξ l =>
    measurable_prodMk_left (x := ξ) (hm l)
  -- the good set
  let G0 : Set (Ξ × ∀ i, S i) :=
    {q | P.Stops q.1 q.2 ∧ (P.recordMap q).queried ⊆ (A : Set I)}
  have hG0 : MeasurableSet G0 := by
    refine hstopm.inter ?_
    have : {q : Ξ × ∀ i, S i | (P.recordMap q).queried ⊆ (A : Set I)} =
        ⋂ i : I, {q | i ∈ (P.recordMap q).queried → i ∈ A} := by
      ext q
      simp [Set.subset_def]
    change MeasurableSet {q : Ξ × ∀ i, S i | (P.recordMap q).queried ⊆ (A : Set I)}
    rw [this]
    refine .iInter fun i => ?_
    by_cases hi : i ∈ A
    · simp [hi]
    · simp only [hi, imp_false]
      exact (hmr (RecordW1.measurableSet_mem_queried i)).compl
  have hGae : ∀ᵐ q ∂ρ, q ∈ G0 := by
    filter_upwards [hstop, hquer] with q h1 h2
    exact ⟨h1, h2⟩
  have hgood : ∀ q ∈ G0, ((L q.1 q.2).toFinset : Set I) = (P.recordMap q).queried :=
    fun q hq => toFinset_reads hq.1 hq.2
  -- the conditional expectation as a function of the record
  have hle : MeasurableSpace.comap P.recordMap inferInstance ≤ Prod.instMeasurableSpace :=
    hmr.comap_le
  have hFs : MemLp (fun q : Ξ × ∀ i, S i => F q.2) 2 ρ := hF2.comp_snd ν
  set G := ρ[fun q => F q.2 | MeasurableSpace.comap P.recordMap inferInstance] with hGdef
  have hG2 : MemLp G 2 ρ := hFs.condExp one_le_two
  have hGsm : StronglyMeasurable[MeasurableSpace.comap P.recordMap inferInstance] G :=
    stronglyMeasurable_condExp
  obtain ⟨h, hh, hGh⟩ := hGsm.measurable.exists_eq_measurable_comp
  let H : Ξ × (∀ i, S i) → ℝ := G0.indicator G
  have hHm : Measurable H := by
    exact (hGsm.mono hle).measurable.indicator hG0
  have hHG : H =ᵐ[ρ] G := by
    filter_upwards [hGae] with q hq
    exact Set.indicator_of_mem hq _
  have hH2 : MemLp H 2 ρ := hG2.ae_eq hHG.symm
  -- `H` is determined by the entries which are read
  have hHdet : ∀ ξ x x', (∀ i ∈ (L ξ x).toFinset, x i = x' i) → H (ξ, x) = H (ξ, x') := by
    intro ξ x x' hxx
    have hLL : L ξ x' = L ξ x := (hL ξ).congr x x' fun i hi => hxx i (List.mem_toFinset.2 hi)
    have transfer : ∀ y y' : ∀ i, S i, (ξ, y) ∈ G0 → L ξ y' = L ξ y →
        (∀ i ∈ (L ξ y).toFinset, y i = y' i) →
        (ξ, y') ∈ G0 ∧ P.record ξ y' = P.record ξ y := by
      intro y y' hy _ hyy
      have h1 := hloc ξ y y' hy.1 fun i hi => by
        refine hyy i ?_
        rw [← Finset.mem_coe, hgood (ξ, y) hy]
        exact hi
      refine ⟨⟨h1.1, ?_⟩, h1.2⟩
      change (P.record ξ y').queried ⊆ (A : Set I)
      rw [h1.2]
      exact hy.2
    have eqG : ∀ y y' : ∀ i, S i, P.record ξ y' = P.record ξ y → G (ξ, y') = G (ξ, y) := by
      intro y y' hr
      rw [hGh]
      exact congrArg h hr
    by_cases hx : (ξ, x) ∈ G0
    · obtain ⟨h1, h2⟩ := transfer x x' hx hLL hxx
      rw [show H (ξ, x) = G (ξ, x) from Set.indicator_of_mem hx _,
        show H (ξ, x') = G (ξ, x') from Set.indicator_of_mem h1 _, eqG x x' h2]
    · have hx' : (ξ, x') ∉ G0 := fun hx' => by
        refine hx (transfer x' x hx' hLL.symm fun i hi => ?_).1
        rw [hLL] at hi
        exact (hxx i hi).symm
      rw [show H (ξ, x) = 0 from Set.indicator_of_notMem hx _,
        show H (ξ, x') = 0 from Set.indicator_of_notMem hx' _]
  -- the sum of the increments
  let γ : Ξ × (∀ i, S i) → ℝ := fun q => ∑ i ∈ A, incr μ F A (L q.1) i q.2
  have hγm : Measurable γ := Finset.measurable_sum _ fun i _ => measurable_incr_joint hF hm i
  have hE : MemLp (fun x => ∑ i ∈ A, envelope μ F A i x) 2 Q :=
    memLp_finsetSum _ fun i _ => memLp_envelope hF hF2 i
  have hγ2 : MemLp γ 2 ρ :=
    (hE.comp_snd ν).of_le hγm.aestronglyMeasurable (.of_forall fun q =>
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_incr_le _ _ _)).trans (le_abs_self _))
  have hγT : ∀ ξ x, γ (ξ, x) = condMean μ F (L ξ x).toFinset x := by
    intro ξ x
    change ∑ i ∈ A, incr μ F A (L ξ) i x = _
    rw [sum_incr (hL ξ), condMean_empty, hF0, sub_zero]
  have hTs : ∀ ξ, IsStopping A fun x => (L ξ x).toFinset := fun ξ => (hL ξ).isStopping
  have hTm : ∀ ξ (t : Finset I), MeasurableSet {x | (L ξ x).toFinset = t} := by
    intro ξ t
    have : {x | (L ξ x).toFinset = t} = ⋃ l : {l : List I // l.toFinset = t}, {x | L ξ x = l} := by
      ext x
      simp
    rw [this]
    exact .iUnion fun l => hmξ ξ l
  -- the pairing with `H`
  have e1 : ∫ q, G q ^ 2 ∂ρ = ∫ q, H q * F q.2 ∂ρ := by
    have hint : Integrable (fun q => G q * F q.2) ρ := hG2.integrable_mul hFs
    have pull := condExp_mul_of_stronglyMeasurable_left (μ := ρ)
      (m := MeasurableSpace.comap P.recordMap inferInstance) hGsm hint
      (hFs.integrable one_le_two)
    have h1 : ∫ q, G q ^ 2 ∂ρ = ∫ q, G q * F q.2 ∂ρ := by
      rw [← integral_condExp (μ := ρ) (f := fun q => G q * F q.2) hle]
      refine integral_congr_ae ?_
      filter_upwards [pull] with q hq
      rw [show (fun q => G q * F q.2) = G * fun q => F q.2 from rfl, hq, Pi.mul_apply, pow_two]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hHG] with q hq
    rw [hq]
  have e2 : ∫ q, H q * F q.2 ∂ρ = ∫ q, H q * γ q ∂ρ := by
    have i1 : Integrable (fun q => H q * F q.2) ρ := hH2.integrable_mul hFs
    have i2 : Integrable (fun q => H q * γ q) ρ := hH2.integrable_mul hγ2
    rw [integral_prod _ i1, integral_prod _ i2]
    refine integral_congr_ae ?_
    have hsec : ∀ᵐ ξ ∂ν, Integrable (fun x => H (ξ, x) ^ 2) Q := hH2.integrable_sq.prod_right_ae
    filter_upwards [hsec] with ξ hξ
    have hHξ : MemLp (fun x => H (ξ, x)) 2 Q :=
      (memLp_two_iff_integrable_sq (hHm.comp measurable_prodMk_left).aestronglyMeasurable).2 hξ
    simp only [hγT]
    exact integral_mul_eq_integral_mul_condMean_stopping hF hF2 (hTs ξ) (hTm ξ) hHξ (hHdet ξ)
  -- the second moment of the sum of the increments
  have e3 : ∫ q, γ q ^ 2 ∂ρ = ∑ i ∈ A, ∫ ξ, ∫ x, incr μ F A (L ξ) i x ^ 2 ∂Q ∂ν := by
    have hsq : ∀ i, Integrable (fun q : Ξ × ∀ i, S i => incr μ F A (L q.1) i q.2 ^ 2) ρ := by
      intro i
      refine ((memLp_envelope hF hF2 i (A := A)).integrable_sq.comp_snd ν).mono'
        ((measurable_incr_joint hF hm i).pow_const 2).aestronglyMeasurable
        (.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (abs_le.1 (abs_incr_le _ _ _)).1 (abs_le.1 (abs_incr_le _ _ _)).2
    have hsum : ∀ ξ, ∫ x, γ (ξ, x) ^ 2 ∂Q = ∑ i ∈ A, ∫ x, incr μ F A (L ξ) i x ^ 2 ∂Q := by
      intro ξ
      have hinc : ∀ i, MemLp (incr μ F A (L ξ) i) 2 Q := fun i => memLp_incr hF hF2 (hmξ ξ) i
      have hγξ : MemLp (fun x => γ (ξ, x)) 2 Q := memLp_finsetSum _ fun i _ => hinc i
      have hdet : ∀ x x', (∀ i ∈ (L ξ x).toFinset, x i = x' i) → γ (ξ, x) = γ (ξ, x') :=
        fun x x' hxx => Finset.sum_congr rfl fun i _ => (incr_congr (hL ξ) hxx i).symm
      have h1 := integral_mul_eq_integral_mul_condMean_stopping hF hF2 (hTs ξ) (hTm ξ) hγξ hdet
      have h2 : ∫ x, γ (ξ, x) ^ 2 ∂Q = ∫ x, γ (ξ, x) * F x ∂Q := by
        rw [h1]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [← hγT, pow_two])
      have h3 : ∀ x, γ (ξ, x) * F x = ∑ i ∈ A, F x * incr μ F A (L ξ) i x := fun x => by
        rw [mul_comm]
        exact Finset.mul_sum _ _ _
      have h4 : ∀ i ∈ A, Integrable (fun x => F x * incr μ F A (L ξ) i x) Q := fun i _ =>
        hF2.integrable_mul (hinc i)
      rw [h2]
      simp only [h3]
      rw [integral_finsetSum _ h4]
      exact Finset.sum_congr rfl fun i _ => integral_mul_incr hF hF2 (hL ξ) (hmξ ξ) i
    rw [integral_prod _ hγ2.integrable_sq]
    simp only [hsum]
    exact integral_finsetSum _ fun i _ => (hsq i).integral_prod_left
  have eH : ∫ q, H q ^ 2 ∂ρ = ∫ q, G q ^ 2 ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [hHG] with q hq
    rw [hq]
  have cs := sq_integral_mul_le hH2 hγ2
  rw [← e2, ← e1, eH] at cs
  change ∫ q, G q ^ 2 ∂ρ ≤ _
  rw [← e3]
  have h0 : 0 ≤ ∫ q, G q ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  have h1 : 0 ≤ ∫ q, γ q ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact h1
  · refine le_of_mul_le_mul_left ?_ h
    rw [← pow_two]
    exact cs

end HDHC.AdaptiveProjection
