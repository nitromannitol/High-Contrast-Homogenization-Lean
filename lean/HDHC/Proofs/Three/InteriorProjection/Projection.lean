module

public import HDHC.Proofs.Three.AdaptiveProjection
public import HDHC.Proofs.Three.InteriorProjection.Compare
public import HDHC.Proofs.Three.SeparatedInteriors
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Defs.Three.FirstSize

/-!
# The projection inequality for the procedures of the cells

Helpers for `InteriorProjection.Stmt`. `SeparatedInteriors` replaces the procedures on the array by
procedures on the independent interiors of a grid, and `AdaptiveProjection` applies to these. The
load of a box is bounded by the conditional expectation of a sum of hitting probabilities, and the
part where it is large by a high moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.H7

variable {d : ℕ}

/-- The boxes within distance one of the cells of `s`. -/
noncomputable def nearBoxes (l : ℕ) (b : Fin d → ℤ) (s : Finset (Fin d → ℤ)) :
    Finset (Fin d → ℤ) :=
  insert 0 (s.biUnion fun i => Finset.Icc (fun q => (i q - b q) / l - 1)
    fun q => (i q - b q) / l + 1)

theorem mem_nearBoxes {l : ℕ} (hl : 2 ≤ l) {b j i i' : Fin d → ℤ} {s : Finset (Fin d → ℤ)}
    (hi : i ∈ gridInterior l b j) (hn : latticeNear d 2 i i') (hi' : i' ∈ s) :
    j ∈ nearBoxes l b s := by
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i', hi', Finset.mem_Icc.2 ?_⟩)
  have hl0 : (0 : ℤ) < l := by exact_mod_cast (show 0 < l by omega)
  have key : ∀ q, (i' q - b q) / l - 1 ≤ j q ∧ j q ≤ (i' q - b q) / l + 1 := by
    intro q
    have h1 := hi q
    have h2 := abs_lt.1 (hn q)
    have h3 : j q - 1 ≤ (i' q - b q) / l := by
      rw [Int.le_ediv_iff_mul_le hl0, sub_mul, one_mul, mul_comm]
      have : (2 : ℤ) ≤ l := by exact_mod_cast hl
      omega
    have h4 : (i' q - b q) / l < j q + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hl0, add_mul, one_mul, mul_comm (j q)]
      omega
    omega
  exact ⟨fun q => (key q).1, fun q => (key q).2⟩

theorem card_nearBoxes_le (l : ℕ) (b : Fin d → ℤ) (s : Finset (Fin d → ℤ)) :
    (nearBoxes l b s).card ≤ s.card * 3 ^ d + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
  rw [Pi.card_Icc]
  have h : ∀ q : Fin d, (Finset.Icc ((i q - b q) / l - 1) ((i q - b q) / l + 1)).card = 3 := by
    intro q
    rw [Int.card_Icc]
    omega
  rw [Finset.prod_congr rfl fun q _ => h q, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem iIndepFun_map_coord {I Ω : Type} [MeasurableSpace Ω] {β : I → Type}
    [∀ i, MeasurableSpace (β i)] (Q : Measure Ω) (Y : Ω → ∀ i, β i) (hY : Measurable Y)
    (h : iIndepFun (fun i x => Y x i) Q) :
    iIndepFun (fun i (y : ∀ i, β i) => y i) (Q.map Y) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s sets hs
  have h1 : MeasurableSet (⋂ i ∈ s, (fun y : ∀ i, β i => y i) ⁻¹' sets i) :=
    s.measurableSet_biInter fun i hi => measurable_pi_apply i (hs i hi)
  rw [Measure.map_apply hY h1]
  have h2 := h s hs
  refine Eq.trans (by congr 1; ext; simp) (h2.trans (Finset.prod_congr rfl fun i hi => ?_))
  rw [Measure.map_apply hY (measurable_pi_apply i (hs i hi))]
  rfl

/-- The part where the load is large, by a high moment of a bound for the load. -/
theorem lintegral_sq_mul_load_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {G : Ω → ℝ} (hG : Measurable G) {p c : Ω → ℝ≥0∞} (hc : Measurable c)
    (hpc : ∀ᵐ x ∂Q, p x ≤ c x) {R : ℝ≥0} (hR : 0 < R) (k : ℕ) {M : ℝ≥0∞}
    (hM : lqNorm (2 * k + 2 : ℕ) c Q ≤ M) :
    ∫⁻ x, ENNReal.ofReal (G x ^ 2) * {y | (R : ℝ≥0∞) < p y}.indicator p x ∂Q ≤
      ((R : ℝ≥0∞)⁻¹) ^ k * ((∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂Q) ^ (1 / 2 : ℝ) * M ^ (k + 1)) := by
  have hR0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
  have hRt : (R : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have h1 : ∫⁻ x, ENNReal.ofReal (G x ^ 2) * {y | (R : ℝ≥0∞) < p y}.indicator p x ∂Q ≤
      ((R : ℝ≥0∞)⁻¹) ^ k * ∫⁻ x, ENNReal.ofReal (G x ^ 2) * c x ^ (k + 1) ∂Q := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hR0))]
    refine lintegral_mono_ae (hpc.mono fun x hx => ?_)
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    by_cases h : (R : ℝ≥0∞) < p x
    · rw [Set.indicator_of_mem (show x ∈ {y | (R : ℝ≥0∞) < p y} from h)]
      refine le_trans ?_ (mul_le_mul' le_rfl (pow_le_pow_left' hx (k + 1)))
      calc p x = ((R : ℝ≥0∞)⁻¹) ^ k * ((R : ℝ≥0∞) ^ k * p x) := by
            rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hR0 hRt, one_pow, one_mul]
        _ ≤ ((R : ℝ≥0∞)⁻¹) ^ k * (p x ^ k * p x) :=
            mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' h.le k) le_rfl)
        _ = ((R : ℝ≥0∞)⁻¹) ^ k * p x ^ (k + 1) := by rw [pow_succ]
    · rw [Set.indicator_of_notMem (show x ∉ {y | (R : ℝ≥0∞) < p y} from h)]
      exact zero_le
  refine h1.trans (mul_le_mul' le_rfl ?_)
  have h2 := W8.lintegral_mul_sq_le (μ := Q) (f := fun x => ENNReal.ofReal (G x ^ 2))
    (g := fun x => c x ^ (k + 1)) (hG.pow_const 2).ennreal_ofReal.aemeasurable
    (hc.pow_const _).aemeasurable
  have h3 : ∀ x, ENNReal.ofReal (G x ^ 2) ^ 2 = ENNReal.ofReal (G x ^ 4) := fun x => by
    rw [← ENNReal.ofReal_pow (sq_nonneg _)]
    ring_nf
  have h4 : ∀ x, (c x ^ (k + 1)) ^ 2 = c x ^ ((2 * k + 2 : ℕ) : ℝ) := fun x => by
    rw [← pow_mul, ENNReal.rpow_natCast]
    ring_nf
  simp only [h3, h4] at h2
  have h5 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h5
  refine h5.trans (mul_le_mul' le_rfl ?_)
  have h6 : (∫⁻ x, c x ^ ((2 * k + 2 : ℕ) : ℝ) ∂Q) ^ (1 / 2 : ℝ) =
      lqNorm (2 * k + 2 : ℕ) c Q ^ (k + 1) := by
    unfold lqNorm
    rw [← ENNReal.rpow_natCast _ (k + 1), ← ENNReal.rpow_mul]
    congr 1
    push_cast
    field_simp
  rw [h6]
  exact pow_le_pow_left' hM _

/-- The projections of a function of the interiors on the records of finitely many procedures on
the array. -/
theorem interior_sum {l : ℕ} (b : Fin d → ℤ) {S : Type} [MeasurableSpace S]
    [StandardBorelSpace S] {Q : Measure (Sample d S)} [IsProbabilityMeasure Q] (hd : 1 ≤ d)
    (hl : 2 ≤ l) (hQ : IsRangeDependent (latticeNear d 2) Q) {J : Type} [Fintype J]
    (Ξ : J → Type) [∀ a, MeasurableSpace (Ξ a)] [∀ a, StandardBorelSpace (Ξ a)]
    (ν : ∀ a, Measure (Ξ a)) [∀ a, IsProbabilityMeasure (ν a)]
    (P : ∀ a, Procedure (Ξ a) fun _ : Fin d → ℤ => S) (hP : ∀ a, (P a).StopsAE (ν a) Q)
    (Qs : Finset (Fin d → ℤ))
    (hQs : ∀ a, ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν a, ((P a).record ξ x).queried ⊆ (Qs : Set (Fin d → ℤ)))
    (g : (∀ j : Fin d → ℤ, gridInterior l b j → S) → ℝ) (hg : Measurable g)
    (hg2 : MemLp (fun x => g (gridData l b x)) 2 Q) (hg0 : ∫ x, g (gridData l b x) ∂Q = 0)
    (h : (Fin d → ℤ) → Sample d S → ℝ) (R : ℝ≥0) (hR : 0 < R) (k : ℕ) {M : ℝ≥0∞}
    (hh0 : ∀ j x, 0 ≤ h j x) (hhm : ∀ j, MemLp (h j) (2 * k + 2 : ℕ) Q)
    (hhM : ∀ j, eLpNorm (h j) (2 * k + 2 : ℕ) Q ≤ M)
    (hhit : ∀ j, ∀ᵐ x ∂Q, ∑ a, (ν a {ξ | ∃ i ∈ gridInterior l b j,
      ∃ i' ∈ ((P a).record ξ x).queried, latticeNear d 2 i i'}).toReal ≤ h j x) :
    ∑ a, ∫⁻ p, ENNReal.ofReal (((ν a).prod Q)[fun p => g (gridData l b p.2) |
        MeasurableSpace.comap (P a).recordMap inferInstance] p ^ 2) ∂(ν a).prod Q ≤
      ENNReal.ofReal (8 * ((1 + Nat.clog 2 (nearBoxes l b Qs).card : ℕ) + 1) ^ 2) *
        (R * ∫⁻ x, ENNReal.ofReal (g (gridData l b x) ^ 2) ∂Q +
          (nearBoxes l b Qs).card * (((R : ℝ≥0∞)⁻¹) ^ k *
            ((∫⁻ x, ENNReal.ofReal (g (gridData l b x) ^ 4) ∂Q) ^ (1 / 2 : ℝ) *
              M ^ (k + 1)))) := by
  classical
  set Y : Sample d S → ∀ j : Fin d → ℤ, gridInterior l b j → S := gridData l b with hYd
  have hY : Measurable Y :=
    measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun i => measurable_pi_apply (i : Fin d → ℤ)
  have hprY : IsProbabilityMeasure (Q.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have h7 := SeparatedInteriors.proof
  have hind := iIndepFun_map_coord Q Y hY (h7 d l b S Unit (Measure.dirac ()) Q hd hl hQ).1
  have h7' := fun a => (h7 d l b S (Ξ a) (ν a) Q hd hl hQ).2 (P a) (hP a)
  choose Ξ' mΞ' sΞ' ν' pν' P' hP' hle hprob using h7'
  set A := nearBoxes l b Qs with hA
  have hAne : A.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hrec : ∀ a, Measurable (P' a).recordMap := fun a =>
    (RecordLocality.proof (Fin d → ℤ) (Ξ' a) _ (P' a)).1
  have hmem : ∀ a j, MeasurableSet {q : Ξ' a × (∀ j : Fin d → ℤ, gridInterior l b j → S) |
      j ∈ ((P' a).recordMap q).queried} := fun a j =>
    hrec a (RecordW1.measurableSet_mem_queried j)
  -- outside `A` the original procedures do not come near
  have hq : ∀ a, ∀ j ∉ A, ∀ᵐ x ∂Q, ν a {ξ | ∃ i ∈ gridInterior l b j,
      ∃ i' ∈ ((P a).record ξ x).queried, latticeNear d 2 i i'} = 0 := by
    intro a j hj
    filter_upwards [hQs a] with x hx
    refine measure_eq_zero_iff_ae_notMem.2 (hx.mono fun ξ hξ => ?_)
    rintro ⟨i, hi, i', hi', hn⟩
    exact hj (mem_nearBoxes hl hi hn (hξ hi'))
  have hsub : ∀ a, ∀ᵐ x ∂(ν' a).prod (Q.map Y), ((P' a).recordMap x).queried ⊆ A := by
    intro a
    have h1 : ∀ j ∉ A, ∀ᵐ x ∂(ν' a).prod (Q.map Y), j ∉ ((P' a).recordMap x).queried := by
      intro j hj
      rw [ae_iff]
      simp only [not_not]
      rw [Measure.prod_apply_symm (hmem a j), lintegral_eq_zero_iff
        (measurable_measure_prodMk_right (hmem a j))]
      refine (ae_map_iff hY.aemeasurable
        (measurableSet_eq_fun (measurable_measure_prodMk_right (hmem a j))
          measurable_const)).2 ?_
      have hz : Q[fun x => (ν a {ξ | ∃ i ∈ gridInterior l b j,
          ∃ i' ∈ ((P a).record ξ x).queried, latticeNear d 2 i i'}).toReal |
            MeasurableSpace.comap Y inferInstance] =ᵐ[Q] 0 := by
        have : (fun x => (ν a {ξ | ∃ i ∈ gridInterior l b j,
            ∃ i' ∈ ((P a).record ξ x).queried, latticeNear d 2 i i'}).toReal) =ᵐ[Q] 0 := by
          filter_upwards [hq a j hj] with x hx
          rw [hx]; rfl
        exact (condExp_congr_ae this).trans (by rw [condExp_zero])
      filter_upwards [hprob a j, hz] with x hx hx0
      change (ν' a {ξ | j ∈ ((P' a).record ξ (Y x)).queried}).toReal ≤
        (Q[fun x => (ν a {ξ | ∃ i ∈ gridInterior l b j,
          ∃ i' ∈ ((P a).record ξ x).queried, latticeNear d 2 i i'}).toReal |
            MeasurableSpace.comap Y inferInstance]) x at hx
      rw [hx0] at hx
      have := le_antisymm hx ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (measure_ne_top _ _)
    have h2 : ∀ᵐ x ∂(ν' a).prod (Q.map Y), ∀ j, j ∉ A → j ∉ ((P' a).recordMap x).queried := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j ∈ A
      · exact Filter.Eventually.of_forall fun _ h => absurd hj h
      · filter_upwards [h1 j hj] with x hx _ using hx
    filter_upwards [h2] with x hx j hj
    by_contra hjA
    exact hx j hjA hj
  have hgm : MemLp g 2 (Q.map Y) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hY.aemeasurable).2 hg2
  have hgm0 : ∫ y, g y ∂Q.map Y = 0 := by
    rw [integral_map hY.aemeasurable hg.aestronglyMeasurable]
    exact hg0
  have h6 := AdaptiveProjection.proof (Fin d → ℤ) J (fun j => gridInterior l b j → S) (Q.map Y)
    hind Ξ' ν' P' 1 A hAne hP' hsub g hg hgm hgm0 R hR
  simp only [Pi.one_apply, ENNReal.coe_one, one_mul] at h6
  -- the load of a box
  have hmY : MeasurableSpace.comap Y inferInstance ≤
      (inferInstance : MeasurableSpace (Sample d S)) :=
    hY.comap_le
  set c : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun j x =>
    ENNReal.ofReal ((Q[h j | MeasurableSpace.comap Y inferInstance]) x) with hc
  have hcm : ∀ j, Measurable (c j) := fun j =>
    (stronglyMeasurable_condExp.mono hmY).measurable.ennreal_ofReal
  set p : (Fin d → ℤ) → (∀ j : Fin d → ℤ, gridInterior l b j → S) → ℝ≥0∞ := fun j y =>
    ∑ a, ν' a {ξ | j ∈ ((P' a).record ξ y).queried} with hp
  have hpm : ∀ j, Measurable (p j) := fun j =>
    Finset.measurable_fun_sum _ fun a _ => measurable_measure_prodMk_right (hmem a j)
  have hpc : ∀ j, ∀ᵐ x ∂Q, p j (Y x) ≤ c j x := by
    intro j
    have h1k : (1 : ℝ≥0∞) ≤ (2 * k + 2 : ℕ) := by exact_mod_cast (show 1 ≤ 2 * k + 2 by omega)
    have hhi : Integrable (h j) Q := (hhm j).integrable h1k
    set f : J → Sample d S → ℝ := fun a x => (ν a {ξ | ∃ i ∈ gridInterior l b j,
      ∃ i' ∈ ((P a).record ξ x).queried, latticeNear d 2 i i'}).toReal with hf
    have hall : ∀ᵐ x ∂Q, ∀ a, (ν' a {ξ | j ∈ ((P' a).record ξ (Y x)).queried}).toReal ≤
        (Q[f a | MeasurableSpace.comap Y inferInstance]) x := ae_all_iff.2 fun a => hprob a j
    have hfi : ∀ a, Integrable (f a) Q := by
      intro a
      have hPm := (RecordLocality.proof (Fin d → ℤ) (Ξ a) (fun _ => S) (P a)).1
      have h1 : MeasurableSet {q : Ξ a × Sample d S | ∃ i ∈ gridInterior l b j,
          ∃ i' ∈ ((P a).record q.1 q.2).queried, latticeNear d 2 i i'} := by
        have h2 : {q : Ξ a × Sample d S | ∃ i ∈ gridInterior l b j,
              ∃ i' ∈ ((P a).record q.1 q.2).queried, latticeNear d 2 i i'} =
            ⋃ (i ∈ gridInterior l b j) (i' : Fin d → ℤ) (_ : latticeNear d 2 i i'),
              (P a).recordMap ⁻¹' {w | i' ∈ w.queried} := by
          ext q
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, Procedure.recordMap]
          constructor
          · rintro ⟨i, hi, i', hi', hn⟩
            exact ⟨i, hi, i', hn, hi'⟩
          · rintro ⟨i, hi, i', hn, hi'⟩
            exact ⟨i, hi, i', hi', hn⟩
        rw [h2]
        exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
          MeasurableSet.iUnion fun i' => MeasurableSet.iUnion fun _ =>
            hPm (RecordW1.measurableSet_mem_queried i')
      have h3 : Measurable (f a) :=
        (measurable_measure_prodMk_right (μ := ν a) h1).ennreal_toReal
      refine Integrable.of_bound h3.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hsum : ∀ᵐ x ∂Q, ∑ a, (Q[f a | MeasurableSpace.comap Y inferInstance]) x ≤
        (Q[h j | MeasurableSpace.comap Y inferInstance]) x := by
      have h1 := condExp_finsetSum (μ := Q) (s := Finset.univ) (f := f)
        (fun a _ => hfi a) (MeasurableSpace.comap Y inferInstance)
      have h2 : Q[∑ a, f a | MeasurableSpace.comap Y inferInstance] ≤ᵐ[Q]
          Q[h j | MeasurableSpace.comap Y inferInstance] := by
        refine condExp_mono (integrable_finsetSum' _ fun a _ => hfi a) hhi ?_
        filter_upwards [hhit j] with x hx
        rw [Finset.sum_apply]
        exact hx
      filter_upwards [h1, h2] with x h1x h2x
      rw [h1x, Finset.sum_apply] at h2x
      exact h2x
    filter_upwards [hall, hsum] with x hx hs
    have h3 : p j (Y x) = ENNReal.ofReal
        (∑ a, (ν' a {ξ | j ∈ ((P' a).record ξ (Y x)).queried}).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [h3]
    exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun a _ => hx a).trans hs)
  have hcM : ∀ j, lqNorm (2 * k + 2 : ℕ) (c j) Q ≤ M := by
    intro j
    have h1k : (1 : ℝ≥0∞) ≤ (2 * k + 2 : ℕ) := by exact_mod_cast (show 1 ≤ 2 * k + 2 by omega)
    have h1 := (eLpNorm_condExp_le_eLpNorm (μ := Q)
      (m := MeasurableSpace.comap Y inferInstance) (h j) h1k).trans (hhM j)
    refine le_trans (le_of_eq ?_) h1
    have h2 : 0 ≤ᵐ[Q] Q[h j | MeasurableSpace.comap Y inferInstance] :=
      condExp_nonneg (Filter.Eventually.of_forall (hh0 j))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by
        exact_mod_cast (show 2 * k + 2 ≠ 0 by omega)) (ENNReal.natCast_ne_top _)
      (stronglyMeasurable_condExp.mono hmY).aestronglyMeasurable, ENNReal.toReal_natCast]
    unfold lqNorm
    refine congrArg (· ^ _) (lintegral_congr_ae (h2.mono fun x hx => ?_))
    simp only [hc, Real.enorm_eq_ofReal hx]
  -- the conclusion
  have htail : ∀ j, ∫⁻ y, ENNReal.ofReal (g y ^ 2) *
        {y | (R : ℝ≥0∞) < p j y}.indicator (p j) y ∂Q.map Y ≤
      ((R : ℝ≥0∞)⁻¹) ^ k *
        ((∫⁻ x, ENNReal.ofReal (g (Y x) ^ 4) ∂Q) ^ (1 / 2 : ℝ) * M ^ (k + 1)) := by
    intro j
    rw [lintegral_map ((hg.pow_const 2).ennreal_ofReal.fun_mul
      ((hpm j).indicator (measurableSet_lt measurable_const (hpm j)))) hY]
    have h1 := lintegral_sq_mul_load_le (Q := Q) (G := fun x => g (Y x)) (hg.comp hY)
      (p := fun x => p j (Y x)) (hcm j) (hpc j) hR k (hcM j)
    exact h1
  have hint : ∀ n : ℕ, ∫⁻ y, ENNReal.ofReal (g y ^ n) ∂Q.map Y =
      ∫⁻ x, ENNReal.ofReal (g (Y x) ^ n) ∂Q := fun n =>
    lintegral_map (hg.pow_const n).ennreal_ofReal hY
  refine (Finset.sum_le_sum fun a _ => hle a g hg hgm).trans (h6.trans ?_)
  have hsumA : ∫⁻ y, ENNReal.ofReal (g y ^ 2) *
        ∑ i ∈ A, {y | (R : ℝ≥0∞) < p i y}.indicator (p i) y ∂Q.map Y ≤
      A.card * (((R : ℝ≥0∞)⁻¹) ^ k *
        ((∫⁻ x, ENNReal.ofReal (g (Y x) ^ 4) ∂Q) ^ (1 / 2 : ℝ) * M ^ (k + 1))) := by
    simp only [Finset.mul_sum]
    rw [lintegral_finsetSum A (f := fun i y => ENNReal.ofReal (g y ^ 2) *
        {y | (R : ℝ≥0∞) < p i y}.indicator (p i) y)
      fun i _ => (hg.pow_const 2).ennreal_ofReal.fun_mul
        ((hpm i).indicator (measurableSet_lt measurable_const (hpm i)))]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => htail i).trans_eq ?_
    rw [nsmul_eq_mul]
  have h8 : (8 * ((((1 + Nat.clog 2 A.card : ℕ)) : ℝ≥0∞) + 1) ^ 2) =
      ENNReal.ofReal (8 * (((1 + Nat.clog 2 A.card : ℕ) : ℝ) + 1) ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
    norm_num
  rw [h8, hint 2]
  exact mul_le_mul' le_rfl (add_le_add le_rfl hsumA)

end HDHC.H7
