module

public import HDHC.Proofs.Three.AdaptiveProjection.Loads

/-!
# Several readings of one array, one after the other

Helpers for `AdaptiveProjection.Stmt`. For readings `M 0, …, M (n-1)` of the same array, `roundSum`
is the sum of the increments of the reading `k` at the indices not read by the earlier ones. These
sums are orthogonal, which bounds their pairing with `F` (`sq_integral_mul_sum_roundSum_le`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

/-- The Cauchy–Schwarz inequality for square integrable functions. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, g x ^ 2 ∂ν := by
  have hfg : Integrable (fun x => f x * g x) ν := hf.integrable_mul hg
  have key : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂ν) * (s * s) + (-2 * ∫ x, f x * g x ∂ν) * s +
      ∫ x, g x ^ 2 ∂ν := by
    intro s
    have h : ∫ x, (s * f x - g x) ^ 2 ∂ν = (∫ x, f x ^ 2 ∂ν) * (s * s) +
        (-2 * ∫ x, f x * g x ∂ν) * s + ∫ x, g x ^ 2 ∂ν := by
      have e : ∀ x, (s * f x - g x) ^ 2 =
          (s * s) * f x ^ 2 + (-2 * s) * (f x * g x) + g x ^ 2 := fun x => by ring
      simp only [e]
      have i1 : Integrable (fun x => (s * s) * f x ^ 2) ν := hf.integrable_sq.const_mul _
      have i2 : Integrable (fun x => (-2 * s) * (f x * g x)) ν := hfg.const_mul _
      have i12 : Integrable (fun x => (s * s) * f x ^ 2 + (-2 * s) * (f x * g x)) ν := i1.add i2
      rw [integral_add i12 hg.integrable_sq, integral_add i1 i2, integral_const_mul,
        integral_const_mul]
      ring
    exact h ▸ integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith only [this]

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  (μ : ∀ i, Measure (S i)) (F : (∀ i, S i) → ℝ) (A : Finset I) {n : ℕ}

/-- The indices read before the reading `k`. -/
def seen (M : Fin n → (∀ i, S i) → List I) (k : Fin n) (x : ∀ i, S i) : Finset I :=
  (Finset.Iio k).biUnion fun j => (M j x).toFinset

/-- The sum of the increments of the reading `k` at the indices not read before. -/
noncomputable def roundSum (M : Fin n → (∀ i, S i) → List I) (k : Fin n) (x : ∀ i, S i) : ℝ :=
  ∑ i ∈ A, if i ∈ seen M k x then 0 else incr μ F A (M k) i x

variable {μ F A}

theorem abs_roundSum_le (M : Fin n → (∀ i, S i) → List I) (k : Fin n) (x : ∀ i, S i) :
    |roundSum μ F A M k x| ≤ ∑ i ∈ A, envelope μ F A i x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · simpa using envelope_nonneg i x
  · exact abs_incr_le _ _ _

omit [∀ i, MeasurableSpace (S i)] in
theorem mem_seen {M : Fin n → (∀ i, S i) → List I} {k : Fin n} {x : ∀ i, S i} {i : I} :
    i ∈ seen M k x ↔ ∃ j < k, i ∈ M j x := by
  simp [seen]

section Measurability

variable [∀ i, IsProbabilityMeasure (μ i)] [Countable I] {Y : Type*} [MeasurableSpace Y]
  {M : Y → Fin n → (∀ i, S i) → List I}

theorem measurableSet_mem_seen (hM : ∀ j l, MeasurableSet {p : Y × ∀ i, S i | M p.1 j p.2 = l})
    (k : Fin n) (i : I) : MeasurableSet {p : Y × ∀ i, S i | i ∈ seen (M p.1) k p.2} := by
  have : {p : Y × ∀ i, S i | i ∈ seen (M p.1) k p.2} =
      ⋃ j ∈ Finset.Iio k, {p | i ∈ M p.1 j p.2} := by
    ext p
    simp [mem_seen]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_mem_reading (M := fun y x => M y j x) (hM j) i

theorem measurable_roundSum (hF : Measurable F)
    (hM : ∀ j l, MeasurableSet {p : Y × ∀ i, S i | M p.1 j p.2 = l}) (k : Fin n) :
    Measurable fun p : Y × ∀ i, S i => roundSum μ F A (M p.1) k p.2 :=
  Finset.measurable_sum _ fun i _ => Measurable.ite (measurableSet_mem_seen hM k i)
    measurable_const (measurable_incr_joint (M := fun y x => M y k x) hF (hM k) i)

end Measurability

section Fixed

variable [∀ i, IsProbabilityMeasure (μ i)] [Countable I] {M : Fin n → (∀ i, S i) → List I}

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem measurableSet_mem_seen_fixed (hm : ∀ j l, MeasurableSet {x | M j x = l}) (k : Fin n)
    (i : I) : MeasurableSet {x | i ∈ seen M k x} := by
  have : {x | i ∈ seen M k x} =
      ⋃ j ∈ Finset.Iio k, ⋃ l : {l : List I // i ∈ l}, {x | M j x = l} := by
    ext x
    simp [mem_seen]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ => .iUnion fun l => hm j l

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem measurableSet_seen_eq (hm : ∀ j l, MeasurableSet {x | M j x = l}) (k : Fin n)
    (t : Finset I) : MeasurableSet {x | seen M k x = t} := by
  have : {x | seen M k x = t} = ⋂ i, {x | i ∈ seen M k x ↔ i ∈ t} := by
    ext x
    simp [Finset.ext_iff]
  rw [this]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ t
  · simpa only [hi, iff_true] using measurableSet_mem_seen_fixed hm k i
  · simpa only [hi, iff_false, Set.compl_ofPred] using (measurableSet_mem_seen_fixed hm k i).compl

theorem measurable_roundSum_fixed (hF : Measurable F) (hm : ∀ j l, MeasurableSet {x | M j x = l})
    (k : Fin n) : Measurable (roundSum μ F A M k) :=
  Finset.measurable_sum _ fun i _ => Measurable.ite (measurableSet_mem_seen_fixed hm k i)
    measurable_const (measurable_incr hF (hm k) i)

theorem memLp_roundSum (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (hm : ∀ j l, MeasurableSet {x | M j x = l}) (k : Fin n) :
    MemLp (roundSum μ F A M k) 2 (Measure.infinitePi μ) := by
  have hE : MemLp (fun x => ∑ i ∈ A, envelope μ F A i x) 2 (Measure.infinitePi μ) :=
    memLp_finsetSum _ fun i _ => memLp_envelope hF hF2 i
  exact hE.of_le (measurable_roundSum_fixed hF hm k).aestronglyMeasurable
    (.of_forall fun x => (abs_roundSum_le M k x).trans (le_abs_self _))

theorem integral_roundSum_mul (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (hM : ∀ j, IsReading A (M j)) (hm : ∀ j l, MeasurableSet {x | M j x = l})
    {k l : Fin n} (hkl : k < l) :
    ∫ x, roundSum μ F A M k x * roundSum μ F A M l x ∂Measure.infinitePi μ = 0 := by
  classical
  have hT : IsStopping A (seen M l) :=
    IsStopping.biUnion _ fun j _ => (hM j).isStopping
  have hTm := measurableSet_seen_eq hm l
  have hsub : ∀ x, seen M k x ⊆ seen M l x := fun x =>
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Iio_subset_Iio hkl.le)
  -- the sum of the round `k` is known before the round `l`
  have hH : ∀ x x', (∀ i ∈ seen M l x, x i = x' i) →
      roundSum μ F A M k x = roundSum μ F A M k x' := by
    intro x x' h
    have hk : (M k x).toFinset ⊆ seen M l x :=
      Finset.subset_biUnion_of_mem (fun j => (M j x).toFinset) (Finset.mem_Iio.2 hkl)
    have hTk : IsStopping A (seen M k) := IsStopping.biUnion _ fun j _ => (hM j).isStopping
    have e1 : seen M k x' = seen M k x := hTk.2 x x' fun i hi => h i (hsub x hi)
    simp only [roundSum, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [incr_congr (hM k) (fun j hj => h j (hk hj))]
  have e : ∀ x, roundSum μ F A M k x * roundSum μ F A M l x = ∑ i ∈ A,
      roundSum μ F A M k x * (if i ∈ seen M l x then 0 else incr μ F A (M l) i x) := fun x =>
    Finset.mul_sum _ _ _
  simp only [e]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_mul_incr_of_notMem hF hF2 (hM l) (hm l) hT hTm
      (memLp_roundSum hF hF2 hm k) hH i
  · intro i _
    have h2 : MemLp (fun x => if i ∈ seen M l x then 0 else incr μ F A (M l) i x) 2
        (Measure.infinitePi μ) :=
      (memLp_incr hF hF2 (hm l) i (A := A)).of_le (Measurable.ite
        (measurableSet_mem_seen_fixed hm l i) measurable_const
        (measurable_incr hF (hm l) i)).aestronglyMeasurable
        (.of_forall fun x => by split_ifs <;> simp)
    exact (memLp_roundSum hF hF2 hm k).integrable_mul h2

theorem integral_roundSum_sq_le (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (hM : ∀ j, IsReading A (M j)) (hm : ∀ j l, MeasurableSet {x | M j x = l}) (k : Fin n) :
    ∫ x, roundSum μ F A M k x ^ 2 ∂Measure.infinitePi μ ≤
      ∑ i ∈ A, ∫ x, incr μ F A (M k) i x ^ 2 ∂Measure.infinitePi μ := by
  classical
  have hT : IsStopping A (seen M k) :=
    IsStopping.biUnion _ fun j _ => (hM j).isStopping
  exact integral_sq_sum_incr_le hF hF2 (hM k) (hm k) hT (measurableSet_seen_eq hm k)

/-- The pairing of `F` with a combination of the sums of the rounds. -/
theorem sq_integral_mul_sum_roundSum_le (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hM : ∀ j, IsReading A (M j))
    (hm : ∀ j l, MeasurableSet {x | M j x = l}) (c : Fin n → ℝ) :
    (∫ x, F x * ∑ k, c k * roundSum μ F A M k x ∂Measure.infinitePi μ) ^ 2 ≤
      (∫ x, F x ^ 2 ∂Measure.infinitePi μ) * ∑ k, c k ^ 2 *
        ∑ i ∈ A, ∫ x, incr μ F A (M k) i x ^ 2 ∂Measure.infinitePi μ := by
  set Q := Measure.infinitePi μ
  let Z := roundSum μ F A M
  have hZ : ∀ k, MemLp (Z k) 2 Q := memLp_roundSum hF hF2 hm
  have hsum : MemLp (fun x => ∑ k, c k * Z k x) 2 Q :=
    memLp_finsetSum _ fun k _ => (hZ k).const_mul _
  refine (sq_integral_mul_le hF2 hsum).trans
    (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => sq_nonneg _))
  have hint : ∀ k l, Integrable (fun x => (c k * Z k x) * (c l * Z l x)) Q := fun k l =>
    ((hZ k).const_mul _).integrable_mul ((hZ l).const_mul _)
  have e : ∀ x, (∑ k, c k * Z k x) ^ 2 = ∑ k, ∑ l, (c k * Z k x) * (c l * Z l x) :=
    fun x => by rw [pow_two, Finset.sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hint k l, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · have : ∀ x, (c k * Z k x) * (c k * Z k x) = c k ^ 2 * Z k x ^ 2 := fun x => by ring
    simp only [this]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_roundSum_sq_le hF hF2 hM hm k) (sq_nonneg _)
  · intro l _ hlk
    have : ∀ x, (c k * Z k x) * (c l * Z l x) = (c k * c l) * (Z k x * Z l x) :=
      fun x => by ring
    simp only [this]
    rw [integral_const_mul]
    rcases lt_or_gt_of_ne hlk with h | h
    · simp only [mul_comm (Z k _)]
      rw [integral_roundSum_mul hF hF2 hM hm h, mul_zero]
    · rw [integral_roundSum_mul hF hF2 hM hm h, mul_zero]

end Fixed

end HDHC.AdaptiveProjection
