module

public import HDHC.Proofs.Three.AdaptiveProjection.Orthogonality

/-!
# A weighted family of readings: loads, pairing and energy

Helpers for `AdaptiveProjection.Stmt`. There are finitely many readings `L a ξ`, `a ∈ J`, each with
a seed `ξ` of law `ν a` and a weight `w a`. The load `p_i(x) = Σ_a w_a ν_a{ξ | i is read}`, the
pairing `Σ_a w_a Σ_i E[F · incr i · f(p_i)]` and the energy `Σ_a w_a Σ_i E[incr i ²]` are defined
here. All increments are dominated by one square integrable function of the array (`envelope`), for
every seed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  (μ : ∀ i, Measure (S i)) (F : (∀ i, S i) → ℝ) (A : Finset I)

/-- A bound for all increments at `i`. -/
noncomputable def envelope (i : I) (x : ∀ i, S i) : ℝ := ∑ l ∈ lists A, |step μ F l i x|

variable {μ F A}

theorem abs_incr_le (L : (∀ i, S i) → List I) (i : I) (x : ∀ i, S i) :
    |incr μ F A L i x| ≤ envelope μ F A i x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_begins_le l i)

theorem envelope_nonneg (i : I) (x : ∀ i, S i) : 0 ≤ envelope μ F A i x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem memLp_envelope [∀ i, IsProbabilityMeasure (μ i)] (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (i : I) :
    MemLp (envelope μ F A i) 2 (Measure.infinitePi μ) :=
  memLp_finsetSum _ fun l _ => (memLp_step hF hF2 l i).abs

/-- The increments are measurable jointly in a parameter and the array. -/
theorem measurable_incr_joint [∀ i, IsProbabilityMeasure (μ i)] [Countable I] {Y : Type*}
    [MeasurableSpace Y] (hF : Measurable F) {M : Y → (∀ i, S i) → List I}
    (hM : ∀ l, MeasurableSet {p : Y × ∀ i, S i | M p.1 p.2 = l}) (i : I) :
    Measurable fun p : Y × ∀ i, S i => incr μ F A (M p.1) i p.2 := by
  classical
  refine Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.mul (Measurable.ite ?_ measurable_const measurable_const)
    ((measurable_step hF l i).comp measurable_snd)
  have : {p : Y × ∀ i, S i | l ++ [i] <+: M p.1 p.2} =
      ⋃ m : {m : List I // l ++ [i] <+: m}, {p | M p.1 p.2 = m} := by
    ext p
    simp
  rw [this]
  exact .iUnion fun m => hM m

omit [DecidableEq I] in
theorem measurableSet_mem_reading [Countable I] {Y : Type*} [MeasurableSpace Y]
    {M : Y → (∀ i, S i) → List I} (hM : ∀ l, MeasurableSet {p : Y × ∀ i, S i | M p.1 p.2 = l})
    (i : I) : MeasurableSet {p : Y × ∀ i, S i | i ∈ M p.1 p.2} := by
  have : {p : Y × ∀ i, S i | i ∈ M p.1 p.2} = ⋃ m : {m : List I // i ∈ m}, {p | M p.1 p.2 = m} := by
    ext p
    simp
  rw [this]
  exact .iUnion fun m => hM m

/-! ## The family -/

variable {J : Type*} [Fintype J] {Ξ : J → Type*} [∀ a, MeasurableSpace (Ξ a)]
  (ν : ∀ a, Measure (Ξ a)) (w : J → ℝ) (L : ∀ a, Ξ a → (∀ i, S i) → List I)

/-- `p_i(x)`: the weighted probability that `i` is read. -/
noncomputable def load (i : I) (x : ∀ i, S i) : ℝ := ∑ a, w a * (ν a).real {ξ | i ∈ L a ξ x}

variable (μ F A)

/-- `Σ_a w_a Σ_i E[F · incr i · f(p_i)]`. -/
noncomputable def pairing (f : ℝ → ℝ) : ℝ :=
  ∑ a, w a * ∑ i ∈ A, ∫ ξ, ∫ x, F x * incr μ F A (L a ξ) i x * f (load ν w L i x)
    ∂Measure.infinitePi μ ∂ν a

/-- `Σ_a w_a Σ_i E[incr i ²]`. -/
noncomputable def energy : ℝ :=
  ∑ a, w a * ∑ i ∈ A, ∫ ξ, ∫ x, incr μ F A (L a ξ) i x ^ 2 ∂Measure.infinitePi μ ∂ν a

variable {μ F A ν w L}

omit [DecidableEq I] [∀ i, MeasurableSpace (S i)] in
theorem load_nonneg (hw : ∀ a, 0 ≤ w a) (i : I) (x : ∀ i, S i) : 0 ≤ load ν w L i x :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hw a) measureReal_nonneg

omit [DecidableEq I] [∀ i, MeasurableSpace (S i)] in
theorem load_le [∀ a, IsProbabilityMeasure (ν a)] (hw : ∀ a, 0 ≤ w a) (i : I) (x : ∀ i, S i) :
    load ν w L i x ≤ ∑ a, w a :=
  Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hw a) measureReal_le_one

omit [DecidableEq I] in
theorem measurable_load [∀ a, IsProbabilityMeasure (ν a)] [Countable I]
    (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l}) (i : I) :
    Measurable (load ν w L i) := by
  refine Finset.measurable_sum _ fun a _ => Measurable.const_mul ?_ _
  exact (measurable_measure_prodMk_right
    (measurableSet_mem_reading (hm a) i)).ennreal_toReal

theorem energy_nonneg (hw : ∀ a, 0 ≤ w a) : 0 ≤ energy μ F A ν w L :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hw a) <| Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

end HDHC.AdaptiveProjection
