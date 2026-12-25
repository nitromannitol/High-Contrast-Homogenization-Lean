module

public import HDHC.Proofs.ThreeStart.IsotropicSamples.CellSamples
public import HDHC.Proofs.ThreeStart.LinearVariance.Moments
public import HDHC.Defs.Walk.Variance

/-!
# Isotropic averages: norms of weighted sums, and shifts

Target `IsotropicSamples.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.IsotropicT1

/-! ## Norms -/

section Norms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ}

theorem lqNorm_mono_ae {f g : Ω → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x ≤ g x) (hq : 0 ≤ q) :
    lqNorm q f μ ≤ lqNorm q g μ :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono fun _ hx => ENNReal.rpow_le_rpow hx hq))
    (by positivity)

theorem lqNorm_const [IsProbabilityMeasure μ] (c : ℝ≥0∞) (hq : 0 < q) :
    lqNorm q (fun _ => c) μ = c := by
  rw [lqNorm, lintegral_const, measure_univ, mul_one, one_div, ENNReal.rpow_rpow_inv hq.ne']

theorem lqNorm_const_mul {f : Ω → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) (hq : 0 < q) :
    lqNorm q (fun x => c * f x) μ = c * lqNorm q f μ := by
  rw [lqNorm, lqNorm, one_div]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul _ (hf.pow_const q),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne']

theorem lqNorm_add_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hq : 1 ≤ q) :
    lqNorm q (fun x => f x + g x) μ ≤ lqNorm q f μ + lqNorm q g μ :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hq

theorem lqNorm_sum_le {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hq : 1 ≤ q) : lqNorm q (fun x => ∑ i ∈ s, f i x) μ ≤ ∑ i ∈ s, lqNorm q (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
    simp [lqNorm, ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (lqNorm_add_le (hf i) (Finset.measurable_sum s fun j _ => hf j) hq).trans
      (add_le_add le_rfl ih)

theorem lintegral_le_lqNorm [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hq : 1 ≤ q) : ∫⁻ x, f x ∂μ ≤ lqNorm q f μ := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    simp [lqNorm]
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent h)
    (f := f) (g := 1) hf.aemeasurable aemeasurable_const
  simpa [lqNorm] using h1

/-- Weighted sums of squares. -/
theorem sq_sum_le {ι : Type*} (s : Finset ι) (θ y : ι → ℝ) {Θ : ℝ} (hθ : ∑ i ∈ s, |θ i| ≤ Θ) :
    (∑ i ∈ s, θ i * y i) ^ 2 ≤ Θ * ∑ i ∈ s, |θ i| * y i ^ 2 := by
  have h1 : (∑ i ∈ s, θ i * y i) ^ 2 ≤ (∑ i ∈ s, |θ i|) * ∑ i ∈ s, |θ i| * y i ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ => le_of_eq ?_
    rw [mul_pow, ← sq_abs (θ i)]
    ring
  exact h1.trans (mul_le_mul_of_nonneg_right hθ
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))

theorem lqNorm_sq_sum_le {ι : Type*} (s : Finset ι) (θ : ι → ℝ) {y : ι → Ω → ℝ} {Θ : ℝ}
    {M : ℝ≥0∞} (hθ : ∑ i ∈ s, |θ i| ≤ Θ) (hy : ∀ i, Measurable (y i)) (hq : 1 ≤ q)
    (hM : ∀ i ∈ s, lqNorm q (fun x => ENNReal.ofReal (y i x ^ 2)) μ ≤ M) :
    lqNorm q (fun x => ENNReal.ofReal ((∑ i ∈ s, θ i * y i x) ^ 2)) μ ≤
      ENNReal.ofReal (Θ ^ 2) * M := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
  have hΘ : 0 ≤ Θ := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans hθ
  have hm : ∀ i, Measurable fun x => ENNReal.ofReal (y i x ^ 2) := fun i =>
    ((hy i).pow_const 2).ennreal_ofReal
  have h1 : ∀ x, ENNReal.ofReal ((∑ i ∈ s, θ i * y i x) ^ 2) ≤
      ENNReal.ofReal Θ * ∑ i ∈ s, ENNReal.ofReal |θ i| * ENNReal.ofReal (y i x ^ 2) := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (sq_sum_le s θ (fun i => y i x) hθ)).trans_eq ?_
    rw [ENNReal.ofReal_mul hΘ, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (abs_nonneg _))
  refine (lqNorm_mono_ae (Filter.Eventually.of_forall h1) hq0.le).trans ?_
  have hm' : ∀ i, Measurable fun x => ENNReal.ofReal |θ i| * ENNReal.ofReal (y i x ^ 2) :=
    fun i => (hm i).const_mul _
  rw [lqNorm_const_mul (Finset.measurable_sum s fun i _ => hm' i) _ hq0, sq,
    ENNReal.ofReal_mul hΘ, mul_assoc]
  refine mul_le_mul_right ((lqNorm_sum_le s hm' hq).trans ?_) _
  have h2 : ∑ i ∈ s, ENNReal.ofReal |θ i| ≤ ENNReal.ofReal Θ := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal hθ
  refine le_trans ?_ (mul_le_mul_left h2 M)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [lqNorm_const_mul (hm i) _ hq0]
  exact mul_le_mul_right (hM i hi) _

/-- The norm of a weighted sum of centred variables with the common mean `m`. -/
theorem lqNorm_centred_le [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    {Y : ι → Ω → ℝ} {Θ m : ℝ} {G : ℝ≥0∞} (hθ : ∑ i ∈ s, |θ i| ≤ Θ) (hY : ∀ i, Measurable (Y i))
    (hq : 1 ≤ q) (hG : ∀ i ∈ s, lqNorm q (fun x => ENNReal.ofReal (Y i x ^ 2)) μ ≤ G)
    (hm : ENNReal.ofReal (m ^ 2) ≤ G) :
    lqNorm q (fun x => ENNReal.ofReal ((∑ i ∈ s, θ i * (Y i x - m)) ^ 2)) μ ≤
      ENNReal.ofReal (Θ ^ 2) * (4 * G) := by
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
  refine lqNorm_sq_sum_le s θ hθ (fun i => (hY i).sub_const m) hq fun i hi => ?_
  have hmY : Measurable fun x => ENNReal.ofReal (Y i x ^ 2) := ((hY i).pow_const 2).ennreal_ofReal
  have h1 : ∀ x, ENNReal.ofReal ((Y i x - m) ^ 2) ≤
      2 * ENNReal.ofReal (Y i x ^ 2) + 2 * ENNReal.ofReal (m ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (Y i x + m)])
  refine (lqNorm_mono_ae (Filter.Eventually.of_forall h1) hq0.le).trans ?_
  refine (lqNorm_add_le (hmY.const_mul _) measurable_const hq).trans ?_
  rw [lqNorm_const_mul hmY _ hq0, lqNorm_const _ hq0,
    show (4 : ℝ≥0∞) * G = 2 * G + 2 * G by rw [← add_mul]; norm_num]
  exact add_le_add (mul_le_mul_right (hG i hi) _) (mul_le_mul_right hm _)

theorem sq_integral_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (∫ x, Y x ∂μ) ^ 2 ≤ ∫ x, Y x ^ 2 ∂μ := by
  have h1 := ProbabilityTheory.variance_eq_sub hY
  have h2 := ProbabilityTheory.variance_nonneg Y μ
  simp only [Pi.pow_apply] at h1
  linarith

/-- The second moment about the mean of `V`, through an approximation `X`. -/
theorem integral_sq_sub_le [IsProbabilityMeasure μ] {V X : Ω → ℝ} (hV : MemLp V 2 μ)
    (hX : MemLp X 2 μ) :
    ∫ x, (V x - ∫ y, V y ∂μ) ^ 2 ∂μ ≤
      2 * ∫ x, (X x - ∫ y, X y ∂μ) ^ 2 ∂μ + 2 * ∫ x, (V x - X x) ^ 2 ∂μ := by
  set a := ∫ y, X y ∂μ with ha
  set c := ∫ y, V y ∂μ with hc
  have hVa : MemLp (fun x => V x - a) 2 μ := hV.sub (memLp_const a)
  have hXa : MemLp (fun x => X x - a) 2 μ := hX.sub (memLp_const a)
  have hVX : MemLp (fun x => V x - X x) 2 μ := hV.sub hX
  have hVc : MemLp (fun x => V x - c) 2 μ := hV.sub (memLp_const c)
  have hV1 : Integrable V μ := hV.integrable one_le_two
  have h1 : ∫ x, (V x - c) ^ 2 ∂μ ≤ ∫ x, (V x - a) ^ 2 ∂μ := by
    have h2 : ∀ x, (V x - a) ^ 2 = (V x - c) ^ 2 + (2 * (c - a) * (V x - c) + (c - a) ^ 2) :=
      fun x => by ring
    have h3 : Integrable (fun x => 2 * (c - a) * (V x - c)) μ :=
      (hV1.sub (integrable_const c)).const_mul _
    have h4 : ∫ x, (V x - c) ∂μ = 0 := by
      rw [integral_sub hV1 (integrable_const c), integral_const]
      simp [hc]
    have h5 : ∫ x, (2 * (c - a) * (V x - c) + (c - a) ^ 2) ∂μ = (c - a) ^ 2 := by
      rw [integral_add h3 (integrable_const _), integral_const_mul, h4, integral_const]
      simp
    rw [integral_congr_ae (Filter.Eventually.of_forall h2),
      integral_add hVc.integrable_sq (by fun_prop), h5]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine h1.trans ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hXa.integrable_sq.const_mul _) (hVX.integrable_sq.const_mul _)]
  refine integral_mono hVa.integrable_sq
    ((hXa.integrable_sq.const_mul _).add (hVX.integrable_sq.const_mul _)) fun x => ?_
  have : V x - a = (X x - a) + (V x - X x) := by ring
  simp only [this]
  nlinarith [sq_nonneg (X x - a - (V x - X x))]

end Norms

/-! ## Shifts -/

section Shift

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem lintegral_shift (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {f : Sample d S → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f (shiftSample z x) ∂E.law = ∫⁻ x, f x ∂E.law := by
  have hsm : Measurable (shiftSample (S := S) z) :=
    Measurable.of_eval fun w => measurable_pi_apply (w + z)
  conv_rhs => rw [← hE.stationary z]
  rw [lintegral_map hf hsm]

theorem field_shift (z : Fin d → ℤ) (x : Sample d S) :
    E.field (shiftSample z x) 0 = E.field x z := by
  simp [WalkEnv.field, shiftSample]

theorem weights_shift (z : Fin d → ℤ) (x : Sample d S) :
    E.weights (shiftSample z x) 0 = E.weights x z := by
  simp [WalkEnv.weights, shiftSample]

/-- For stationary differences the voltage on the cell `z` is that of the shifted sample on the cell
`C_0`, up to a constant. -/
theorem cellVolt_shift (hd : 1 ≤ d) {v : Sample d S → Contact d n → ℝ}
    (hv : HasStationaryDiff E.law v) (z : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, ∃ κ : ℝ, cellVolt (v x) z = fun a => cellVolt (v (shiftSample z x)) 0 a + κ := by
  let a₀ : Terminal d n := ⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩
  filter_upwards [hv z] with x hx
  refine ⟨v x (glue z a₀) - v (shiftSample z x) (glue 0 a₀), funext fun a => ?_⟩
  have h : ∀ b : Terminal d n, shiftContact z (glue 0 b) = glue z b := by
    intro b
    refine Prod.ext ?_ rfl
    change (if b.positive then 0 else 0 - Pi.single b.dir 1) + z =
      if b.positive then z else z - Pi.single b.dir 1
    split_ifs <;> abel
  have h1 := hx (glue 0 a) (glue 0 a₀)
  rw [h, h] at h1
  simp only [cellVolt]
  linarith

theorem measurable_cellE (hmap : ∀ a b, Measurable fun y => E.map y a b)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) (z : Fin d → ℤ) :
    Measurable fun x => cellE (E.field x) z (v x) := by
  simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec]
  refine Finset.measurable_sum _ fun a _ => (hv _).mul (Finset.measurable_sum _ fun b _ => ?_)
  exact ((hmap a b).comp (measurable_pi_apply z)).mul (hv _)

end Shift

end HDHC.IsotropicT1
