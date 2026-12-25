module

public import HDHC.Statements.Three.LayerChange
public import HDHC.Statements.Compact.LocalMeasurement
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Compact.LowerLevelFields.Cost
public import HDHC.Proofs.ThreeStart.AdjointFar
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Three.EllipsoidExit
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Proofs.Three.UnitTestVariance.Box
public import HDHC.Proofs.Three.UnitTestVariance.Geometry
public import HDHC.Proofs.Three.LayerChange.Count
public import HDHC.Proofs.Three.LayerChange.Regions

/-!
# The sum of the square roots of the mean local costs of a unit test

Helper for node AC19c. For a unit test at the length of the level, `Σ_z (E Φ_z)^{1/2} ≲_T (V_r /
V_S)^{1/2}`, where `Φ_z` is the weighted local cost. Near the data this is Cauchy-Schwarz with the
total cost; in the middle region C17a (`LocalMeasurement`) makes the costs negligible; far away
`AdjointFar` does.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

open CompactK2

/-- `∫ 1_B Y Z ≤ μ(B)^{1/4} ‖Y‖₄ ‖Z‖₂`. -/
theorem lintegral_indicator_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {B : Set α}
    (hB : MeasurableSet B) {Y Z : α → ℝ≥0∞} (hY : Measurable Y) (hZ : Measurable Z) :
    ∫⁻ x, B.indicator (fun x => Y x * Z x) x ∂μ ≤
      μ B ^ (1 / 4 : ℝ) * lqNorm 4 Y μ * lqNorm 2 Z μ := by
  have hsq : ∀ y : ℝ≥0∞, y ^ (2 : ℝ) = y ^ 2 := fun y => by norm_cast
  have h1 : ∫⁻ x, B.indicator (fun x => Y x * Z x) x ∂μ =
      ∫⁻ x, (B.indicator Y * Z) x ∂μ := by
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := B.indicator Y) (g := Z) (hY.indicator hB).aemeasurable hZ.aemeasurable
  have h3 : ∫⁻ x, B.indicator Y x ^ (2 : ℝ) ∂μ =
      ∫⁻ x, ((B.indicator (1 : α → ℝ≥0∞)) * fun x => Y x ^ (2 : ℝ)) x ∂μ := by
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := B.indicator 1) (g := fun x => Y x ^ (2 : ℝ))
    (measurable_one.indicator hB).aemeasurable (hY.pow_const _).aemeasurable
  have h5 : ∫⁻ x, B.indicator (1 : α → ℝ≥0∞) x ^ (2 : ℝ) ∂μ = μ B := by
    rw [← lintegral_indicator_one hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have h6 : ∫⁻ x, (Y x ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ = ∫⁻ x, Y x ^ (4 : ℝ) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [h5, h6, ← h3] at h4
  rw [h1]
  refine h2.trans (mul_le_mul_left ?_ _)
  refine (ENNReal.rpow_le_rpow h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  unfold lqNorm
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- A finite supremum of measurable functions is measurable. -/
theorem measurable_finset_sup_ennreal {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : Measurable fun x => s.sup fun i => f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    simp only [Finset.sup_insert]
    exact (hf i).sup ih

/-- The numerical step of the near region. -/
theorem sum_near_numbers {d : ℕ} {P T Vl V N c1 c2 c3 δ₀ δL δ τ : ℝ} (hP : 2 ≤ P) (hT : 1 ≤ T)
    (hVl : 0 < Vl) (hτ : 0 ≤ τ) (hN : 0 ≤ N) (hδ₀ : (d : ℝ) * δ₀ / 2 + 2 * δL ≤ δ)
    (hV : V ≤ N * P ^ c1 * T ^ ((d : ℝ) * δ₀ / 2) * (Vl * τ)) (hc3 : 0 ≤ c3) :
    V * (c3 * ((P ^ c2 * T ^ δL) * (T ^ δL * Vl⁻¹))) ≤
      (N * c3) * P ^ (c1 + c2) * T ^ δ * τ := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hA : 0 ≤ c3 * ((P ^ c2 * T ^ δL) * (T ^ δL * Vl⁻¹)) := by
    refine mul_nonneg hc3 (mul_nonneg ?_ (mul_nonneg ?_ (inv_nonneg.2 hVl.le)))
    · exact mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _)
    · exact Real.rpow_nonneg hT0.le _
  refine (mul_le_mul_of_nonneg_right hV hA).trans ?_
  have h1 : T ^ ((d : ℝ) * δ₀ / 2) * T ^ δL * T ^ δL ≤ T ^ δ := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have h2 : N * P ^ c1 * T ^ ((d : ℝ) * δ₀ / 2) * (Vl * τ) *
      (c3 * ((P ^ c2 * T ^ δL) * (T ^ δL * Vl⁻¹))) =
      (N * c3) * P ^ (c1 + c2) * (T ^ ((d : ℝ) * δ₀ / 2) * T ^ δL * T ^ δL) * τ := by
    rw [Real.rpow_add hP0]
    field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ?_) hτ
  exact mul_nonneg (mul_nonneg hN hc3) (Real.rpow_nonneg hP0.le _)

/-- The square root of a bound `C P^c T^e τ`. -/
theorem rpow_half_le_sqrt {X : ℝ≥0∞} {Y : ℝ} (h : X ≤ ENNReal.ofReal Y) :
    X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√Y) := by
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
  by_cases hY : 0 ≤ Y
  · rw [ENNReal.ofReal_rpow_of_nonneg hY (by norm_num), Real.sqrt_eq_rpow]
  · rw [Real.sqrt_eq_zero'.2 (le_of_not_ge hY), ENNReal.ofReal_of_nonpos (le_of_not_ge hY),
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]

section Regions

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S}

/-- The costs near the data: the sum of the means is at most the mean of the maximum of the
weights times the total cost. -/
theorem near_region_le (k : ℕ) {a : ℝ} (ha : 0 ≤ a) {f : Sample d S → (Fin d → ℤ) → ℝ}
    (hfm : ∀ z, Measurable fun x => f x z) (hM : W8.IsMeasurableEnv W)
    (hgood : ∀ᵐ x ∂W.law, (∀ z, 1 ≤ W.weights x z) ∧ ∀ z, 0 ≤ f x z)
    (A N : Finset (Fin d → ℤ)) (hA : ∀ z ∈ N, latticeBox k z ⊆ A) :
    ∑ z ∈ N, ∫⁻ x, W8.weighted W k a (f x) x z ∂W.law ≤
      (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) ^ a * (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) *
        ∫⁻ x, (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ a) *
          (∑' w, ENNReal.ofReal (f x w)) ∂W.law := by
  have hm : ∀ z, Measurable fun x => W8.weighted W k a (f x) x z := fun z =>
    W8.measurable_weighted hM _ _ hfm z
  rw [← lintegral_finsetSum _ fun z _ => hm z, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha (ENNReal.natCast_ne_top _))
      (ENNReal.natCast_ne_top _))]
  refine lintegral_mono_ae ?_
  filter_upwards [hgood] with x hx
  set C : ℝ≥0∞ := (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) with hC
  set Y : ℝ≥0∞ := A.sup fun w => ENNReal.ofReal (W.weights x w) ^ a with hY
  have h1 : ∀ z ∈ N, W8.weighted W k a (f x) x z ≤
      C ^ a * Y * ENNReal.ofReal (∑ w ∈ latticeBox k z, f x w) := fun z hz =>
    weighted_le_sup hx.1 k z ha (hA z hz) (f x)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (sum_box_ofReal_le k N hx.2) _).trans (le_of_eq ?_)
  rw [← hC]
  ring

/-- A cost in the middle region: it is small off the bad event. -/
theorem middle_region_le (k : ℕ) {a : ℝ} (ha : 0 ≤ a) {f : Sample d S → (Fin d → ℤ) → ℝ}
    (hfm : ∀ z, Measurable fun x => f x z) (hM : W8.IsMeasurableEnv W) (A : Finset (Fin d → ℤ))
    (z : Fin d → ℤ) (hA : latticeBox k z ⊆ A) {B : Set (Sample d S)}
    {F : ℝ≥0∞} (hF : F ≠ ∞)
    (hgood : ∀ᵐ x ∂W.law, (∀ z, 1 ≤ W.weights x z) ∧ (∀ z, 0 ≤ f x z) ∧
      (x ∉ B → ENNReal.ofReal (∑ w ∈ latticeBox k z, f x w) ≤
        F * ∑' w, ENNReal.ofReal (f x w))) :
    ∫⁻ x, W8.weighted W k a (f x) x z ∂W.law ≤
      (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) ^ a *
        (F * (∫⁻ x, (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ a) *
            (∑' w, ENNReal.ofReal (f x w)) ∂W.law) +
          ∫⁻ x, B.indicator (fun x => (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ a) *
            (∑' w, ENNReal.ofReal (f x w))) x ∂W.law) := by
  set C : ℝ≥0∞ := (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) with hC
  set YZ : Sample d S → ℝ≥0∞ := fun x => (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ a) *
    (∑' w, ENNReal.ofReal (f x w)) with hYZ
  have hYZm : Measurable YZ := by
    refine (measurable_finset_sup_ennreal A fun w => ?_).mul
      (Measurable.tsum fun w => (hfm w).ennreal_ofReal)
    exact ((hM.weights w).ennreal_ofReal).pow_const a
  have hCa : C ^ a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ha (ENNReal.natCast_ne_top _)
  have h1 : ∀ᵐ x ∂W.law, W8.weighted W k a (f x) x z ≤
      C ^ a * (F * YZ x + B.indicator YZ x) := by
    filter_upwards [hgood] with x hx
    refine (weighted_le_sup hx.1 k z ha hA (f x)).trans ?_
    rw [mul_assoc, ← hC]
    refine mul_le_mul_right ?_ _
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      exact le_add_left (mul_le_mul_right (box_ofReal_le_tsum k z hx.2.1) _)
    · rw [Set.indicator_of_notMem hxB, add_zero]
      refine (mul_le_mul_right (hx.2.2 hxB) _).trans (le_of_eq ?_)
      rw [hYZ]
      ring
  refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ hCa, lintegral_add_left (hYZm.const_mul _),
    lintegral_const_mul' _ _ hF]

/-- A cost in the far region, by the second moments. -/
theorem far_region_le (k : ℕ) {a : ℝ} {f : Sample d S → (Fin d → ℤ) → ℝ}
    (hfm : ∀ z, Measurable fun x => f x z) (hM : W8.IsMeasurableEnv W) (z : Fin d → ℤ) {F : ℝ≥0∞}
    (hF : F ≠ ∞)
    (hgood : ∀ᵐ x ∂W.law, ENNReal.ofReal (∑ w ∈ latticeBox k z, f x w) ≤
      F * ∑' w, ENNReal.ofReal (f x w)) :
    ∫⁻ x, W8.weighted W k a (f x) x z ∂W.law ≤
      F * ((∫⁻ x, ENNReal.ofReal (W8.wsum W k x z) ^ (2 * a) ∂W.law) ^ (1 / 2 : ℝ) *
        lqNorm 2 (fun x => ∑' w, ENNReal.ofReal (f x w)) W.law) := by
  set Z : Sample d S → ℝ≥0∞ := fun x => ∑' w, ENNReal.ofReal (f x w) with hZ
  have hZm : Measurable Z := Measurable.tsum fun w => (hfm w).ennreal_ofReal
  have hwm : Measurable fun x => ENNReal.ofReal (W8.wsum W k x z) ^ a :=
    ((W8.measurable_wsum hM k z).ennreal_ofReal).pow_const a
  have h1 : ∀ᵐ x ∂W.law, W8.weighted W k a (f x) x z ≤
      F * (ENNReal.ofReal (W8.wsum W k x z) ^ a * Z x) := by
    filter_upwards [hgood] with x hx
    refine (mul_le_mul_right hx _).trans (le_of_eq ?_)
    rw [hZ]
    ring
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ hF]
  refine mul_le_mul_right ?_ _
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq W.law Real.HolderConjugate.two_two hwm.aemeasurable
    hZm.aemeasurable).trans (le_of_eq ?_)
  unfold lqNorm
  congr 2
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_mul, mul_comm]

end Regions

end HDHC.H5
