module

public import HDHC.Statements.Walk.WalkMeasurable
public import HDHC.Proofs.Walk.AffineEnvironment.Field
public import HDHC.Proofs.Walk.LossMoments.Weights
public import HDHC.Proofs.Walk.StationaryParts
public import HDHC.Proofs.Walk.AffineResolvent.Geometry
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Moments of the weights near `C_0` and measurability of the massive voltage

Helpers of packet W7: the norm of a variable bounded by a multiple of another one, the moments of
the largest weight near `C_0`, the mass of `P_0`, and the measurability of the rates of the joined
network.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U : ℝ}

theorem lqNorm_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q)
    {Z Y : Ω → ℝ≥0∞} {C : ℝ≥0∞} (hY : Measurable Y) (h : ∀ᵐ x ∂μ, Z x ≤ C * Y x) :
    lqNorm q Z μ ≤ C * lqNorm q Y μ := by
  have hq0 : 0 < q := by linarith
  have h1 : ∫⁻ x, Z x ^ q ∂μ ≤ C ^ q * ∫⁻ x, Y x ^ q ∂μ := by
    rw [← lintegral_const_mul _ (hY.pow_const q)]
    refine lintegral_mono_ae (h.mono fun x hx => ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    exact ENNReal.rpow_le_rpow hx hq0.le
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, lqNorm]

theorem lqNorm_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ≥0∞) :
    lqNorm 1 Z μ = ∫⁻ x, Z x ∂μ := by
  simp [lqNorm]

/-- The maximum of the powers `a` of the weights of the cells within distance `k` of `C_0`. -/
noncomputable def weightMax (E : WalkEnv d n S) (k : ℕ) (a : ℝ) (x : Sample d S) : ℝ≥0∞ :=
  (latticeBox k 0).sup fun z => ENNReal.ofReal (E.weights x z) ^ a

theorem measurable_weightMax (hE : E.IsEnvironment s K U) (k : ℕ) (a : ℝ) :
    Measurable (weightMax E k a) :=
  measurable_sup_weights hE _ a

/-- The largest weight is a weight bound, and its power is below `weightMax`. -/
theorem exists_weightBound (E : WalkEnv d n S) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (x : Sample d S)
    (h0 : ∀ z, 0 ≤ E.weights x z) :
    ∃ h, WeightBound (E.weights x) k 0 h ∧ (∃ z, h = E.weights x z) ∧
      ENNReal.ofReal (h ^ a) ≤ weightMax E k a x := by
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image (latticeBox k (0 : Fin d → ℤ)) (E.weights x)
    ⟨0, self_mem_latticeBox _ _⟩
  refine ⟨E.weights x z, hmax, ⟨z, rfl⟩, ?_⟩
  rw [← ENNReal.ofReal_rpow_of_nonneg (h0 z) ha]
  exact Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ a) hz

theorem lqNorm_weightMax_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (k : ℕ) {a q : ℝ}
    (ha : 1 ≤ a) (hq : 1 ≤ q) :
    lqNorm q (weightMax E k a) E.law ≤
      ENNReal.ofReal (((2 * k + 1) ^ d : ℕ) * (2 * K) ^ max (s.cH (a * q)) 0) := by
  have h1 := lintegral_sup_weights_rpow_le hE hK (latticeBox k (0 : Fin d → ℤ)) ha hq
  rw [card_latticeBox] at h1
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans ?_
  have h2 : (1 : ℝ) ≤ (((2 * k + 1) ^ d : ℕ) : ℝ) * (2 * K) ^ max (s.cH (a * q)) 0 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_pow d (2 * k + 1) (by omega))
      (Real.one_le_rpow (by linarith) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 h2) ?_).trans_eq
    (ENNReal.rpow_one _)
  rw [div_le_one (by linarith)]
  exact hq

theorem lintegral_weightMax_lt_top (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (k : ℕ) {a : ℝ}
    (ha : 1 ≤ a) : ∫⁻ x, weightMax E k a x ∂E.law < ∞ := by
  rw [← lqNorm_one]
  exact (lqNorm_weightMax_le hE hK k ha le_rfl).trans_lt ENNReal.ofReal_lt_top

/-- The samples with a network field and a speed mass, with the constant at least one. -/
theorem ae_good (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, IsNetworkField U (max s.c 1) E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass (max s.c 1) s.k (E.field x) (E.weights x) (E.mass x) := by
  filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x h1 h2
  exact ⟨networkField_max_one h1, speedMass_max_one h1 h2⟩

theorem mass_nonneg_of_speedMass {c : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hm : IsSpeedMass c k A H m) (y : Contact d n) :
    0 ≤ m y :=
  (contactArea_pos d n).le.trans (hm.area_le y)

theorem measurable_faceSum_mass (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) :
    Measurable fun x => faceSum z fun y => E.mass x y := by
  simp only [faceSum]
  exact Finset.measurable_sum _ fun p _ => hE.measurable_mass _

theorem integrable_faceSum_mass (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) :
    Integrable (fun x => faceSum 0 fun y => E.mass x y) E.law := by
  set c₁ := max s.c 1 with hc₁
  have h1 : 1 ≤ c₁ := le_max_right _ _
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_faceSum_mass hE 0).aestronglyMeasurable ?_).1 ?_
  · filter_upwards [ae_good hE] with x hx
    exact Finset.sum_nonneg fun p _ => mass_nonneg_of_speedMass hx.2 _
  · have h2 : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum 0 fun y => E.mass x y) ≤
        ENNReal.ofReal c₁ * weightMax E s.k c₁ x := by
      filter_upwards [ae_good hE] with x hx
      obtain ⟨h, hwb, -, hle⟩ := exists_weightBound E s.k (zero_le_one.trans h1) x
        fun z => zero_le_one.trans (hx.1.one_le_H z)
      refine (ENNReal.ofReal_le_ofReal (hx.2.mass_le 0 h hwb)).trans ?_
      rw [ENNReal.ofReal_mul (zero_le_one.trans h1)]
      exact mul_le_mul_right hle _
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae h2)
    rw [lintegral_const_mul _ (measurable_weightMax hE _ _)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_weightMax_lt_top hE hK _ h1).ne

theorem measurable_rate (hE : E.IsEnvironment s K U) (c : Fin d → ℤ) (y z : Contact d n) :
    Measurable fun x => (globalNet (E.field x)).rate c y z := by
  simp only [globalNet]
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  split_ifs
  · exact ((measurable_map_entry hE c a b).neg).real_toNNReal
  · exact measurable_const

theorem measurable_volt (hmeas : WalkMeasurable.Stmt) {S : Type} [MeasurableSpace S]
    {E : WalkEnv d n S} (hE : E.IsEnvironment s K U) (p : Vec d) (t : ℝ) (y : Contact d n) :
    Measurable fun x => E.volt p t x y :=
  (hmeas (Fin d → ℤ) (Contact d n) (Sample d S) (fun x => E.walk t x) (measurable_rate hE)
    hE.measurable_mass measurable_const measurable_const).2.2.2 y _ fun _ => measurable_const

/-- Two powers with constant factors are one power. -/
theorem add_mul_rpow_le {b A B x y : ℝ} (hb : 2 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : A * b ^ x + B * b ^ y ≤ b ^ (2 * (A + B) + x + y) := by
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : A + B ≤ b ^ (2 * (A + B)) := by
    have h2 : 1 ≤ 2 * Real.log b := by
      have := Real.log_le_log two_pos hb
      linarith [Real.log_two_gt_d9]
    have h3 : A + B ≤ Real.log b * (2 * (A + B)) := by
      have := mul_le_mul_of_nonneg_right h2 (add_nonneg hA hB)
      linear_combination this
    rw [Real.rpow_def_of_pos hb0]
    linarith [Real.add_one_le_exp (Real.log b * (2 * (A + B)))]
  have h4 : A * b ^ x + B * b ^ y ≤ (A + B) * b ^ (x + y) := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) hA)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) hB)
  rw [add_assoc, Real.rpow_add hb0]
  exact h4.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb0.le _))

end HDHC.WalkW7
