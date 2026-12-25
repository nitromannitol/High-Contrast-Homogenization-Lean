module

public import HDHC.Statements.Walk.StationaryParts
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Stationary pairs and their pairing

Helpers of packet W10.

* The class of stationary pairs is closed under sums and multiples, and contains the flat pairs.
* The pairing of the voltage of a stationary pair with a stationary current field has the mean
  `p · 𝔼 j_{C_0}`. This uses the statement of integration by parts `StationaryParts`.
* The pairing of two stationary pairs in the cell `C_z` is the one in `C_0` of the shifted sample.
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace HDHC.WalkW10

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-! ## The shift -/

theorem measurable_shiftSample (a : Fin d → ℤ) :
    Measurable (shiftSample a : Sample d S → Sample d S) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurePreserving_shiftSample {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
    (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) :
    MeasurePreserving (shiftSample a) E.law E.law :=
  ⟨measurable_shiftSample a, hE.stationary a⟩

/-! ## Sums and multiples of stationary pairs -/

theorem tendsto_lintegral_sq_add {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : ∀ k, AEStronglyMeasurable (f k) Q)
    (h1 : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (f k x ^ 2) ∂Q) atTop (𝓝 0))
    (h2 : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (g k x ^ 2) ∂Q) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((f k x + g k x) ^ 2) ∂Q) atTop (𝓝 0) := by
  have h : Tendsto (fun k => 2 * (∫⁻ x, ENNReal.ofReal (f k x ^ 2) ∂Q) +
      2 * ∫⁻ x, ENNReal.ofReal (g k x ^ 2) ∂Q) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofNat_ne_top)).add
      (ENNReal.Tendsto.const_mul h2 (.inr ENNReal.ofNat_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  have hm : AEMeasurable (fun x => 2 * ENNReal.ofReal (f k x ^ 2)) Q :=
    ((hf k).aemeasurable.pow_const 2).ennreal_ofReal.const_mul _
  dsimp only
  rw [← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top, ← lintegral_add_left' hm]
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f k x - g k x)])

variable {Q : Measure (Sample d S)} {p p' : Vec d} {u u' : Sample d S → Contact d n → ℝ}
  {h h' : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}

theorem isStationaryPair_add (hX : IsStationaryPair Q p u h)
    (hY : IsStationaryPair Q p' u' h') : IsStationaryPair Q (p + p') (u + u') (h + h') where
  measurable_volt y := (hX.measurable_volt y).add (hY.measurable_volt y)
  measurable_current z a := (hX.measurable_current z a).add (hY.measurable_current z a)
  volt_diff a := by
    filter_upwards [hX.volt_diff a, hY.volt_diff a] with x h1 h2 y y'
    simp only [Pi.add_apply]
    linear_combination h1 y y' + h2 y y'
  current_stationary a := by
    filter_upwards [hX.current_stationary a, hY.current_stationary a] with x h1 h2 z b
    simp only [Pi.add_apply, h1, h2]
  volt_sq a b := by
    refine ((hX.volt_sq a b).add (hY.volt_sq a b)).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, cellVolt]
    ring
  current_sq a := (hX.current_sq a).add (hY.current_sq a)
  isCurrentField := by
    filter_upwards [hX.isCurrentField, hY.isCurrentField] with x h1 h2
    exact isCurrentField_add h1 h2
  approx := by
    obtain ⟨ψ, h1, h2, h3⟩ := hX.approx
    obtain ⟨φ, k1, k2, k3⟩ := hY.approx
    refine ⟨ψ + φ, fun k y => (h1 k y).add (k1 k y), fun k a => ?_, fun a b => ?_⟩
    · filter_upwards [h2 k a, k2 k a] with x e1 e2 y
      simp only [Pi.add_apply, e1, e2]
    refine (tendsto_lintegral_sq_add (fun k => ?_) (h3 a b) (k3 a b)).congr fun k =>
      lintegral_congr fun x => ?_
    · refine (hX.volt_sq a b).aestronglyMeasurable.sub ((aestronglyMeasurable_const.add ?_).sub ?_)
      exacts [(h1 k (glue 0 a)).aestronglyMeasurable, (h1 k (glue 0 b)).aestronglyMeasurable]
    · congr 2
      simp only [Pi.add_apply, cellVolt, vecDot, add_mul, Finset.sum_add_distrib]
      ring

theorem isStationaryPair_smul (hX : IsStationaryPair Q p u h) (c c' : ℝ) :
    IsStationaryPair Q (c • p) (c • u) (c' • h) where
  measurable_volt y := (hX.measurable_volt y).const_mul c
  measurable_current z a := (hX.measurable_current z a).const_mul c'
  volt_diff a := by
    filter_upwards [hX.volt_diff a] with x h1 y y'
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * h1 y y'
  current_stationary a := by
    filter_upwards [hX.current_stationary a] with x h1 z b
    simp only [Pi.smul_apply, h1]
  volt_sq a b := by
    refine ((hX.volt_sq a b).const_mul c).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, cellVolt]
    ring
  current_sq a := (hX.current_sq a).const_mul c'
  isCurrentField := by
    filter_upwards [hX.isCurrentField] with x h1
    refine ⟨fun z => ?_, fun y => ?_⟩
    · have := h1.1 z
      simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this ⊢
      rw [this, mul_zero]
    · obtain ⟨z, a, rfl⟩ := exists_glue y
      have := h1.2 (glue z a)
      rw [glueSum_glue] at this ⊢
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_add, this, mul_zero]
  approx := by
    obtain ⟨ψ, h1, h2, h3⟩ := hX.approx
    refine ⟨c • ψ, fun k y => (h1 k y).const_mul c, fun k a => ?_, fun a b => ?_⟩
    · filter_upwards [h2 k a] with x e1 y
      simp only [Pi.smul_apply, e1]
    have h4 := ENNReal.Tendsto.const_mul (h3 a b)
      (.inr (ENNReal.ofReal_ne_top (r := c ^ 2)))
    rw [mul_zero] at h4
    refine h4.congr fun k => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c), ← mul_pow]
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul, cellVolt, vecDot, mul_assoc, ← Finset.mul_sum]
    ring

/-! ## The flat pairs -/

theorem isStationaryPair_flat [IsProbabilityMeasure Q] (p q : Vec d) :
    IsStationaryPair Q p (fun _ (y : Contact d n) => vecDot p y.point)
      (fun _ _ => flatCurrent q) where
  measurable_volt _ := measurable_const
  measurable_current _ _ := measurable_const
  volt_diff a := ae_of_all _ fun _ y y' => by
    simp only [vecDot, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Contact.point, shiftContact, Pi.add_apply, intVec, Int.cast_add]
    ring
  current_stationary _ := ae_of_all _ fun _ _ _ => rfl
  volt_sq _ _ := memLp_const _
  current_sq _ := memLp_const _
  isCurrentField := ae_of_all _ fun _ => isCurrentField_flat q
  approx := by
    refine ⟨fun _ _ _ => 0, fun _ _ => memLp_const _, fun _ _ => ae_of_all _ fun _ _ => rfl,
      fun a b => ?_⟩
    have h : ∀ a b : Terminal d n, vecDot p (glue 0 a).point - vecDot p (glue 0 b).point -
        (vecDot p (a.point - b.point) + 0 - 0) = 0 := by
      intro a b
      have h0 : (intVec (0 : Fin d → ℤ)) = 0 := by funext i; simp [intVec]
      simp only [glue_point, h0, zero_add, add_zero, sub_zero]
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    simp only [cellVolt, h]
    simp

/-! ## The mean of the pairing -/

theorem integrable_cellMoment [IsFiniteMeasure Q]
    (hh : ∀ a, MemLp (fun x => h x 0 a) 2 Q) (i : Fin d) :
    Integrable (fun x => cellMoment (h x 0) i) Q :=
  integrable_finsetSum _ fun a _ => ((hh a).integrable one_le_two).const_mul _

theorem integral_vecDot {f : Sample d S → Vec d} (hf : ∀ i, Integrable (fun x => f x i) Q)
    (p : Vec d) : ∫ x, vecDot p (f x) ∂Q = vecDot p (∫ x, f x ∂Q) := by
  simp only [vecDot]
  rw [integral_finsetSum _ fun i _ => (hf i).const_mul (p i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, eval_integral hf]

theorem tendsto_integral_mul_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {g : ℕ → Ω → ℝ} (hf : MemLp f 2 μ) (hg : ∀ k, MemLp (g k) 2 μ)
    (h : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (g k x ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f x * g k x ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ∫ x, g k x ^ 2 ∂μ) atTop (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    refine h2.congr fun k => ?_
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      ((hg k).aestronglyMeasurable.pow 2)).symm
  have h3 : Tendsto (fun k => (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫ x, g k x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h4 := (h1.rpow_const (p := 1 / 2) (.inr (by norm_num))).const_mul
      ((∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ))
    rwa [Real.zero_rpow (by norm_num), mul_zero] at h4
  refine squeeze_zero_norm (fun k => ?_) h3
  have h5 := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g k)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg k)
  have h6 : ∀ x, ‖g k x‖ ^ (2 : ℝ) = g k x ^ 2 := fun x => by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [h6] at h5
  refine le_trans (le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)) h5
  exact integral_congr_ae (ae_of_all _ fun x => norm_mul _ _)

variable {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The mean of the pairing of the voltage of a stationary pair with a stationary current field. -/
theorem pairing_current [StandardBorelSpace S] (hsp : StationaryParts.Stmt) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hX : IsStationaryPair E.law p u h)
    (hcs : IsStationaryCurrent E.law h') (hc2 : ∀ a, MemLp (fun x => h' x 0 a) 2 E.law)
    (hcf : ∀ᵐ x ∂E.law, IsCurrentField (h' x)) :
    Integrable (fun x => h' x 0 ⬝ᵥ cellVolt (u x) 0) E.law ∧
      ∫ x, h' x 0 ⬝ᵥ cellVolt (u x) 0 ∂E.law =
        vecDot p (∫ x, cellMoment (h' x 0) ∂E.law) := by
  have := hE.isProbabilityMeasure
  let a₀ : Terminal d n := ⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨ψ, hψ2, hψs, hψ⟩ := hX.approx
  obtain ⟨w, hw⟩ : ∃ w : Terminal d n → Sample d S → ℝ,
      w = fun a x => cellVolt (u x) 0 a - cellVolt (u x) 0 a₀ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Terminal d n → Sample d S → ℝ, v = fun k a x =>
      vecDot p (a.point - a₀.point) + cellVolt (ψ k x) 0 a - cellVolt (ψ k x) 0 a₀ := ⟨_, rfl⟩
  have hw2 : ∀ a, MemLp (w a) 2 E.law := fun a => by
    rw [hw]; exact hX.volt_sq a a₀
  have hv2 : ∀ k a, MemLp (v k a) 2 E.law := fun k a => by
    have h1 : MemLp (fun x => cellVolt (ψ k x) 0 a) 2 E.law := hψ2 k (glue 0 a)
    have h2 : MemLp (fun x => cellVolt (ψ k x) 0 a₀) 2 E.law := hψ2 k (glue 0 a₀)
    rw [hv]
    exact ((memLp_const (vecDot p (a.point - a₀.point))).add h1).sub h2
  have hI : ∀ a, Integrable (fun x => h' x 0 a * w a x) E.law := fun a =>
    (hc2 a).integrable_mul (hw2 a)
  have hIv : ∀ k a, Integrable (fun x => h' x 0 a * v k a x) E.law := fun k a =>
    (hc2 a).integrable_mul (hv2 k a)
  have hae : (fun x => h' x 0 ⬝ᵥ cellVolt (u x) 0) =ᵐ[E.law]
      fun x => ∑ a, h' x 0 a * w a x := by
    filter_upwards [hcf] with x hx
    rw [← dotProduct_add_const (hx.1 0) (cellVolt (u x) 0) (-cellVolt (u x) 0 a₀)]
    simp only [dotProduct, hw, ← sub_eq_add_neg]
  have hsum : Integrable (fun x => ∑ a, h' x 0 a * w a x) E.law :=
    integrable_finsetSum _ fun a _ => hI a
  refine ⟨hsum.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  have hval : ∀ k, ∑ a, ∫ x, h' x 0 a * v k a x ∂E.law =
      vecDot p (∫ x, cellMoment (h' x 0) ∂E.law) := by
    intro k
    obtain ⟨hparts, -⟩ := hsp d s hd n S E K U hK hU hE (ψ k) (hψ2 k) (hψs k)
    obtain ⟨-, hR, heq⟩ := hparts h' hcs hc2
    have h0 : ∫ x, h' x 0 ⬝ᵥ cellVolt (ψ k x) 0 ∂E.law = 0 := by
      rw [← heq]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hcf] with x hx
      simp [faceSum, hx.2]
    have h1 : (fun x => ∑ a, h' x 0 a * v k a x) =ᵐ[E.law] fun x =>
        vecDot p (cellMoment (h' x 0)) + h' x 0 ⬝ᵥ cellVolt (ψ k x) 0 := by
      filter_upwards [hcf] with x hx
      set c : ℝ := -(vecDot p a₀.point) - cellVolt (ψ k x) 0 a₀ with hc
      have h2 : ∀ a, v k a x = (vecDot p a.point + c) + cellVolt (ψ k x) 0 a := fun a => by
        simp only [hv, hc, vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [← dotProduct_flat (hx.1 0) p c]
      simp only [dotProduct, h2, mul_add, Finset.sum_add_distrib]
    have h3 : Integrable (fun x => vecDot p (cellMoment (h' x 0))) E.law :=
      integrable_finsetSum _ fun i _ => (integrable_cellMoment hc2 i).const_mul _
    rw [← integral_finsetSum _ fun a _ => hIv k a, integral_congr_ae h1, integral_add h3 hR, h0,
      add_zero, integral_vecDot (integrable_cellMoment hc2)]
  have hlim : Tendsto (fun k => ∑ a, ∫ x, h' x 0 a * v k a x ∂E.law) atTop
      (𝓝 (∑ a, ∫ x, h' x 0 a * w a x ∂E.law)) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    have h1 := tendsto_integral_mul_zero (g := fun k x => w a x - v k a x) (hc2 a)
      (fun k => (hw2 a).sub (hv2 k a)) (by simp only [hw, hv]; exact hψ a a₀)
    have h2 := (tendsto_const_nhds (x := ∫ x, h' x 0 a * w a x ∂E.law)).sub h1
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    rw [← integral_sub (hI a) (by
      simpa only [mul_sub, Pi.sub_def] using (hI a).sub (hIv k a))]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [integral_finsetSum _ fun a _ => hI a]
  exact tendsto_nhds_unique hlim (by simp only [hval]; exact tendsto_const_nhds)

/-- (6.19): the mean of the pairing of two stationary pairs in the cell `C_0`. -/
theorem pairing_mean [StandardBorelSpace S] (hsp : StationaryParts.Stmt) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hX : IsStationaryPair E.law p u h)
    (hY : IsStationaryPair E.law p' u' h') :
    Integrable (fun x =>
        pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt (u' x) 0) (h' x 0)) E.law ∧
      ∫ x, pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt (u' x) 0) (h' x 0) ∂E.law =
        vecDot p (∫ x, cellMoment (h' x 0) ∂E.law) +
          vecDot (∫ x, cellMoment (h x 0) ∂E.law) p' := by
  obtain ⟨i1, e1⟩ := pairing_current hsp hd hK hU hE hX hY.current_stationary hY.current_sq
    hY.isCurrentField
  obtain ⟨i2, e2⟩ := pairing_current hsp hd hK hU hE hY hX.current_stationary hX.current_sq
    hX.isCurrentField
  have h1 : (fun x => pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt (u' x) 0) (h' x 0)) =
      fun x => h' x 0 ⬝ᵥ cellVolt (u x) 0 + h x 0 ⬝ᵥ cellVolt (u' x) 0 := by
    funext x
    rw [pairPairing, dotProduct_comm (cellVolt (u x) 0)]
  rw [h1]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, e1, e2]
  congr 1
  simp only [vecDot, mul_comm]

/-- The slope of a stationary pair is the mean of `g_{C_0}(u)`. -/
theorem integral_cellSlope [StandardBorelSpace S] (hsp : StationaryParts.Stmt) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hX : IsStationaryPair E.law p u h) :
    ∫ x, cellSlope (cellVolt (u x) 0) ∂E.law = p := by
  have := hE.isProbabilityMeasure
  have key : ∀ q : Vec d, Integrable (fun x => vecDot q (cellSlope (cellVolt (u x) 0))) E.law ∧
      ∫ x, vecDot q (cellSlope (cellVolt (u x) 0)) ∂E.law = vecDot p q := by
    intro q
    obtain ⟨i1, e1⟩ := pairing_current (h' := fun _ _ => flatCurrent q) hsp hd hK hU hE hX
      (fun _ => ae_of_all _ fun _ _ _ => rfl) (fun _ => memLp_const _)
      (ae_of_all _ fun _ => isCurrentField_flat q)
    simp only [flatCurrent_dotProduct, cellMoment_flatCurrent, integral_const, probReal_univ,
      one_smul] at i1 e1
    exact ⟨i1, e1⟩
  have hsingle : ∀ (i : Fin d) (v : Vec d), vecDot (Pi.single i 1) v = v i := fun i v => by
    simp [vecDot, Pi.single_apply]
  have hi : ∀ i, Integrable (fun x => cellSlope (cellVolt (u x) 0) i) E.law := fun i => by
    simpa only [hsingle] using (key (Pi.single i 1)).1
  funext i
  rw [eval_integral hi]
  have h1 := (key (Pi.single i 1)).2
  simp only [hsingle] at h1
  rw [h1]
  simp [vecDot, Pi.single_apply]

/-! ## The other cells -/

/-- The pairing in the cell `C_z` is the one in `C_0` of the shifted sample. -/
theorem pairing_shift (hX : IsStationaryPair Q p u h) (hY : IsStationaryPair Q p' u' h')
    (z : Fin d → ℤ) : ∀ᵐ x ∂Q,
    pairPairing (cellVolt (u x) z) (h x z) (cellVolt (u' x) z) (h' x z) =
      pairPairing (cellVolt (u (shiftSample z x)) 0) (h (shiftSample z x) 0)
        (cellVolt (u' (shiftSample z x)) 0) (h' (shiftSample z x) 0) := by
  filter_upwards [hX.volt_diff z, hY.volt_diff z, hX.current_stationary z,
    hY.current_stationary z, hX.isCurrentField, hY.isCurrentField] with x v1 v2 c1 c2 f1 f2
  have hc : ∀ (w : Sample d S → Contact d n → ℝ),
      (∀ y y', w (shiftSample z x) y - w (shiftSample z x) y' =
        w x (shiftContact z y) - w x (shiftContact z y')) →
      ∃ c, cellVolt (w (shiftSample z x)) 0 = fun a => cellVolt (w x) z a + c := by
    intro w hw
    rcases isEmpty_or_nonempty (Terminal d n) with hn | ⟨⟨a₀⟩⟩
    · exact ⟨0, funext fun a => hn.elim a⟩
    refine ⟨cellVolt (w (shiftSample z x)) 0 a₀ - cellVolt (w x) z a₀, funext fun a => ?_⟩
    have := hw (glue 0 a) (glue 0 a₀)
    rw [WalkW7.shiftContact_glue, WalkW7.shiftContact_glue, zero_add] at this
    simp only [cellVolt]
    linarith
  obtain ⟨c, hcu⟩ := hc u v1
  obtain ⟨c', hcu'⟩ := hc u' v2
  have e1 : h (shiftSample z x) 0 = h x z := funext fun b => by rw [c1 0 b, zero_add]
  have e2 : h' (shiftSample z x) 0 = h' x z := funext fun b => by rw [c2 0 b, zero_add]
  simp only [pairPairing, e1, e2, hcu, hcu']
  rw [dotProduct_comm _ (h' x z), dotProduct_comm (fun a => cellVolt (u x) z a + c),
    dotProduct_add_const (f2.1 z), dotProduct_add_const (f1.1 z),
    dotProduct_comm (h' x z)]

theorem integral_pairing_cell [StandardBorelSpace S] (hsp : StationaryParts.Stmt) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hX : IsStationaryPair E.law p u h)
    (hY : IsStationaryPair E.law p' u' h') (z : Fin d → ℤ) :
    Integrable (fun x =>
        pairPairing (cellVolt (u x) z) (h x z) (cellVolt (u' x) z) (h' x z)) E.law ∧
      ∫ x, pairPairing (cellVolt (u x) z) (h x z) (cellVolt (u' x) z) (h' x z) ∂E.law =
        ∫ x, pairPairing (cellVolt (u x) 0) (h x 0) (cellVolt (u' x) 0) (h' x 0) ∂E.law := by
  have hm := measurePreserving_shiftSample hE z
  have h0 := (pairing_mean hsp hd hK hU hE hX hY).1
  have hae := pairing_shift hX hY z
  have h1 := hm.integrable_comp_of_integrable h0
  refine ⟨h1.congr (hae.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hae]
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact h0.1)).symm

end HDHC.WalkW10
