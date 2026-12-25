module

public import HDHC.Proofs.Walk.FluxVariance.Sample
public import HDHC.Proofs.Walk.AffineResolvent.Expect
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Proofs.Three.UnitTestVariance.Cauchy
public import HDHC.Proofs.Three.UnitTestVariance.Exit

/-!
# The two factors of the pairing with the mark

Helpers for node AC18d(2). The second moment of the mark is at most `2t` times the total cost. The
second factor is the sum over the starts of the projections of the test where the path reaches the
data: where the path stays in the ellipsoid this is the projection of the long record, elsewhere the
mass is small.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}

/-- All moments of a centred function are at most twice those of the function. -/
theorem lintegral_sub_integral_pow_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (F : Ω → ℝ) (hF : Measurable F) {B : ℝ≥0∞}
    (h : ∫⁻ x, ‖F x‖ₑ ^ 8 ∂Q ≤ B ^ 8) :
    ∫⁻ x, ‖F x - ∫ x', F x' ∂Q‖ₑ ^ 8 ∂Q ≤ (2 * B) ^ 8 := by
  have h8 : ∀ f : Ω → ℝ, AEStronglyMeasurable f Q →
      eLpNorm f 8 Q ^ 8 = ∫⁻ x, ‖f x‖ₑ ^ 8 ∂Q := fun f hf => by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := Q) (f := f) (p := 8) (by norm_num) hf
    norm_num at h
    exact h
  have hFm : AEStronglyMeasurable F Q := hF.aestronglyMeasurable
  have h1 : eLpNorm F 8 Q ≤ B := (ENNReal.pow_le_pow_left_iff (by norm_num : (8 : ℕ) ≠ 0)).1
    (by rw [h8 F hFm]; exact h)
  have h2 : ‖∫ x', F x' ∂Q‖ₑ ≤ B := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ h1)
    rw [← eLpNorm_one_eq_lintegral_enorm hFm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h3 : eLpNorm (F - fun _ => ∫ x', F x' ∂Q) 8 Q ≤ 2 * B := by
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    rw [two_mul]
    refine add_le_add h1 ?_
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero Q), measure_univ,
      ENNReal.one_rpow, mul_one]
    exact h2
  have h4 := h8 (F - fun _ => ∫ x', F x' ∂Q) (hFm.sub aestronglyMeasurable_const)
  simp only [Pi.sub_apply] at h4
  rw [← h4]
  exact pow_le_pow_left₀ zero_le h3 8

/-- A function with a finite eighth moment is in `L⁸`, and its fourth power is integrable. -/
theorem integrable_pow_four_of_lintegral {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (G : Ω → ℝ) (hG : Measurable G) {B : ℝ≥0∞} (hB : B < ∞)
    (h : ∫⁻ x, ‖G x‖ₑ ^ 8 ∂Q ≤ B) : Integrable (fun x => G x ^ 4) Q := by
  refine ⟨(hG.pow_const 4).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have h1 : ∀ x, ‖G x ^ 4‖ₑ ≤ 1 + ‖G x‖ₑ ^ 8 := fun x => by
    rw [enorm_pow]
    rcases le_total ‖G x‖ₑ 1 with h | h
    · exact (pow_le_one₀ zero_le h).trans le_self_add
    · exact (pow_le_pow_right₀ h (by norm_num)).trans le_add_self
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h.trans_lt hB⟩

/-- The sum over the places of a cell of the integrals with the masses is the integral with the face
sum. -/
theorem sum_lintegral_mass_le {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (Q : Measure (Sample d S))
    [IsProbabilityMeasure Q] (m : Sample d S → Contact d n → ℝ)
    (hm : ∀ y, Measurable fun x => m x y) (hm0 : ∀ᵐ x ∂Q, ∀ y, 0 ≤ m x y)
    (z : Fin d → ℤ) (g : Sample d S → ℝ≥0∞) (hg : Measurable g) :
    ∑ a : FacePlace d n, ∫⁻ q, ENNReal.ofReal (m q.2 (z, a)) * g q.2 ∂ν.prod Q =
      ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) * g x ∂Q := by
  have h1 : ∀ a : FacePlace d n, Measurable fun x => ENNReal.ofReal (m x (z, a)) * g x :=
    fun a => (hm _).ennreal_ofReal.mul hg
  have h2 : ∀ a : FacePlace d n, ∫⁻ q, ENNReal.ofReal (m q.2 (z, a)) * g q.2 ∂ν.prod Q =
      ∫⁻ x, ENNReal.ofReal (m x (z, a)) * g x ∂Q := fun a =>
    (measurePreserving_snd (μ := ν) (ν := Q)).lintegral_comp (h1 a)
  simp only [h2]
  rw [← lintegral_finsetSum _ fun a _ => h1 a]
  refine lintegral_congr_ae ?_
  filter_upwards [hm0] with x hx
  rw [← Finset.sum_mul, faceSum, ENNReal.ofReal_sum_of_nonneg fun a _ => hx _]

/-- The second moment of the mark, summed over the starts with the mass. -/
theorem sum_mark_le (hE : W.IsEnvironment s K U) (hd : 1 ≤ d) (hU : 0 ≤ U) (ht : 1 ≤ t)
    {a c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)} (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Z : Contact d n → Ω → ℝ)
    (q₂ : Ω → Sample d S)
    (hsecond : ∀ y, ∫⁻ q, ENNReal.ofReal (W.mass (q₂ q) y * Z y q ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal (W.mass x y) * (W.transpose.walk t x).lexpect y
        (fun l => ENNReal.ofReal (W.fluxMark U t a c x y l ^ 2)) ∂W.law)
    {Q : ℝ} (hQ : ∫⁻ x, W.totalCost U t (Observation.flux a c) x ∂W.law ≤ ENNReal.ofReal Q) :
    ∑' y, ∫⁻ q, ENNReal.ofReal (W.mass (q₂ q) y * Z y q ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * t * Q) := by
  have hM := W8.isMeasurableEnv hE
  have hM' := W8.isMeasurableEnv (EnvironmentTranspose.proof d n s S W K U hE).1
  set Φ : Contact d n → Sample d S → ℝ≥0∞ := fun y x =>
    ENNReal.ofReal (W.mass x y) * (W.transpose.walk t x).lexpect y
      (fun l => ENNReal.ofReal (W.fluxMark U t a c x y l ^ 2)) with hΦ
  have hΦm : ∀ y, Measurable (Φ y) := fun y => by
    refine (hM.mass y).ennreal_ofReal.mul ?_
    exact (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
      (fun x => W.transpose.walk t x) (hM'.rate t) hM'.mass measurable_const
      measurable_const).2.2.1 y
      (fun x l => ENNReal.ofReal (W.fluxMark U t a c x y l ^ 2))
      fun l => ((W8.measurable_fluxMark hE t a c y l).pow_const 2).ennreal_ofReal
  rw [tsum_congr fun y => hsecond y, ← lintegral_tsum fun y => (hΦm y).aemeasurable]
  have h1 : ∀ᵐ x ∂W.law, ∑' y, Φ y x ≤
      ENNReal.ofReal (2 * t) * W.totalCost U t (Observation.flux a c) x := by
    filter_upwards [W8.ae_fluxSample hE hd hU ht hac] with x hx
    exact hx.second
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (show 0 ≤ 2 * t by linarith)]
  exact mul_le_mul_right hQ _

/-- The recorded path has a nonzero weight. -/
theorem ae_pathWeight_ne_zero (hE : W.IsEnvironment s K U) {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (y : Contact d n)
    (path : Ξ × Sample d S → List (WalkStep (Fin d → ℤ) (Contact d n)))
    (hpm : ∀ l, MeasurableSet (path ⁻¹' {l}))
    (hlaw : ∀ᵐ x ∂W.law, ∀ l, ν {ξ | path (ξ, x) = l} = (W.walk t x).pathWeight y l) :
    ∀ᵐ q ∂ν.prod W.law, (W.walk t q.2).pathWeight y (path q) ≠ 0 := by
  have hM := W8.isMeasurableEnv hE
  have hprob := hE.isProbabilityMeasure
  have hwm : ∀ l, Measurable fun x => (W.walk t x).pathWeight y l := fun l => by
    have h := measurable_prob (t := t) hE y {l}
    have e : (fun x => (W.walk t x).prob y {l}) = fun x => (W.walk t x).pathWeight y l := by
      funext x
      unfold KilledWalk.prob KilledWalk.lexpect
      rw [tsum_eq_single l fun m hm => by
        simp [show m ∉ ({l} : Set (List (WalkStep (Fin d → ℤ) (Contact d n)))) from hm]]
      simp
    rwa [e] at h
  have hset : MeasurableSet {q : Ξ × Sample d S | (W.walk t q.2).pathWeight y (path q) = 0} := by
    have h : {q : Ξ × Sample d S | (W.walk t q.2).pathWeight y (path q) = 0} =
        ⋃ l, path ⁻¹' {l} ∩ (fun q => (W.walk t q.2).pathWeight y l) ⁻¹' {0} := by
      ext q
      simp
    rw [h]
    exact MeasurableSet.iUnion fun l => (hpm l).inter
      (((hwm l).comp measurable_snd) (measurableSet_singleton 0))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.prod_apply_symm hset]
  refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
  filter_upwards [hlaw] with x hx
  have h : ((fun ξ => (ξ, x)) ⁻¹' {q : Ξ × Sample d S |
      (W.walk t q.2).pathWeight y (path q) = 0}) =
      ⋃ (l) (_ : (W.walk t x).pathWeight y l = 0), {ξ | path (ξ, x) = l} := by
    ext ξ
    simp
  rw [h, Pi.zero_apply]
  refine measure_iUnion_null fun l => measure_iUnion_null fun hl => ?_
  rw [hx l, hl]

/-- The projections on the records at the places of one cell, where the path is in an event: by the
mass of the event, the second moment of the face mass and the eighth moment of the test. -/
theorem sum_cell_event_le {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (Q : Measure (Sample d S)) [IsProbabilityMeasure Q]
    (m : Sample d S → Contact d n → ℝ) (hm : ∀ y, Measurable fun x => m x y)
    (hm0 : ∀ᵐ x ∂Q, ∀ y, 0 ≤ m x y) (z : Fin d → ℤ)
    (M : FacePlace d n → MeasurableSpace (Ξ × Sample d S))
    (hM : ∀ a, M a ≤ (Prod.instMeasurableSpace : MeasurableSpace (Ξ × Sample d S)))
    (w : FacePlace d n → Ξ × Sample d S → ℝ) (hw : ∀ a, Measurable[M a] (w a))
    (hwm : ∀ a, ∀ᵐ q ∂ν.prod Q, ENNReal.ofReal (w a q) = ENNReal.ofReal (m q.2 (z, a)))
    (G : Sample d S → ℝ) (hGm : Measurable G) (hG1 : Integrable G Q)
    (hG4 : Integrable (fun x => G x ^ 4) Q) (bad : FacePlace d n → Set (Ξ × Sample d S))
    (hbad : ∀ a, MeasurableSet (bad a)) {B M2 N : ℝ≥0∞}
    (hB : ∑ a, ∫⁻ q, (bad a).indicator (fun q => ENNReal.ofReal (m q.2 (z, a))) q ∂ν.prod Q ≤ B)
    (hM2 : ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) ^ 2 ∂Q ≤ M2)
    (hN : ∫⁻ x, ‖G x‖ₑ ^ 8 ∂Q ≤ N ^ 4) :
    ∑ a : FacePlace d n, ∫⁻ q, (bad a).indicator (fun q => ENNReal.ofReal
        (m q.2 (z, a) * ((ν.prod Q)[fun q => G q.2 | M a]) q ^ 2)) q ∂ν.prod Q ≤
      B ^ (1 / 2 : ℝ) * (M2 ^ (1 / 4 : ℝ) * N) := by
  set C : FacePlace d n → Ξ × Sample d S → ℝ := fun a => (ν.prod Q)[fun q => G q.2 | M a] with hC
  have hCm : ∀ a, Measurable (C a) := fun a =>
    (stronglyMeasurable_condExp.mono (hM a)).measurable
  have hsnd : ∀ {p : Sample d S → Prop}, (∀ᵐ x ∂Q, p x) → ∀ᵐ q ∂ν.prod Q, p q.2 :=
    fun h => (measurePreserving_snd (μ := ν) (ν := Q)).quasiMeasurePreserving.ae h
  have hmass0 : ∀ y, ∀ᵐ q ∂ν.prod Q, 0 ≤ m q.2 y := fun y => hsnd (hm0.mono fun x hx => hx y)
  have hmassm : ∀ y, Measurable fun q : Ξ × Sample d S => m q.2 y := fun y =>
    (hm y).comp measurable_snd
  have h1 := sum_lintegral_event_le (μ := ν.prod Q) Finset.univ bad hbad
    (fun a q => m q.2 (z, a)) C (fun a => (hmassm _).aemeasurable)
    (fun a => (hCm _).aemeasurable) (fun a => hmass0 _)
  set X := ∑ a : FacePlace d n, ∫⁻ q, (bad a).indicator
    (fun q => ENNReal.ofReal (m q.2 (z, a) * C a q ^ 2)) q ∂ν.prod Q with hX
  set Y := ∑ a : FacePlace d n,
    ∫⁻ q, ENNReal.ofReal (m q.2 (z, a)) * ‖C a q‖ₑ ^ 4 ∂ν.prod Q with hY
  have hfour : ∀ a, ∫⁻ q, ENNReal.ofReal (m q.2 (z, a)) * ‖C a q‖ₑ ^ 4 ∂ν.prod Q ≤
      ∫⁻ q, ENNReal.ofReal (m q.2 (z, a)) * ‖G q.2‖ₑ ^ 4 ∂ν.prod Q := fun a => by
    have h := lintegral_weight_condExp_le (μ := ν.prod Q) (hM a) (fun q => G q.2) (w a)
      (hG1.comp_snd ν) (hG4.comp_snd ν) (hw a)
    refine le_of_eq_of_le (lintegral_congr_ae ?_) (h.trans_eq (lintegral_congr_ae ?_))
    · filter_upwards [hwm a] with q hq
      rw [hq]
    · filter_upwards [hwm a] with q hq
      rw [hq]
  have h2 : Y ≤ ∫⁻ x, ENNReal.ofReal (faceSum z (m x)) * ‖G x‖ₑ ^ 4 ∂Q := by
    refine (Finset.sum_le_sum fun a _ => hfour a).trans_eq ?_
    exact sum_lintegral_mass_le ν Q m hm hm0 z (fun x => ‖G x‖ₑ ^ 4) (hGm.enorm.pow_const _)
  have hfacem : Measurable fun x => ENNReal.ofReal (faceSum z (m x)) :=
    (Finset.measurable_sum _ fun a _ => hm _).ennreal_ofReal
  have h3 : Y ^ 2 ≤ M2 * N ^ 4 := by
    refine (pow_le_pow_left₀ zero_le h2 2).trans ?_
    refine (W8.lintegral_mul_sq_le hfacem.aemeasurable
      (hGm.enorm.pow_const _).aemeasurable).trans (mul_le_mul' hM2 ?_)
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) hN
    rw [← pow_mul]
  have h4 : X ^ 4 ≤ B ^ 2 * (M2 * N ^ 4) := by
    rw [show X ^ 4 = (X ^ 2) ^ 2 by rw [← pow_mul]]
    refine (pow_le_pow_left₀ zero_le (h1.trans (mul_le_mul' hB le_rfl)) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right h3 _
  have h5 := ENNReal.rpow_le_rpow h4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have h6 : ∀ x : ℝ≥0∞, (x ^ 4) ^ (1 / 4 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h7 : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rwa [h6, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4), h6, h7] at h5

/-- The second factor of the pairing, split into the starts in the box, where the path stays in the
ellipsoid, and the paths that leave it. -/
theorem sum_second_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z C m : Contact d n → Ω → ℝ) (f : Contact d n → ℝ) (hC : ∀ y, Measurable (C y))
    (hm : ∀ y, Measurable (m y)) (hm0 : ∀ y, ∀ᵐ q ∂μ, 0 ≤ m y q)
    (bad : Contact d n → Set Ω) (box : Finset (Fin d → ℤ)) (z₀ : Fin d → ℤ) {Φ Ψ A X Sb : ℝ}
    (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ) (hA : 0 ≤ A) (hX : 0 ≤ X) (hSb : 0 ≤ Sb)
    (hsplit : ∀ y, ∀ᵐ q ∂μ, Z y q ≠ 0 →
      q ∈ bad y ∨ (f y ^ 2 ≤ Φ ∧ y.1 ∈ box))
    (hall : ∀ y : Contact d n, f y ^ 2 ≤ Ψ * (1 + (latticeSize (y.1 - z₀) : ℝ)) ^ 2)
    (hmain : ∑ z ∈ box, ∑ a : FacePlace d n,
      ∫⁻ q, ENNReal.ofReal (m (z, a) q * C (z, a) q ^ 2) ∂μ ≤ ENNReal.ofReal A)
    (cell : (Fin d → ℤ) → ℝ≥0∞)
    (hcell : ∀ z, ∑ a : FacePlace d n, ∫⁻ q, (bad (z, a)).indicator
        (fun q => ENNReal.ofReal (m (z, a) q * C (z, a) q ^ 2)) q ∂μ ≤
      cell z * ENNReal.ofReal X)
    (hexit : ∑' z : Fin d → ℤ, ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) * cell z ≤
      ENNReal.ofReal Sb) :
    ∑' y, ∫⁻ q, (if Z y q = 0 then 0 else ENNReal.ofReal (m y q * (f y * C y q) ^ 2)) ∂μ ≤
      ENNReal.ofReal (Φ * A + Ψ * X * Sb) := by
  set I1 : Contact d n → ℝ≥0∞ := fun y =>
    ∫⁻ q, ENNReal.ofReal (m y q * C y q ^ 2) ∂μ with hI1
  set I2 : Contact d n → ℝ≥0∞ := fun y => ∫⁻ q, (bad y).indicator
    (fun q => ENNReal.ofReal (m y q * C y q ^ 2)) q ∂μ with hI2
  have h1 : ∀ y, ∫⁻ q, (if Z y q = 0 then 0 else
        ENNReal.ofReal (m y q * (f y * C y q) ^ 2)) ∂μ ≤
      (if y.1 ∈ box then ENNReal.ofReal Φ * I1 y else 0) +
        ENNReal.ofReal (Ψ * (1 + (latticeSize (y.1 - z₀) : ℝ)) ^ 2) * I2 y := by
    intro y
    have hgm : Measurable fun q => ENNReal.ofReal (m y q * C y q ^ 2) :=
      ((hm y).mul ((hC y).pow_const 2)).ennreal_ofReal
    have h5 : ∀ᵐ q ∂μ, (if Z y q = 0 then 0 else
          ENNReal.ofReal (m y q * (f y * C y q) ^ 2)) ≤
        (if y.1 ∈ box then
            ENNReal.ofReal Φ * ENNReal.ofReal (m y q * C y q ^ 2) else 0) +
          ENNReal.ofReal (Ψ * (1 + (latticeSize (y.1 - z₀) : ℝ)) ^ 2) *
            (bad y).indicator (fun q => ENNReal.ofReal (m y q * C y q ^ 2)) q := by
      filter_upwards [hsplit y, hm0 y] with q h6 h7
      by_cases hz : Z y q = 0
      · rw [ite_eq_left hz]
        exact zero_le
      rw [ite_eq_right hz]
      have h8 : ∀ {c : ℝ}, f y ^ 2 ≤ c → 0 ≤ c →
          ENNReal.ofReal (m y q * (f y * C y q) ^ 2) ≤
            ENNReal.ofReal c * ENNReal.ofReal (m y q * C y q ^ 2) := fun hc hc0 => by
        rw [← ENNReal.ofReal_mul hc0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h9 := mul_le_mul_of_nonneg_right hc (mul_nonneg h7 (sq_nonneg (C y q)))
        refine le_trans (le_of_eq ?_) h9
        ring
      rcases h6 hz with hleave | ⟨h10, h11⟩
      · refine le_add_left ?_
        rw [Set.indicator_of_mem hleave]
        exact h8 (hall y) (mul_nonneg hΨ (sq_nonneg _))
      · refine le_add_right ?_
        rw [ite_eq_left h11]
        exact h8 h10 hΦ
    refine (lintegral_mono_ae h5).trans ?_
    by_cases hy : y.1 ∈ box
    · simp only [ite_eq_left hy]
      rw [lintegral_add_left (hgm.const_mul _), lintegral_const_mul _ hgm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · simp only [ite_eq_right hy, zero_add]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.ofReal_add (mul_nonneg hΦ hA) (by positivity)]
  refine add_le_add ?_ ?_
  · rw [ENNReal.tsum_prod' (f := fun y : Contact d n =>
      if y.1 ∈ box then ENNReal.ofReal Φ * I1 y else 0)]
    rw [tsum_eq_sum (s := box) fun z hz => by simp only [ite_eq_right hz, tsum_zero]]
    have h3 : ∀ z ∈ box, ∑' a : FacePlace d n,
        (if z ∈ box then ENNReal.ofReal Φ * I1 (z, a) else 0) =
        ENNReal.ofReal Φ * ∑ a : FacePlace d n, I1 (z, a) := fun z hz => by
      simp only [ite_eq_left hz]
      rw [tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, ENNReal.ofReal_mul hΦ]
    exact mul_le_mul_right hmain _
  · rw [ENNReal.tsum_prod' (f := fun y : Contact d n =>
      ENNReal.ofReal (Ψ * (1 + (latticeSize (y.1 - z₀) : ℝ)) ^ 2) * I2 y)]
    have h5 : ∀ z : Fin d → ℤ, ∑' a : FacePlace d n,
          ENNReal.ofReal (Ψ * (1 + (latticeSize (z - z₀) : ℝ)) ^ 2) * I2 (z, a) ≤
        (ENNReal.ofReal Ψ * ENNReal.ofReal X) *
          (ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) * cell z) := fun z => by
      rw [tsum_fintype, ← Finset.mul_sum, ENNReal.ofReal_mul hΨ]
      refine (mul_le_mul_right (hcell z) _).trans (le_of_eq ?_)
      ring
    refine (ENNReal.tsum_le_tsum h5).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hexit _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hΨ, ← ENNReal.ofReal_mul (mul_nonneg hΨ hX)]

end HDHC.H5
