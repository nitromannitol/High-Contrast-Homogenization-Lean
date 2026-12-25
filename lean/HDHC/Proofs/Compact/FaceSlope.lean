module

public import HDHC.Proofs.Compact.FirstTerm
public import HDHC.Statements.Compact.FaceValues

/-!
# The errors of the face integrals

`FaceValues` for random fields, and the slope clause of `PotentialPrice` for the terms of the chain.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

/-- `|∇f|²`, the sum of the squares of the partial derivatives. -/
noncomputable def slopeSq (f : Vec d → Vec d) (y : Vec d) : ℝ :=
  ∑ i, vecNormSq (fderiv ℝ f y (Pi.single i 1))

theorem slopeSq_nonneg (f : Vec d → Vec d) (y : Vec d) : 0 ≤ slopeSq f y :=
  Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _

theorem continuous_slopeSq {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f) :
    Continuous (slopeSq f) := by
  have h : ∀ i, Continuous fun y => fderiv ℝ f y (Pi.single i (1 : ℝ)) := fun i =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  unfold slopeSq
  refine continuous_finsetSum _ fun i _ => ?_
  have h2 : Continuous fun v : Vec d => vecNormSq v := by
    simp only [vecNormSq, vecDot]; fun_prop
  exact h2.comp (h i)

/-- `FaceValues` in `[0, ∞]`. -/
theorem faceValues_ennreal {c : ℝ} (hc : 0 ≤ c) {f : Vec d → Vec d}
    (z : Fin d → ℤ) (h : currentNormSq (fun a : Terminal d n =>
        faceFlux f z a - flatCurrent (f (intVec z)) a) ≤
      c * ∑ a : Terminal d n, contactArea d n * ∫ t in closedCell d, ∫ s in (0 : ℝ)..1,
        ∑ i, vecNormSq (fderiv ℝ f (intVec z + s • squarePoint a t) (Pi.single i 1))) :
    ENNReal.ofReal (currentNormSq (fun a : Terminal d n =>
        faceFlux f z a - flatCurrent (f (intVec z)) a)) ≤
      ENNReal.ofReal c * ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (slopeSq f (intVec z + s • squarePoint a t)) := by
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  have hω := (contactArea_pos d n).le
  have hI : ∀ (a : Terminal d n) (t : Vec d), 0 ≤ ∫ s in (0 : ℝ)..1,
      slopeSq f (intVec z + s • squarePoint a t) := fun a t =>
    intervalIntegral.integral_nonneg zero_le_one fun s _ => slopeSq_nonneg _ _
  rw [ENNReal.ofReal_mul hc]
  gcongr
  change ENNReal.ofReal (∑ a : Terminal d n, contactArea d n * ∫ t in closedCell d,
    ∫ s in (0 : ℝ)..1, slopeSq f (intVec z + s • squarePoint a t)) ≤ _
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg hω (integral_nonneg fun t => hI a t)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [ENNReal.ofReal_mul hω]
  gcongr
  have h1 : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}, (∀ t, 0 ≤ g t) →
      ENNReal.ofReal (∫ t, g t ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (g t) ∂μ := fun {α _ μ g} hg => by
    have h2 := enorm_integral_le_lintegral_enorm (μ := μ) g
    rw [Real.enorm_eq_ofReal (integral_nonneg hg)] at h2
    refine h2.trans_eq (lintegral_congr fun t => Real.enorm_eq_ofReal (hg t))
  refine (h1 fun t => hI a t).trans (lintegral_mono fun t => ?_)
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact h1 fun s => slopeSq_nonneg _ _

theorem measurable_partial [MeasurableSpace S] {f : Sample d S → Vec d → Vec d}
    (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hm : ∀ y, Measurable fun x => f x y) (y : Vec d) (i : Fin d) :
    Measurable fun x => fderiv ℝ (f x) y (Pi.single i (1 : ℝ)) := by
  have h3 := measurable_coordDeriv 1 hf hm (fun _ : Fin 1 => i) y
  have h4 : ∀ x, coordDeriv 1 (fun _ : Fin 1 => i) (f x) y =
      fderiv ℝ (f x) y (Pi.single i 1) := fun x => by
    rw [coordDeriv_eq_apply 1 _ (hf x), iteratedFDeriv_one_apply, one_mulVec]
  simpa only [h4] using h3

/-- The slope of a random field as a function of the point and the sample. -/
noncomputable def slopeField (f : Sample d S → Vec d → Vec d) (y : Vec d) (x : Sample d S) :
    ℝ≥0∞ := ENNReal.ofReal (slopeSq (f x) y)

theorem measurable_slopeField [MeasurableSpace S] {f : Sample d S → Vec d → Vec d}
    (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hm : ∀ y, Measurable fun x => f x y) :
    Measurable (Function.uncurry (slopeField f)) := by
  have h5 : Measurable fun v : Vec d => vecNormSq v := by
    have : Continuous fun v : Vec d => vecNormSq v := by
      simp only [vecNormSq, vecDot]; fun_prop
    exact this.measurable
  have h3 : Measurable (Function.uncurry fun x y => slopeSq (f x) y) :=
    measurable_uncurry_of_continuous (fun x => continuous_slopeSq (hf x)) fun y =>
      Finset.measurable_fun_sum _ fun i _ => h5.comp (measurable_partial hf hm y i)
  exact (h3.comp measurable_swap).ennreal_ofReal

theorem lqNorm_slopeField_le [MeasurableSpace S] {V : CellEnv d S}
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ y i, lqNorm q (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (f x) y (Pi.single i 1)))) V.law ≤ B) (y : Vec d) :
    lqNorm q (slopeField f y) V.law ≤ ENNReal.ofReal d * B := by
  have h3 : slopeField f y = fun x =>
      ∑ i, ENNReal.ofReal (vecNormSq (fderiv ℝ (f x) y (Pi.single i (1 : ℝ)))) :=
    funext fun x => ENNReal.ofReal_sum_of_nonneg fun _ _ => vecNormSq_nonneg _
  rw [h3]
  refine (CompactK2.lqNorm_sum_le hq _ fun i _ =>
    (measurable_ofReal_vecNormSq.comp (measurable_partial hf hm y i)).aemeasurable).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun i _ => hB y i).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_natCast]

/-- The average of `Y` over the segment from `z` to `z + v`. -/
noncomputable def segAvg (Y : Vec d → Sample d S → ℝ≥0∞) (z : Fin d → ℤ) (v : Vec d)
    (x : Sample d S) : ℝ≥0∞ := ∫⁻ s in Set.Ioc (0 : ℝ) 1, Y (intVec z + s • v) x

theorem measurable_seg [MeasurableSpace S] {Y : Vec d → Sample d S → ℝ≥0∞}
    (hY : Measurable (Function.uncurry Y)) (z : Fin d → ℤ) :
    Measurable (Function.uncurry fun (s : ℝ) (q : Vec d × Sample d S) =>
      Y (intVec z + s • q.1) q.2) := by
  have h : Measurable fun w : ℝ × (Vec d × Sample d S) => intVec z + w.1 • w.2.1 :=
    (measurable_fst.smul measurable_snd.fst).const_add _
  exact hY.comp (h.prodMk measurable_snd.snd)

theorem measurable_segAvg [MeasurableSpace S] {Y : Vec d → Sample d S → ℝ≥0∞}
    (hY : Measurable (Function.uncurry Y)) (z : Fin d → ℤ) :
    Measurable (Function.uncurry (segAvg Y z)) := (measurable_seg hY z).lintegral_prod_left'

theorem lqNorm_segAvg_le [MeasurableSpace S] {V : CellEnv d S} [SFinite V.law]
    {Y : Vec d → Sample d S → ℝ≥0∞} (hY : Measurable (Function.uncurry Y)) (z : Fin d → ℤ) {q : ℝ}
    (hq : 1 ≤ q) {B : ℝ≥0∞} (hB : ∀ y, lqNorm q (Y y) V.law ≤ B) (v : Vec d) :
    lqNorm q (segAvg Y z v) V.law ≤ B := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  have hm : Measurable (Function.uncurry fun (s : ℝ) (x : Sample d S) =>
      Y (intVec z + s • v) x) :=
    (measurable_seg hY z).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h3 := lqNorm_lintegral_le' (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (Q := V.law) hq hm
    (B := B) fun s => hB _
  rwa [measure_univ, one_mul] at h3

/-- The right side of `FaceValues` for a random field. -/
noncomputable def faceErr (n : ℕ) (c : ℝ) (f : Sample d S → Vec d → Vec d) (z : Fin d → ℤ)
    (x : Sample d S) : ℝ≥0∞ :=
  ENNReal.ofReal c * ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
    ∫⁻ t in closedCell d, segAvg (slopeField f) z (squarePoint a t) x

theorem measurable_faceErr [MeasurableSpace S] {f : Sample d S → Vec d → Vec d}
    (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hm : ∀ y, Measurable fun x => f x y) (n : ℕ) (c : ℝ)
    (z : Fin d → ℤ) : Measurable (faceErr n c f z) := by
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun a _ => Measurable.const_mul ?_ _) _
  have h1 : Measurable fun w : Vec d × Sample d S => squarePoint a w.1 :=
    (measurable_squarePoint a).measurable.comp measurable_fst
  exact ((measurable_segAvg (measurable_slopeField hf hm) z).comp
    (h1.prodMk measurable_snd)).lintegral_prod_left'

theorem lqNorm_faceErr_le [MeasurableSpace S] {V : CellEnv d S} [SFinite V.law]
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (hm : ∀ y, Measurable fun x => f x y) {c : ℝ} (hc : 0 ≤ c) {q : ℝ} (hq : 1 ≤ q) {B : ℝ≥0∞}
    (hB : ∀ y i, lqNorm q (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (f x) y (Pi.single i 1)))) V.law ≤ B) (z : Fin d → ℤ) :
    lqNorm q (faceErr n c f z) V.law ≤ ENNReal.ofReal (c * (2 * d * d)) * B := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hY := measurable_slopeField hf hm
  have h3 := lqNorm_faceFlux_le (n := n) hq (measurable_segAvg hY z)
    (lqNorm_segAvg_le hY z hq (lqNorm_slopeField_le hf hm hq hB)) 0
  have h0 : intVec (0 : Fin d → ℤ) = 0 := by funext i; simp [intVec]
  simp only [h0, zero_add] at h3
  unfold faceErr
  rw [CompactK2.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (2 * d) * (ENNReal.ofReal d * B)) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (show 0 ≤ 2 * (d : ℝ) by positivity)]
        ring

/-- The errors of the face integrals of a random field, from its slope at every point. -/
theorem isSmall_faceError (hFV : FaceValues.Stmt) (d : ℕ) (hd : 1 ≤ d) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) [SFinite V.law] (K U C δ p : ℝ),
      1 < K → 1 ≤ U → 1 ≤ p → ∀ f : Sample d S → Vec d → Vec d,
      (∀ x, ContDiff ℝ ∞ (f x)) → (∀ y, Measurable fun x => f x y) →
      (∀ y i, lqNorm 1 (fun x => ENNReal.ofReal
        (vecNormSq (fderiv ℝ (f x) y (Pi.single i 1)))) V.law ≤ lossFactor K U C δ) →
      (∀ y i, lqNorm p (fun x => ENNReal.ofReal
        (vecNormSq (fderiv ℝ (f x) y (Pi.single i 1)))) V.law ≤
          ENNReal.ofReal ((2 * K * U) ^ C)) → ∀ z : Fin d → ℤ,
      IsSmall V K U (C + C') δ p fun x => ENNReal.ofReal (currentNormSq
        (fun a : Terminal d n => faceFlux (f x) z a - flatCurrent (f x (intVec z)) a)) := by
  obtain ⟨c, hc, hFV⟩ := hFV d hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hc'1 : 1 ≤ 1 + c * (2 * d * d) := le_add_of_nonneg_right (by positivity)
  refine ⟨1 + c * (2 * d * d), by linarith, ?_⟩
  intro n S _ V _ K U C δ p hK hU hp f hf hm h1 h2 z
  have hU0 : 0 < U := by linarith
  have hB0 : 0 < 2 * K * U := by positivity
  have hle : ENNReal.ofReal (c * (2 * d * d)) ≤ ENNReal.ofReal (1 + c * (2 * d * d)) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hmeas := measurable_faceFlux (n := n) (fun x => (hf x).continuous) hm z 1
  simp only [one_mul] at hmeas
  refine IsSmall.mono (Y := faceErr n c f z) ⟨measurable_faceErr hf hm n c z, ?_, ?_⟩
    (by linarith) hmeas fun x => faceValues_ennreal hc z (hFV n (f x) z (hf x))
  · have h3 := lqNorm_faceErr_le (n := n) hf hm hc le_rfl h1 z
    rw [lqNorm_one] at h3
    exact h3.trans ((mul_le_mul' hle le_rfl).trans (const_mul_lossFactor_le hK hU0.le hc'1))
  · refine (lqNorm_faceErr_le (n := n) hf hm hc hp h2 z).trans
      ((mul_le_mul' hle le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by linarith), add_comm C, Real.rpow_add hB0]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact (HDHC.le_two_mul_rpow hK hc'1).trans (Real.rpow_le_rpow (by linarith)
      (le_mul_of_one_le_right (by linarith) hU) (by linarith))

end TrialLoad

end HDHC
