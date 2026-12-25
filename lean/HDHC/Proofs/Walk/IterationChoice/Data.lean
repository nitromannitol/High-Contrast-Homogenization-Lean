module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The data of the oscillation bound

Helpers for `IterationChoice.Stmt`: the function `F` with `𝖠v = m F` for `v = u_{T_0}` and for the
increments `v = u_{T_j} - u_{T_{j-1}}`, and the bounds of `𝒟(v)`, `[F²]_m` and of the second
moments.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ}

theorem energy_sub_le_two {M : CellMap d n} (hM : IsNetwork M) (f g : Terminal d n → ℝ) :
    energy M (f - g) ≤ 2 * energy M f + 2 * energy M g := by
  have h : ∀ u : Terminal d n → ℝ,
      energy M u = 1 / 2 * ∑ x, ∑ y, -M x y * ‖u x - u y‖ ^ 2 := hM.energy_eq
  have h1 : ∑ x, ∑ y, -M x y * ‖(f - g) x - (f - g) y‖ ^ 2 ≤
      2 * (∑ x, ∑ y, -M x y * ‖f x - f y‖ ^ 2) +
        2 * ∑ x, ∑ y, -M x y * ‖g x - g y‖ ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    have h0 : 0 ≤ -M x y := neg_nonneg.2 (hM.offDiag_nonpos x y hxy)
    simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    have h2 : (f x - g x - (f y - g y)) ^ 2 ≤ 2 * (f x - f y) ^ 2 + 2 * (g x - g y) ^ 2 := by
      nlinarith [sq_nonneg (f x - f y + (g x - g y))]
    refine (mul_le_mul_of_nonneg_left h2 h0).trans_eq ?_
    ring
  rw [h, h, h]
  linarith

private theorem op_sub_voltage {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    (v w : Contact d n → ℝ) (x : Contact d n) :
    (globalNet A).op (fun y => v y - w y) x = (globalNet A).op v x - (globalNet A).op w x := by
  have h : ∀ z, A z *ᵥ cellVolt (fun y => v y - w y) z =
      A z *ᵥ cellVolt v z - A z *ᵥ cellVolt w z := fun z => by
    rw [← mulVec_sub]
    rfl
  simp only [W3.op_globalNet hA, W3.glueSum_eq, h, Pi.sub_apply]
  ring

/-- `‖Z‖_{L²} ≤ 2 ‖X‖_{L²} + 2 ‖Y‖_{L²}` if `Z ≤ 2 X + 2 Y`. -/
theorem lqNorm_two_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X Y Z : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ᵐ x ∂Q, Z x ≤ 2 * X x + 2 * Y x) :
    lqNorm 2 Z Q ≤ 2 * lqNorm 2 X Q + 2 * lqNorm 2 Y Q := by
  have h1 : lqNorm 2 Z Q ≤ lqNorm 2 ((fun x => 2 * X x) + fun x => 2 * Y x) Q := by
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [h] with x hx
    exact ENNReal.rpow_le_rpow hx (by norm_num)
  have h2 : ∀ W : Ω → ℝ≥0∞, Measurable W → lqNorm 2 (fun x => 2 * W x) Q = 2 * lqNorm 2 W Q := by
    intro W hW
    simp only [lqNorm]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    rw [lintegral_const_mul _ (hW.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
    norm_num
  refine h1.trans ?_
  rw [← h2 X hX, ← h2 Y hY]
  exact ENNReal.lintegral_Lp_add_le (hX.const_mul _).aemeasurable (hY.const_mul _).aemeasurable
    one_le_two


/-- The facts on the massive voltages that are used: parts of (5.11) and the equation. -/
structure MassiveFacts {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (p : Vec d)
    (K U ca cq : ℝ) : Prop where
  meas : ∀ t : ℝ, 1 ≤ t → ∀ y, Measurable fun x => E.corr p t x y
  stat : ∀ t : ℝ, 1 ≤ t → IsStationaryFun E.law (E.corr p t)
  diff : ∀ t : ℝ, 1 ≤ t → HasStationaryDiff E.law (E.volt p t)
  bdd : ∀ t : ℝ, 1 ≤ t → ∃ b, ∀ᵐ x ∂E.law, ∀ y, |E.corr p t x y| ≤ b
  slope : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal (vecNormSq p) ≤
    ENNReal.ofReal ((2 * K) ^ ca * U) * E.slopeEnergy p t
  moment : ∀ t : ℝ, 1 ≤ t →
    lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law +
        lqNorm 2 (fun x => ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law ≤
      ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * vecNormSq p)
  equation : ∀ t : ℝ, 1 ≤ t → ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (E.volt p t x) y =
    -(t⁻¹ * E.mass x y * E.corr p t x y)

/-- The data of (6.18)-osc for `v` at the time `t`, with the level `m N²`. -/
structure OscDatum {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (p : Vec d)
    (K cq t m : ℝ) (N2 : ℝ≥0∞) (v F : Sample d S → Contact d n → ℝ) : Prop where
  meas : ∀ y, Measurable fun x => F x y
  diff : HasStationaryDiff E.law v
  stat : IsStationaryFun E.law F
  equation : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * F x y
  energy : E.meanEnergy v ≤ ENNReal.ofReal m * N2
  source : E.meanSq F ≤ ENNReal.ofReal (10 * m) * N2
  moment : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
      lqNorm 2 (fun x => ENNReal.ofReal (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
    4 * ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * vecNormSq p)

variable {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {p : Vec d} {s : WalkConst}
  {K U ca cq : ℝ}

theorem MassiveFacts.measurable_volt (hf : MassiveFacts E p K U ca cq) {t : ℝ} (ht : 1 ≤ t)
    (y : Contact d n) : Measurable fun x => E.volt p t x y := by
  have h := (hf.meas t ht y).add_const (vecDot p y.point)
  simpa only [WalkEnv.corr, sub_add_cancel] using h

theorem mass_nonneg_ae (hE : E.IsEnvironment s K U) : ∀ᵐ x ∂E.law, ∀ y, 0 ≤ E.mass x y := by
  filter_upwards [hE.isSpeedMass] with x hx y
  exact (contactArea_pos d n).le.trans (hx.area_le y)

/-- The datum for the first time, `v = u_{T_0}`. -/
theorem oscDatum_first (hE : E.IsEnvironment s K U) (hf : MassiveFacts E p K U ca cq)
    {T₀ m2 : ℝ} {N2 : ℝ≥0∞} (hT1 : 1 ≤ T₀) (hm21 : 1 ≤ m2) (hsl0 : E.slopeEnergy p T₀ ≤ N2) :
    ∃ F, OscDatum E p K cq T₀ m2 N2 (E.volt p T₀) F := by
  have hmassm := mass_nonneg_ae hE
  set F : Sample d S → Contact d n → ℝ := fun x y => -(T₀⁻¹ * E.corr p T₀ x y) with hF
  have hinv : T₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
  have hF2 : ∀ x y, F x y ^ 2 = T₀⁻¹ ^ 2 * E.corr p T₀ x y ^ 2 := fun x y => by
    simp only [hF]
    ring
  have hFm : ∀ y, Measurable fun x => F x y := fun y =>
    ((hf.meas T₀ hT1 y).const_mul _).neg
  have hFs : IsStationaryFun E.law F := fun a => by
    filter_upwards [hf.stat T₀ hT1 a] with x hx y
    simp only [hF, hx y]
  have hsq : E.meanSq F = ENNReal.ofReal (T₀⁻¹ ^ 2) * E.meanSq (E.corr p T₀) := by
    rw [WalkEnv.meanSq, WalkEnv.meanSq, ← lintegral_const_mul _
      (measurable_faceMass hE (hf.meas T₀ hT1) 0).ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [faceSum, Finset.mul_sum, hF2]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨F, hFm, ?_, hFs, ?_, ?_, ?_, ?_⟩
  · exact hf.diff T₀ hT1
  · filter_upwards [hf.equation T₀ hT1] with x hx y
    rw [hx y]
    simp only [hF]
    ring
  · have h1 : E.meanEnergy (E.volt p T₀) ≤ N2 := le_trans le_self_add hsl0
    refine h1.trans (le_mul_of_one_le_left' ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hm21
  · have h1 : E.meanSq F ≤ N2 := by
      rw [hsq, sq, ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), mul_assoc]
      have h2 : ENNReal.ofReal T₀⁻¹ * E.meanSq (E.corr p T₀) ≤ N2 :=
        le_trans le_add_self hsl0
      refine le_trans (mul_le_of_le_one_left' ?_) h2
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hinv
    refine h1.trans (le_mul_of_one_le_left' ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h1 : lqNorm 2 (fun x => ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
        lqNorm 2 (fun x => ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * E.corr p T₀ x y ^ 2)) E.law := by
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
      filter_upwards [hmassm] with x hm
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hm _)
      rw [hF2]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (inv_nonneg.2 (by linarith)) hinv)
    refine (add_le_add_right h1 _).trans ((hf.moment T₀ hT1).trans ?_)
    exact le_mul_of_one_le_left' (by norm_num)

/-- The datum for an increment, `v = u_t - u_{t'}` with `t = 2 t'`. -/
theorem oscDatum_increment (hK : 1 ≤ K) (hE : E.IsEnvironment s K U)
    (hf : MassiveFacts E p K U ca cq)
    {T₀ m2 m2' : ℝ} {N2 : ℝ≥0∞} (hT1 : 1 ≤ T₀) (j' : ℕ) (hm2 : 0 ≤ m2)
    (hm2'0 : 0 ≤ m2') (hm2' : m2' ≤ 2 * m2)
    (hxa : E.corrLevel p T₀ (j' + 1) ≤ ENNReal.ofReal m2 * N2)
    (hxb : E.corrLevel p T₀ j' ≤ ENNReal.ofReal m2' * N2)
    (hDinc : E.meanEnergy (E.increment p T₀ (j' + 1)) ≤ E.corrLevel p T₀ (j' + 1) / 8) :
    ∃ F, OscDatum E p K cq (dyadicTime T₀ (j' + 1)) m2 N2 (E.increment p T₀ (j' + 1)) F := by
  have hmassm := mass_nonneg_ae hE
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have htj0 : ∀ j, 0 < dyadicTime T₀ j := fun j => by linarith [htj j]
  have hsucc : dyadicTime T₀ (j' + 1) = 2 * dyadicTime T₀ j' := by
    simp only [dyadicTime, pow_succ]
    ring
  set t := dyadicTime T₀ (j' + 1) with htdef
  have ht1 : 1 ≤ t := hT1.trans (htj _)
  have ht0 : 0 < t := by linarith
  have htj' : 1 ≤ dyadicTime T₀ j' := hT1.trans (htj j')
  set v := E.increment p T₀ (j' + 1) with hv
  have hvv : v = fun x y => E.volt p t x y - E.volt p (dyadicTime T₀ j') x y := by
    funext x y
    simp only [hv, WalkEnv.increment, WalkEnv.corr, htdef]
    ring
  have hEm : ∀ t', 1 ≤ t' → Measurable fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t' x)) := fun t' ht' =>
    (measurable_cellE hE (hf.measurable_volt ht') 0).ennreal_ofReal
  have hGm : ∀ t', 1 ≤ t' → Measurable fun x =>
      ENNReal.ofReal (faceSum 0 fun y => E.mass x y * E.corr p t' x y ^ 2) := fun t' ht' =>
    (measurable_faceMass hE (hf.meas t' ht') 0).ennreal_ofReal
  have hp0 : 0 ≤ vecNormSq p := by
    rw [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  set F : Sample d S → Contact d n → ℝ := fun x y =>
    -(t⁻¹ * E.corr p t x y - (dyadicTime T₀ j')⁻¹ * E.corr p (dyadicTime T₀ j') x y)
    with hF
  have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hinv' : (dyadicTime T₀ j')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htj'
  have hF2 : ∀ x y, F x y ^ 2 ≤
      2 * E.corr p t x y ^ 2 + 2 * E.corr p (dyadicTime T₀ j') x y ^ 2 := fun x y => by
    have h1 : ∀ (r c : ℝ), 0 ≤ r → r ≤ 1 → (r * c) ^ 2 ≤ c ^ 2 := fun r c h0 h1 => by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0 h1)
    have h2 := h1 t⁻¹ (E.corr p t x y) (inv_nonneg.2 ht0.le) hinv
    have h3 := h1 _ (E.corr p (dyadicTime T₀ j') x y)
      (inv_nonneg.2 (htj0 j').le) hinv'
    simp only [hF, neg_sq]
    nlinarith [sq_nonneg (t⁻¹ * E.corr p t x y +
      (dyadicTime T₀ j')⁻¹ * E.corr p (dyadicTime T₀ j') x y)]
  have hFm : ∀ y, Measurable fun x => F x y := fun y =>
    (((hf.meas t ht1 y).const_mul _).sub ((hf.meas _ htj' y).const_mul _)).neg
  have hFs : IsStationaryFun E.law F := fun a => by
    filter_upwards [hf.stat t ht1 a, hf.stat _ htj' a] with x h1 h2 y
    simp only [hF, h1 y, h2 y]
  have hfaceF : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum 0 fun y => E.mass x y * F x y ^ 2) ≤
      2 * ENNReal.ofReal (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) +
        2 * ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j') x y ^ 2) := by
    filter_upwards [hmassm] with x hm
    have hn : ∀ c : Contact d n → ℝ, 0 ≤ faceSum 0 fun y => E.mass x y * c y ^ 2 :=
      fun c => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (hn _)) (mul_nonneg zero_le_two (hn _))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    refine (mul_le_mul_of_nonneg_left (hF2 x _) (hm _)).trans_eq ?_
    ring
  have hEv : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (v x)) ≤
      2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) +
        2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ j') x)) := by
    filter_upwards [hE.isNetworkField] with x hx
    have hn := (hx.regular 0).isNetwork
    have h0 : ∀ u : Contact d n → ℝ, 0 ≤ cellE (E.field x) 0 u := fun u =>
      cellE_nonneg hn u
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (h0 _)) (mul_nonneg zero_le_two (h0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hvv]
    exact energy_sub_le_two hn (cellVolt (E.volt p t x) 0)
      (cellVolt (E.volt p (dyadicTime T₀ j') x) 0)
  have hsq : E.meanSq F ≤ 2 * E.corrLevel p T₀ (j' + 1) + 2 * E.corrLevel p T₀ j' := by
    have hle : ∀ j'' : ℕ, 2 * ENNReal.ofReal (dyadicTime T₀ j'')⁻¹ ^ 2 *
        E.meanSq (E.corr p (dyadicTime T₀ j'')) ≤ 2 * E.corrLevel p T₀ j'' := by
      intro j''
      have h1 : ENNReal.ofReal (dyadicTime T₀ j'')⁻¹ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (hT1.trans (htj _)))
      rw [sq, WalkEnv.corrLevel, mul_assoc, mul_assoc]
      exact mul_le_mul_right (mul_le_of_le_one_left' h1) _
    refine le_trans ?_ (add_le_add (hle (j' + 1)) (hle j'))
    have hGm' := (measurable_faceMass hE (hf.meas t ht1) 0).ennreal_ofReal
    have hGm'' := (measurable_faceMass hE (hf.meas _ htj') 0).ennreal_ofReal
    rw [WalkEnv.meanSq, WalkEnv.meanSq, WalkEnv.meanSq, ← htdef,
      ← lintegral_const_mul _ hGm', ← lintegral_const_mul _ hGm'',
      ← lintegral_add_left (hGm'.const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hmassm] with x hm
    have hn : ∀ c : Contact d n → ℝ, 0 ≤ faceSum 0 fun y => E.mass x y * c y ^ 2 :=
      fun c => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
    have ht2 : ∀ r : ℝ, 0 ≤ r → 2 * ENNReal.ofReal r ^ 2 = ENNReal.ofReal (2 * r ^ 2) :=
      fun r hr => by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow hr, ENNReal.ofReal_ofNat]
    rw [ht2 _ (inv_nonneg.2 ht0.le), ht2 _ (inv_nonneg.2 (htj0 j').le),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hn _))
        (mul_nonneg (by positivity) (hn _))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : F x (0, c) ^ 2 ≤
        2 * t⁻¹ ^ 2 * E.corr p t x (0, c) ^ 2 +
          2 * (dyadicTime T₀ j')⁻¹ ^ 2 * E.corr p (dyadicTime T₀ j') x (0, c) ^ 2 := by
      simp only [hF, neg_sq]
      nlinarith [sq_nonneg (t⁻¹ * E.corr p t x (0, c) +
        (dyadicTime T₀ j')⁻¹ * E.corr p (dyadicTime T₀ j') x (0, c))]
    refine (mul_le_mul_of_nonneg_left h1 (hm _)).trans_eq ?_
    ring
  refine ⟨F, hFm, ?_, hFs, ?_, ?_, ?_, ?_⟩
  · rw [hvv]
    intro a'
    filter_upwards [hf.diff t ht1 a', hf.diff _ htj' a'] with x h1 h2 y y'
    linear_combination h1 y y' - h2 y y'
  · filter_upwards [hf.equation t ht1, hf.equation _ htj', hE.isNetworkField] with x h1 h2 hx y
    have hn : ∀ z, IsNetwork (E.field x z) := fun z => (hx.regular z).isNetwork
    rw [hvv, op_sub_voltage hn, h1 y, h2 y]
    simp only [hF]
    ring
  · have h1 := hDinc
    refine h1.trans (le_trans ?_ hxa)
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right' (by simp)
  · refine hsq.trans ((add_le_add (mul_le_mul_right hxa _)
      (mul_le_mul_right hxb _)).trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_le_mul_left ?_ _
    change 2 * ENNReal.ofReal m2 + 2 * ENNReal.ofReal (m2') ≤
      ENNReal.ofReal (10 * m2)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by linarith)
        (mul_nonneg zero_le_two hm2'0)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · set X := ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * vecNormSq p) with hX
    have hXj : ENNReal.ofReal
        ((2 * K) ^ cq * dyadicTime T₀ j' ^ 2 * vecNormSq p) ≤ X := by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)) hp0)
      refine pow_le_pow_left₀ (htj0 j').le ?_ 2
      rw [hsucc]
      linarith [htj0 j']
    have h1 := lqNorm_two_le (hEm t ht1) (hEm _ htj') hEv
    have h2 := lqNorm_two_le (hGm t ht1) (hGm _ htj') hfaceF
    refine (add_le_add h1 h2).trans ?_
    calc _ = 2 * (lqNorm 2 (fun x => ENNReal.ofReal
              (cellE (E.field x) 0 (E.volt p t x))) E.law +
            lqNorm 2 (fun x => ENNReal.ofReal
              (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law) +
          2 * (lqNorm 2 (fun x => ENNReal.ofReal
              (cellE (E.field x) 0 (E.volt p (dyadicTime T₀ j') x))) E.law +
            lqNorm 2 (fun x => ENNReal.ofReal (faceSum 0 fun y =>
              E.mass x y * E.corr p (dyadicTime T₀ j') x y ^ 2)) E.law) := by ring
      _ ≤ 2 * X + 2 * X := add_le_add (mul_le_mul_right (hf.moment t ht1) _)
          (mul_le_mul_right ((hf.moment _ htj').trans hXj) _)
      _ = 4 * X := by ring

end HDHC.W9
