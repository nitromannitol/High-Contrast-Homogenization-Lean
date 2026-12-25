module

public import HDHC.Proofs.Compact.LastBounds
public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Compact.MomentAmplification.Moments
public import HDHC.Proofs.Walk.LossMoments

/-!
# The terms at flat price: the setting

The hypotheses of `TrialErrors` on one environment, the insertion of a power of a weight, and the
integrals over the faces.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

/-- The hypotheses of `TrialLoads` and `TrialErrors` that come after the constants. -/
structure Setting (𝔟 : CompactBase) (β e η Δ : ℝ) (m₀ N₁ : ℕ) (c E : ℝ) (s : WalkConst)
    (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) {d n : ℕ} {S : Type} [MeasurableSpace S]
    (V : CellEnv d S) (K : ℝ) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
    (G : ℕ → Level d n S) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d)
    (θ : Vec d → ℝ) : Prop where
  one_le_n : 1 ≤ n
  one_lt_K : 1 < K
  mass : IsMassLevel 𝔟 s K c V F m κ₀
  one_le_T : 1 ≤ T₀
  T_le : T₀ ≤ (2 * K * F.U) ^ M
  decay : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw
  list : IsFirstList 𝔟 V c η N₁ F G
  form_eq : F.form b = 1
  minimizer : IsMinimizer V F b u₁ u₂
  cutoff : IsCutoff ((F.radius β e E K * F.U ^ (-(3 * Δ))) • F.A) x₀ (m₀ + d + 3) θ

/-- A power of the weight of one cell can be inserted into a mean with a polynomial moment. -/
theorem weight_insert (d : ℕ) (hd : 1 ≤ d) (s : WalkConst) (r p₀ C₁ δ : ℝ) (hp : 1 < p₀)
    (hC₁ : 0 ≤ C₁) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (𝔟 : CompactBase) (c : ℝ) (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      1 < K → IsMassLevel 𝔟 s K c V F m κ₀ → ∀ (z : Fin d → ℤ) (X : Sample d S → ℝ≥0∞),
        Measurable X → ∫⁻ x, X x ∂V.law ≤ lossFactor K F.U C₁ (δ / 2) →
        lqNorm p₀ X V.law ≤ ENNReal.ofReal ((2 * K * F.U) ^ C₁) →
        ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ r) * X x ∂V.law ≤ lossFactor K F.U C δ := by
  obtain ⟨c', q', hloss⟩ := LossMoments.proof d s (max 1 r) (max 1 C₁) p₀ 1 (δ / 2) hd
    (le_max_left _ _) (le_max_left _ _) hp le_rfl (by linarith)
  refine ⟨|c'| + C₁ + 1, by positivity, ?_⟩
  intro 𝔟 c n S _ _ V K F m κ₀ hK hml z X hX h1 h2
  have hU := hml.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have hB : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  obtain ⟨-, -, h3⟩ := hloss n S (F.walkEnv V m κ₀) K F.U hK.le hU hml.environment F.U {z} hU
    (by rw [Finset.card_singleton, Nat.cast_one]; exact Real.one_le_rpow hB (by positivity))
  obtain ⟨h4, -⟩ := h3 X 1 hX (by
    rw [mul_one]
    exact h2.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hB (le_max_right _ _))))
  have hone : 1 ≤ lossFactor K F.U C₁ (δ / 2) := one_le_lossFactor hK hU hC₁ (by linarith)
  have hUi : ENNReal.ofReal (F.U ^ (-1 : ℝ)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
  calc _ ≤ ∫⁻ x, (({z} : Finset (Fin d → ℤ)).sup fun z =>
          ENNReal.ofReal ((F.walkEnv V m κ₀).weights x z) ^ (max 1 r)) * X x ∂V.law := by
        refine lintegral_mono_ae ?_
        filter_upwards [hml.cellEnv.one_le_weight] with x hx
        gcongr
        have h0 : 0 < (F.walkEnv V m κ₀).weights x z := lt_of_lt_of_le one_pos (hx z)
        rw [Finset.sup_singleton, ENNReal.ofReal_rpow_of_pos h0]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_le (hx z) (le_max_right _ _))
    _ ≤ lossFactor K F.U c' (δ / 2) * (lossFactor K F.U C₁ (δ / 2) +
        lossFactor K F.U C₁ (δ / 2)) := by
        refine h4.trans ?_
        gcongr
        · exact h1
        · rw [mul_one]
          exact hUi.trans hone
    _ = ENNReal.ofReal 2 * lossFactor K F.U (c' + C₁) δ := by
        rw [← two_mul, mul_left_comm, lossFactor_mul_lossFactor hK hU0, add_halves]
        norm_num
    _ ≤ lossFactor K F.U (c' + C₁ + 1) δ := by
        rw [lossFactor, lossFactor, ← ENNReal.ofReal_mul zero_le_two,
          Real.rpow_add_one (by linarith : (2 * K) ≠ 0)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : 0 ≤ (2 * K) ^ (c' + C₁) * F.U ^ δ := by positivity
        nlinarith
    _ ≤ _ := lossFactor_mono hK hU0.le (by linarith [le_abs_self c'])

/-- Jensen for the square, on a probability space. -/
theorem ofReal_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    ENNReal.ofReal ((∫ t, g t ∂μ) ^ 2) ≤ ∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂μ := by
  have h1 : ∀ v : ℝ, ENNReal.ofReal (v ^ 2) = ‖v‖ₑ ^ (2 : ℝ) := fun v => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    norm_num
  simp only [h1]
  have h2 := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (p := 1) (q := 2) (f := g) (by norm_num)
  rw [eLpNorm_one_eq_lintegral_enorm hg, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
    (by norm_num) hg] at h2
  simp only [ENNReal.toReal_ofNat] at h2
  calc ‖∫ t, g t ∂μ‖ₑ ^ (2 : ℝ) ≤ (∫⁻ t, ‖g t‖ₑ ∂μ) ^ (2 : ℝ) := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ ≤ ((∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by gcongr
    _ = _ := by rw [← ENNReal.rpow_mul]; norm_num

/-- The mean and a higher moment of a nonnegative random variable `X`. -/
structure IsSmall {d : ℕ} {S : Type*} [MeasurableSpace S] (V : CellEnv d S) (K U C δ p : ℝ)
    (X : Sample d S → ℝ≥0∞) : Prop where
  measurable : Measurable X
  mean : ∫⁻ x, X x ∂V.law ≤ lossFactor K U C δ
  moment : lqNorm p X V.law ≤ ENNReal.ofReal ((2 * K * U) ^ C)

theorem IsSmall.mono {d : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {K U C δ p : ℝ}
    {X Y : Sample d S → ℝ≥0∞} (hY : IsSmall V K U C δ p Y) (hp : 0 ≤ p) (hX : Measurable X)
    (h : ∀ x, X x ≤ Y x) : IsSmall V K U C δ p X :=
  ⟨hX, (lintegral_mono h).trans hY.mean,
    (CompactK2.lqNorm_mono_ae hp (.of_forall h)).trans hY.moment⟩

/-- Minkowski for an average, for every `q ≥ 1`. -/
theorem lqNorm_lintegral_le' {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure α}
    {Q : Measure Ω} [IsFiniteMeasure μ] [SFinite Q] {q : ℝ} (hq : 1 ≤ q) {X : α → Ω → ℝ≥0∞}
    (hX : Measurable (Function.uncurry X)) {B : ℝ≥0∞} (hB : ∀ t, lqNorm q (X t) Q ≤ B) :
    lqNorm q (fun x => ∫⁻ t, X t x ∂μ) Q ≤ μ Set.univ * B := by
  rcases hq.eq_or_lt with rfl | hq
  · rw [lqNorm_one]
    have h1 : Measurable (Function.uncurry fun (x : Ω) (t : α) => X t x) :=
      hX.comp measurable_swap
    rw [lintegral_lintegral_swap h1.aemeasurable]
    refine (lintegral_mono fun t => ?_).trans_eq (by rw [lintegral_const, mul_comm])
    have h2 := hB t
    rwa [lqNorm_one] at h2
  · exact lqNorm_lintegral_le hq hX (.of_forall hB)

theorem volume_closedCell (d : ℕ) : volume (closedCell d) = 1 := by
  have h : closedCell d = cellAt 0 := by
    ext y; rw [mem_cellAt, sub_zero]
  rw [h, volume_cellAt]

theorem measurable_squarePoint {d n : ℕ} (a : Terminal d n) :
    Continuous fun t : Vec d => squarePoint a t := by
  unfold squarePoint
  fun_prop

/-- The norm of a face integral by the mean square of the field on the faces. -/
theorem currentNormSq_faceFlux_le {d n : ℕ} {V : Vec d → Vec d} (hV : Continuous V)
    (z : Fin d → ℤ) : ENNReal.ofReal (currentNormSq (fun a : Terminal d n => faceFlux V z a)) ≤
      ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, ENNReal.ofReal (vecNormSq (V (intVec z + squarePoint a t))) := by
  have : IsProbabilityMeasure (volume.restrict (closedCell d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_closedCell]⟩
  have hω := contactArea_pos d n
  rw [currentNormSq, ENNReal.ofReal_sum_of_nonneg fun a _ => by positivity]
  refine Finset.sum_le_sum fun a _ => ?_
  have e1 : ‖faceFlux V z a‖ ^ 2 / contactArea d n = contactArea d n *
      (∫ t in closedCell d, vecDot (V (intVec z + squarePoint a t)) a.normal) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, faceFlux, mul_pow]
    field_simp
  rw [e1, ENNReal.ofReal_mul hω.le]
  gcongr
  have hc : Continuous fun t => vecDot (V (intVec z + squarePoint a t)) a.normal := by
    have h1 := hV.comp (continuous_const.add (measurable_squarePoint a) :
      Continuous fun t => intVec z + squarePoint a t)
    unfold vecDot
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h1).mul continuous_const
  refine (ofReal_integral_sq_le hc.aestronglyMeasurable).trans (lintegral_mono fun t => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := abs_vecDot_le (V (intVec z + squarePoint a t)) a.normal
  have h3 : vecNormSq a.normal = 1 := by
    have h5 : a.sign * a.sign = 1 := by unfold Terminal.sign; split_ifs <;> norm_num
    simp [vecNormSq, vecDot, Terminal.normal, Pi.single_apply, h5]
  rw [h3, Real.sqrt_one, mul_one] at h2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rwa [sq_abs, Real.sq_sqrt (vecNormSq_nonneg _)] at h4

/-- The norm of the face integrals of a random field. -/
theorem lqNorm_faceFlux_le {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    [SFinite V.law] {q : ℝ} (hq : 1 ≤ q) {Y : Vec d → Sample d S → ℝ≥0∞}
    (hY : Measurable (Function.uncurry Y)) {B : ℝ≥0∞} (hB : ∀ y, lqNorm q (Y y) V.law ≤ B)
    (z : Fin d → ℤ) : lqNorm q (fun x => ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, Y (intVec z + squarePoint a t) x) V.law ≤
      ENNReal.ofReal (2 * d) * B := by
  have hq0 : 0 < q := by linarith
  have : IsProbabilityMeasure (volume.restrict (closedCell d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_closedCell]⟩
  have hp : ∀ a : Terminal d n, Measurable (Function.uncurry fun (t : Vec d) (x : Sample d S) =>
      Y (intVec z + squarePoint a t) x) := fun a =>
    hY.comp ((((continuous_const.add (measurable_squarePoint a)) :
      Continuous fun t => intVec z + squarePoint a t).measurable.comp measurable_fst).prodMk
      measurable_snd)
  have hm : ∀ a : Terminal d n, Measurable fun x =>
      ∫⁻ t in closedCell d, Y (intVec z + squarePoint a t) x := fun a =>
    (hp a).lintegral_prod_left'
  refine (CompactK2.lqNorm_sum_le hq _ fun a _ => ((hm a).const_mul _).aemeasurable).trans ?_
  rw [← sum_contactArea d n, ENNReal.ofReal_sum_of_nonneg fun _ _ => (contactArea_pos d n).le,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
  gcongr
  have h := lqNorm_lintegral_le' (μ := volume.restrict (closedCell d)) hq (hp a) fun t => hB _
  rwa [measure_univ, one_mul] at h

theorem measurable_ofReal_vecNormSq {d : ℕ} :
    Measurable fun v : Vec d => ENNReal.ofReal (vecNormSq v) := by
  have : Continuous fun v : Vec d => vecNormSq v := by
    simp only [vecNormSq, vecDot]; fun_prop
  exact this.measurable.ennreal_ofReal

/-- A sum over the faces of averages of `Y`, with the bounds of `Y` at every point. -/
theorem isSmall_faces {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} [SFinite V.law]
    {K U C δ p : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hp : 1 ≤ p) {Y : Vec d → Sample d S → ℝ≥0∞}
    (hY : Measurable (Function.uncurry Y)) (h1 : ∀ y, lqNorm 1 (Y y) V.law ≤ lossFactor K U C δ)
    (h2 : ∀ y, lqNorm p (Y y) V.law ≤ ENNReal.ofReal ((2 * K * U) ^ C)) (z : Fin d → ℤ) :
    IsSmall V K U (C + (1 + 2 * d)) δ p fun x => ∑ a : Terminal d n,
      ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, Y (intVec z + squarePoint a t) x := by
  have hU0 : 0 < U := by linarith
  have hB0 : 0 < 2 * K * U := by positivity
  have hdK : 2 * (d : ℝ) ≤ (2 * K) ^ (1 + 2 * d : ℝ) :=
    (by linarith : 2 * (d : ℝ) ≤ 1 + 2 * d).trans (HDHC.le_two_mul_rpow hK (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith))
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.measurable_fun_sum _ fun a _ => Measurable.const_mul ?_ _
    exact (hY.comp ((((continuous_const.add (measurable_squarePoint a)) :
      Continuous fun t => intVec z + squarePoint a t).measurable.comp measurable_fst).prodMk
      measurable_snd)).lintegral_prod_left'
  · have h3 := lqNorm_faceFlux_le (n := n) le_rfl hY h1 z
    rw [lqNorm_one] at h3
    refine h3.trans ?_
    rw [mul_comm, ← lossFactor_mul_rpow hK hU0.le]
    gcongr
  · refine (lqNorm_faceFlux_le (n := n) hp hY h2 z).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), add_comm C, Real.rpow_add hB0]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact hdK.trans (Real.rpow_le_rpow (by linarith)
      (le_mul_of_one_le_right (by linarith) hU) (by positivity))

/-- Measurability of the errors of the face integrals; `c = 0` is the face integral itself. -/
theorem measurable_faceFlux {d n : ℕ} {S : Type*} [MeasurableSpace S]
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, Continuous (f x))
    (hm : ∀ y, Measurable fun x => f x y) (z : Fin d → ℤ) (c : ℝ) : Measurable fun x =>
      ENNReal.ofReal (currentNormSq (fun a : Terminal d n =>
        faceFlux (f x) z a - c * flatCurrent (f x (intVec z)) a)) := by
  have hf2 := measurable_uncurry_of_continuous (g := f) hf hm
  have hdot : ∀ w : Vec d, Measurable fun v : Vec d => vecDot v w := fun w => by
    have : Continuous fun v : Vec d => vecDot v w := by simp only [vecDot]; fun_prop
    exact this.measurable
  have h1 : ∀ a : Terminal d n, Measurable fun x => faceFlux (f x) z a := fun a => by
    have h3 : Measurable fun w : Sample d S × Vec d => intVec z + squarePoint a w.2 :=
      ((measurable_squarePoint a).measurable.comp measurable_snd).const_add _
    have h2 : Measurable (Function.uncurry fun (x : Sample d S) (t : Vec d) =>
        vecDot (f x (intVec z + squarePoint a t)) a.normal) :=
      (hdot a.normal).comp (hf2.comp (measurable_fst.prodMk h3))
    exact (h2.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (closedCell d))).measurable.const_mul _
  have h2 : ∀ a : Terminal d n, Measurable fun x => flatCurrent (f x (intVec z)) a := fun a =>
    ((hdot a.normal).comp (hm _)).const_mul _
  unfold currentNormSq
  exact (Finset.measurable_fun_sum _ fun a _ =>
    ((((h1 a).sub ((h2 a).const_mul c)).norm.pow_const 2).div_const _)).ennreal_ofReal

/-- The face integrals of a random field that is smooth for every sample. -/
theorem isSmall_faceFlux {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S}
    [SFinite V.law] {K U C δ p : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hp : 1 ≤ p)
    {f : Sample d S → Vec d → Vec d} (hf : ∀ x, Continuous (f x))
    (hm : ∀ y, Measurable fun x => f x y)
    (h1 : ∀ y, lqNorm 1 (fun x => ENNReal.ofReal (vecNormSq (f x y))) V.law ≤ lossFactor K U C δ)
    (h2 : ∀ y, lqNorm p (fun x => ENNReal.ofReal (vecNormSq (f x y))) V.law ≤
      ENNReal.ofReal ((2 * K * U) ^ C)) (z : Fin d → ℤ) :
    IsSmall V K U (C + (1 + 2 * d)) δ p fun x => ENNReal.ofReal
      (currentNormSq (fun a : Terminal d n => faceFlux (f x) z a)) := by
  have hY : Measurable (Function.uncurry fun (y : Vec d) (x : Sample d S) =>
      ENNReal.ofReal (vecNormSq (f x y))) :=
    measurable_ofReal_vecNormSq.comp
      ((measurable_uncurry_of_continuous (g := f) hf hm).comp measurable_swap)
  have h3 := measurable_faceFlux (n := n) hf hm z 0
  simp only [zero_mul, sub_zero] at h3
  exact (isSmall_faces (n := n) hK hU hp hY h1 h2 z).mono (by linarith) h3
    fun x => currentNormSq_faceFlux_le (hf x) z

end TrialLoad

end HDHC
