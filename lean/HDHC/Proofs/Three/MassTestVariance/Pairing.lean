module

public import HDHC.Proofs.Walk.MassVariance

/-!
# The pairing of a mass average with the records of the walk

Helpers for node AC18d(1). The mass average at time `t` is paired with itself: the value of the
corrector at a start is the mean of the displacement along a recorded lifetime, so only the
projection of the average on the record enters. This is the first half of the proof of
`MassVariance` (`Proofs/Walk/MassVariance.lean`, from which the text is taken), for any procedures
that record one lifetime.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.H5

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem massAverage_pairing [StandardBorelSpace S] (hE : E.IsEnvironment s K U) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (p : Vec d) {t : ℝ} (ht : 1 ≤ t) (r : (Fin d → ℤ) → ℝ)
    (T : Finset (Fin d → ℤ)) (hr : ∀ z ∉ T, r z = 0)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    (hP : RecordsEnvWalk E t (max s.k 1) 1 ν P path) :
    MemLp (E.massAverage p t r) 2 E.law ∧ ∫ x, E.massAverage p t r x ∂E.law = 0 ∧
      ∫⁻ x, ENNReal.ofReal (E.massAverage p t r x ^ 2) ∂E.law ≤
        (ENNReal.ofReal (2 * t) * E.slopeEnergy p t *
            ENNReal.ofReal (∑ z ∈ T, r z ^ 2)) ^ (1 / 2 : ℝ) *
          (∑ z ∈ T, ∑ a : FacePlace d n, ∫⁻ q, ENNReal.ofReal (E.mass q.2 (z, a) *
            ((ν.prod E.law)[fun q => E.massAverage p t r q.2 |
              MeasurableSpace.comap (P (z, a)).recordMap inferInstance] q) ^ 2)
                ∂ν.prod E.law) ^ (1 / 2 : ℝ) := by
  classical
  have hQ := hE.isProbabilityMeasure
  have ht0 : 0 < t := by linarith
  set Q : Measure (Sample d S) := E.law with hQdef
  have hM := isMeasurableEnv hE
  set F : Sample d S → ℝ := E.massAverage p t r with hFdef
  have hsupp : (Observation.mass r).SupportedIn (↑T : Set (Fin d → ℤ)) := fun z hz => hr z hz
  have hFL : MemLp F 2 Q := memLp_observe AffineEnvironment.proof hd hE hK hU p ht hsupp
  have hFm : Measurable F := hM.observe U p t hsupp
  obtain ⟨c0, cq, haff⟩ := AffineEnvironment.proof d s hd
  obtain ⟨hφm, hφs, -, -, hint, hmean, het, -, hmom⟩ := haff n S E K U hK hU hE p t ht
  set et : ℝ≥0∞ := E.slopeEnergy p t with hetdef
  set g : (Fin d → ℤ) → Sample d S → ℝ := fun z x =>
    faceSum z fun y => E.mass x y * E.corr p t x y with hg
  have hFsum : ∀ x, F x = ∑ z ∈ T, r z * g z x := fun x =>
    tsum_eq_sum fun z hz => by rw [hr z hz, zero_mul]
  have hg0 := fun z => integral_faceSum_eq_zero hE hφs hint hmean z
  have hF0 : ∫ x, F x ∂Q = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hFsum),
      integral_finsetSum T fun z _ => (hg0 z).1.const_mul (r z)]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [integral_const_mul, (hg0 z).2, mul_zero]
  refine ⟨hFL, hF0, ?_⟩
  set R : ℝ := ∑ z ∈ T, r z ^ 2 with hR
  set r0 : ℕ := max s.k 1 with hr0
  -- good samples and the records
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  have hgood : ∀ᵐ x ∂Q, IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x a1 a2
    exact ⟨isNetworkField_mono a1 (le_max_left _ _) (by positivity),
      isSpeedMass_mono a2 (le_max_left _ _) (by positivity) a1.one_le_H⟩
  have hadm : ∀ᵐ x ∂Q, (E.walk t x).IsAdmissible := by
    filter_upwards [hgood] with x hx
    exact ((GlobalNetwork.proof d n hd _ fun z => (hx.1.regular z).isNetwork).2.2.2.2.2.2 U c1
      E.rateBound t (E.weights x) (E.mass x) hx.1 ht0 hx.2.area_le).1
  have hm0 : ∀ᵐ x ∂Q, ∀ y, 0 < E.mass x y := by
    filter_upwards [hgood] with x hx y
    exact (contactArea_pos d n).trans_le (hx.2.area_le y)
  have hRL := fun y => RecordLocality.proof (Fin d → ℤ) Ξ (fun _ => S) (P y)
  have hPm : ∀ y, Measurable (P y).recordMap := fun y => (hRL y).1
  have hread : ∀ y, ∀ᵐ q ∂ν.prod Q, IsReadRecord r0 y (P y) (path y) q := fun y =>
    ae_isReadRecord (hP y) (hPm y) (hRL y).2.1 hadm
  have hne : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure Q
  set a0 : S := (Classical.choice hne) 0 with ha0
  set mb : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ := fun y w =>
    E.mass (recordArray a0 w) y with hmb
  have hmbm : ∀ y, Measurable (mb y) := fun y => (hM.mass y).comp (measurable_recordArray a0)
  have hmbeq : ∀ y, ∀ᵐ q ∂ν.prod Q, mb y ((P y).recordMap q) = E.mass q.2 y := fun y => by
    filter_upwards [hread y] with q hq
    exact mass_recordArray hE (le_max_left _ _) a0 q hq ((hRL y).2.2.2.1 q.1 q.2)
  -- the displacement along the recorded path
  set Z : Contact d n → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ := fun y l =>
    vecDot p (Contact.point (WalkPath.endpoint y l)) - vecDot p y.point with hZ
  set Yf : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ := fun y w =>
    Z y (path y w).flatten with hYf
  have hYfm : ∀ y, Measurable (Yf y) := fun y => measurable_record_path (hP y) (Z y)
  set f : Contact d n → Sample d S → Ξ → List (WalkStep (Fin d → ℤ) (Contact d n)) :=
    fun y x ξ => (path y ((P y).recordMap (ξ, x))).flatten with hf
  have hfib : ∀ y x l, MeasurableSet (f y x ⁻¹' {l}) := fun y x l =>
    measurableSet_path_fibre (hP y) (hPm y) x l
  have hint' : ∀ (y : Contact d n) x, (E.walk t x).IsAdmissible →
      ∀ Φ : List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞,
        ∫⁻ ξ, Φ (f y x ξ) ∂ν = (E.walk t x).lexpect y Φ := fun y x hx Φ =>
    lintegral_record_lexpect (hP y) (hPm y) x hx Φ
  have hlaw : ∀ (y : Contact d n) x, (E.walk t x).IsAdmissible →
      ∀ l, ν (f y x ⁻¹' {l}) = (E.walk t x).pathWeight y l := fun y x hx l =>
    measure_path_fibre (hP y) (hPm y) x hx l
  -- the second moment of the displacement
  set sqd : Contact d n → Sample d S → ℝ≥0∞ := fun y x => (E.walk t x).lresolvent
    (fun w => ENNReal.ofReal ((vecDot p w.point - vecDot p y.point) ^ 2)) y with hsqd
  have hsqm : ∀ y, Measurable (sqd y) := fun y =>
    (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
      (fun x => E.walk t x) (hM.rate t) hM.mass measurable_const measurable_const).2.2.1 y
      (fun _ l => ENNReal.ofReal
        ((vecDot p (Contact.point (WalkPath.endpoint y l)) - vecDot p y.point) ^ 2))
      fun _ => measurable_const
  set Y : Finset (Contact d n) := T ×ˢ Finset.univ with hY
  set A : Contact d n → ℝ≥0∞ := fun y => ∫⁻ x, ENNReal.ofReal (E.mass x y) * sqd y x ∂Q with hA
  have hcell : ∀ z, ∑ a : FacePlace d n, A (z, a) = ENNReal.ofReal (2 * t) * et := fun z =>
    sum_mass_displacement hd hK hU hE hM p ht z
  have hAfin : ∀ y, A y ≠ ∞ := fun y => by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 * t)) het.ne) ?_
    rw [← hcell y.1]
    exact Finset.single_le_sum (f := fun a => A (y.1, a)) (fun _ _ => zero_le)
      (Finset.mem_univ y.2)
  have hsqfin : ∀ᵐ x ∂Q, ∀ y, sqd y x ≠ ∞ := by
    rw [ae_all_iff]
    intro y
    have h1 := ae_lt_top (((hM.mass y).ennreal_ofReal).mul (hsqm y)) (hAfin y)
    filter_upwards [h1, hm0] with x hx h0 htop
    simp only [Pi.mul_apply] at hx
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (h0 y)).ne'] at hx
    exact lt_irrefl _ hx
  have hcorr : ∀ᵐ x ∂Q, ∀ y, ∫ ξ, Z y (f y x ξ) ∂ν = E.corr p t x y := by
    filter_upwards [hadm, hsqfin] with x hx hfin y
    set W := E.walk t x with hWdef
    have hZint : W.Integrable y (Z y) := by
      have h1 : ∀ l, ENNReal.ofReal |Z y l| ≤ 1 + ENNReal.ofReal (Z y l ^ 2) := fun l => by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_abs (Z y l), sq_nonneg (|Z y l| - 1), abs_nonneg (Z y l)]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h1 l) _) ?_
      simp only [mul_add, mul_one]
      rw [ENNReal.tsum_add, KilledWalk.tsum_pathWeight hx]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, (hfin y).lt_top⟩
    rw [integral_path_law W y (hfib y x) (hlaw y x hx) hZint]
    have hpw : Summable fun l => (W.pathWeight y l).toReal :=
      ENNReal.summable_toReal (by rw [KilledWalk.tsum_pathWeight hx]; exact ENNReal.one_ne_top)
    have hpw1 : ∑' l, (W.pathWeight y l).toReal = 1 := by
      have h1 : ∀ l, W.pathWeight y l ≠ ∞ := fun l => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum l).trans (KilledWalk.tsum_pathWeight hx y).le)
      rw [← ENNReal.tsum_toReal_eq h1, KilledWalk.tsum_pathWeight hx, ENNReal.toReal_one]
    have hsZ : Summable fun l => (W.pathWeight y l).toReal * Z y l := by
      refine Summable.of_norm ?_
      refine (ENNReal.summable_toReal hZint.ne).congr fun l => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    have h2 : ∀ l, (W.pathWeight y l).toReal *
          vecDot p (Contact.point (WalkPath.endpoint y l)) =
        (W.pathWeight y l).toReal * Z y l +
          (W.pathWeight y l).toReal * vecDot p y.point := fun l => by
      rw [← mul_add, hZ]
      simp only [sub_add_cancel]
    have h3 : E.volt p t x y = (∑' l, (W.pathWeight y l).toReal * Z y l) + vecDot p y.point := by
      change (∑' l, (W.pathWeight y l).toReal *
        vecDot p (Contact.point (WalkPath.endpoint y l))) = _
      rw [tsum_congr h2, hsZ.tsum_add (hpw.mul_right _), tsum_mul_right, hpw1, one_mul]
    change ∑' l, (W.pathWeight y l).toReal * Z y l = E.volt p t x y - vecDot p y.point
    rw [h3, add_sub_cancel_right]
  have hA' : ∀ y, ∫⁻ q, ENNReal.ofReal (E.mass q.2 y * Yf y ((P y).recordMap q) ^ 2)
      ∂ν.prod Q = A y := fun y => by
    have h1 : Measurable fun q : Ξ × Sample d S =>
        ENNReal.ofReal (E.mass q.2 y * Yf y ((P y).recordMap q) ^ 2) :=
      (((hM.mass y).comp measurable_snd).mul
        (((hYfm y).comp (hPm y)).pow_const 2)).ennreal_ofReal
    rw [lintegral_prod_symm _ h1.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hadm, hm0] with x hx h0
    have h2 : ∀ ξ, ENNReal.ofReal (E.mass x y * Yf y ((P y).recordMap (ξ, x)) ^ 2) =
        ENNReal.ofReal (E.mass x y) * ENNReal.ofReal (Z y (f y x ξ) ^ 2) := fun ξ =>
      ENNReal.ofReal_mul (h0 y).le
    rw [lintegral_congr h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hint' y x hx (fun l => ENNReal.ofReal (Z y l ^ 2))]
    rfl
  -- fourth moments
  have hF4 : Integrable (fun x => F x ^ 4) Q := by
    have hL4 : ∀ z, MemLp (g z) 4 Q := fun z =>
      memLp_four_faceSum_corr hK hE hφm hφs (lt_of_le_of_lt
        (le_trans le_add_self (hmom 4 (by norm_num))) ENNReal.ofReal_lt_top) z
    have h1 : MemLp (fun x => ∑ z ∈ T, r z * g z x) 4 Q :=
      memLp_finsetSum T fun z _ => (hL4 z).const_mul (r z)
    exact integrable_pow_four_of_memLp
      (h1.ae_eq (Filter.Eventually.of_forall fun x => (hFsum x).symm))
  -- the pairing with the records
  have hm2 := fun y : Contact d n => integrable_mass_sq hK hE y
  have hsnd : MeasurePreserving Prod.snd (ν.prod Q) Q := measurePreserving_snd
  have hmZ : ∀ y, Integrable (fun q : Ξ × Sample d S =>
      E.mass q.2 y * Yf y ((P y).recordMap q) ^ 2) (ν.prod Q) := fun y => by
    refine ⟨(((hM.mass y).comp measurable_snd).mul
      (((hYfm y).comp (hPm y)).pow_const 2)).aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal ?_).2 ((hA' y).le.trans_lt (hAfin y).lt_top)
    filter_upwards [hsnd.quasiMeasurePreserving.ae hm0] with q hq
    exact mul_nonneg (hq y).le (sq_nonneg _)
  have hprodi : ∀ y, Integrable (fun q : Ξ × Sample d S =>
      E.mass q.2 y * Yf y ((P y).recordMap q) * F q.2) (ν.prod Q) := fun y => by
    refine Integrable.mono' (((hmZ y).add (hsnd.integrable_comp_of_integrable (hm2 y))).add
      (hsnd.integrable_comp_of_integrable hF4)) ((((hM.mass y).comp measurable_snd).mul
      ((hYfm y).comp (hPm y))).mul (hFm.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [hsnd.quasiMeasurePreserving.ae hm0] with q hq
    change ‖E.mass q.2 y * Yf y ((P y).recordMap q) * F q.2‖ ≤
      E.mass q.2 y * Yf y ((P y).recordMap q) ^ 2 + E.mass q.2 y ^ 2 + F q.2 ^ 4
    have h0 := (hq y).le
    set m := E.mass q.2 y
    set z := Yf y ((P y).recordMap q)
    set u := F q.2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
    have h1 : |z| * |u| ≤ z ^ 2 + u ^ 2 := by
      nlinarith [sq_abs z, sq_abs u, sq_nonneg (|z| - |u|), abs_nonneg z, abs_nonneg u]
    have h2 : m * u ^ 2 ≤ m ^ 2 + u ^ 4 := by
      nlinarith [sq_nonneg (m - u ^ 2), mul_nonneg h0 (sq_nonneg u)]
    calc m * |z| * |u| = m * (|z| * |u|) := mul_assoc _ _ _
      _ ≤ m * (z ^ 2 + u ^ 2) := mul_le_mul_of_nonneg_left h1 h0
      _ ≤ m * z ^ 2 + m ^ 2 + u ^ 4 := by nlinarith [h2]
  have hinner : ∀ y, ∀ᵐ x ∂Q, ∫ ξ, E.mass x y * Yf y ((P y).recordMap (ξ, x)) * F x ∂ν =
      E.mass x y * E.corr p t x y * F x := fun y => by
    filter_upwards [hcorr] with x hx
    rw [integral_mul_const, integral_const_mul]
    exact congrArg (fun v => E.mass x y * v * F x) (hx y)
  have hxint : ∀ y, Integrable (fun x => E.mass x y * E.corr p t x y * F x) Q := fun y =>
    (hprodi y).integral_prod_right.congr (hinner y)
  set C : Contact d n → Ξ × Sample d S → ℝ := fun y =>
    (ν.prod Q)[fun q => F q.2 | MeasurableSpace.comap (P y).recordMap inferInstance] with hC
  set Bf : Contact d n → ℝ≥0∞ := fun y =>
    ∫⁻ q, ENNReal.ofReal (E.mass q.2 y * C y q ^ 2) ∂ν.prod Q with hBf
  have hstep : ∀ y, ‖∫ x, E.mass x y * E.corr p t x y * F x ∂Q‖ₑ ≤
      A y ^ (1 / 2 : ℝ) * Bf y ^ (1 / 2 : ℝ) := fun y => by
    have hmR : MeasurableSpace.comap (P y).recordMap inferInstance ≤
        (Prod.instMeasurableSpace : MeasurableSpace (Ξ × Sample d S)) := (hPm y).comap_le
    set h : Ξ × Sample d S → ℝ := fun q =>
      mb y ((P y).recordMap q) * Yf y ((P y).recordMap q) with hh
    have hheq : h =ᵐ[ν.prod Q] fun q => E.mass q.2 y * Yf y ((P y).recordMap q) := by
      filter_upwards [hmbeq y] with q hq
      rw [hh]
      simp only [hq]
    have hhm : StronglyMeasurable[MeasurableSpace.comap (P y).recordMap inferInstance] h :=
      (((hmbm y).comp (comap_measurable (P y).recordMap)).mul
        ((hYfm y).comp (comap_measurable (P y).recordMap))).stronglyMeasurable
    have hGi : Integrable (fun q : Ξ × Sample d S => F q.2) (ν.prod Q) :=
      hsnd.integrable_comp_of_integrable (hFL.integrable one_le_two)
    have hhG : Integrable (h * fun q : Ξ × Sample d S => F q.2) (ν.prod Q) := by
      refine (hprodi y).congr (hheq.mono fun q hq => ?_)
      rw [Pi.mul_apply, hq]
    have h1 : ∫ x, E.mass x y * E.corr p t x y * F x ∂Q = ∫ q, h q * F q.2 ∂ν.prod Q := by
      calc ∫ x, E.mass x y * E.corr p t x y * F x ∂Q
          = ∫ x, ∫ ξ, E.mass x y * Yf y ((P y).recordMap (ξ, x)) * F x ∂ν ∂Q :=
            integral_congr_ae ((hinner y).mono fun x hx => hx.symm)
        _ = ∫ q, E.mass q.2 y * Yf y ((P y).recordMap q) * F q.2 ∂ν.prod Q :=
            (integral_prod_symm _ (hprodi y)).symm
        _ = ∫ q, h q * F q.2 ∂ν.prod Q :=
            integral_congr_ae (hheq.mono fun q hq => by simp only [hq])
    rw [h1, ← hA']
    exact enorm_integral_mul_le_condExp hmR hhm hGi hhG
      ((hM.mass y).comp measurable_snd) ((hYfm y).comp (hPm y))
      ((hsnd.quasiMeasurePreserving.ae hm0).mono fun q hq => (hq y).le) hheq

  -- conclusion
  have hsumF : ∫ x, F x ^ 2 ∂Q =
      ∑ y ∈ Y, r y.1 * ∫ x, E.mass x y * E.corr p t x y * F x ∂Q := by
    have h1 : ∀ x, F x ^ 2 = ∑ y ∈ Y, r y.1 * (E.mass x y * E.corr p t x y * F x) := fun x => by
      rw [sq]
      nth_rewrite 1 [hFsum x]
      rw [hY, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hg]
      simp only [faceSum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h1),
      integral_finsetSum Y fun y _ => (hxint y).const_mul _]
    exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _
  have hmain : ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂Q ≤
      (∑ y ∈ Y, ENNReal.ofReal (r y.1 ^ 2) * A y) ^ (1 / 2 : ℝ) *
        (∑ y ∈ Y, Bf y) ^ (1 / 2 : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hFL.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg _), hsumF]
    refine (Real.ofReal_le_enorm _).trans ((enorm_sum_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun y _ => ?_)
      (sum_enorm_mul_le Y (fun y => r y.1) A Bf)
    rw [enorm_mul]
    exact mul_le_mul_right (hstep y) _
  have hsumA : ∑ y ∈ Y, ENNReal.ofReal (r y.1 ^ 2) * A y =
      ENNReal.ofReal (2 * t) * et * ENNReal.ofReal R := by
    rw [hY, Finset.sum_product, hR, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only
    rw [← Finset.mul_sum, hcell, mul_comm]
  have hsumB : ∑ y ∈ Y, Bf y = ∑ z ∈ T, ∑ a : FacePlace d n, Bf (z, a) := by
    rw [hY, Finset.sum_product]
  rw [hsumA, hsumB] at hmain
  exact hmain

end HDHC.H5
