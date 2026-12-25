module

public import HDHC.Statements.Three.TestMoments
public import HDHC.Statements.Three.EllipsoidExit
public import HDHC.Proofs.Compact.LowerLevelFields.Cost
public import HDHC.Proofs.Walk.MarkPairing
public import HDHC.Proofs.Three.UnitTestVariance.Geometry
public import HDHC.Proofs.Three.UnitTestVariance.Moments
public import HDHC.Proofs.Three.UnitTestVariance.Numbers

/-!
# The inputs of the variance of unit tests, at one environment

Helpers for node AC18d(2): the pairing with the mark, the total cost of the unit test, its eighth
moment, and the mass of the paths that reach the data and leave the ellipsoid of their start.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {W : WalkEnv d n S} {s : WalkConst} {K U t : ℝ}

/-- The variance as the pairing of the mark with the projections on the records. -/
theorem variance_pairing [StandardBorelSpace S] (hE : W.IsEnvironment s K U) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (ht : 1 ≤ t) (p x₀ : Vec d) (a c : (Fin d → ℤ) → Vec d)
    (B : Finset (Fin d → ℤ)) (hac : ∀ z ∉ B, a z = 0 ∧ c z = 0)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (WalkStep (Fin d → ℤ) (Contact d n)))
    (mz : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ)
    (hPm : ∀ y, Measurable (P y).recordMap) (hpm : ∀ y l, MeasurableSet (path y ⁻¹' {l}))
    (hmzm : ∀ y, Measurable (mz y))
    (hlaw : ∀ y, ∀ᵐ x ∂W.law, ∀ l, ν {ξ | path y ((P y).record ξ x) = l} =
      (W.transpose.walk t x).pathWeight y l)
    (hmzeq : ∀ y, ∀ᵐ q ∂ν.prod W.law, mz y ((P y).recordMap q) =
      W.mass q.2 y * W.fluxMark U t a c q.2 y (path y ((P y).recordMap q)))
    (G : Sample d S → ℝ) (hGm : Measurable G) (hFL : MemLp (W.observe U p t (.flux a c)) 2 W.law)
    (hG : ∀ x, G x = W.observe U p t (.flux a c) x - ∫ x', W.observe U p t (.flux a c) x' ∂W.law) :
    ∫ x, G x ^ 2 ∂W.law = t⁻¹ * ∑' y, ∫ q, mz y ((P y).recordMap q) *
      (vecDot p (y.point - x₀) * ((ν.prod W.law)[fun q => G q.2 |
        MeasurableSpace.comap (P y).recordMap inferInstance]) q) ∂ν.prod W.law := by
  have hprob := hE.isProbabilityMeasure
  have hGeq : G = fun x => W.observe U p t (.flux a c) x -
      ∫ x', W.observe U p t (.flux a c) x' ∂W.law := funext hG
  have hGL : MemLp G 2 W.law := hGeq ▸ hFL.sub (memLp_const _)
  obtain ⟨-, hF1, hF2⟩ := MarkPairing.proof d s hd n S W K U hK hU hE p x₀ t a c
    (B : Set (Fin d → ℤ)) ht B.finite_toSet (fun z hz => hac z hz) Ξ ν P path mz hPm hpm hmzm hlaw
    hmzeq G hGm hGL
  have h1 := hF2 Set.univ
  have hG0 : ∫ x, G x ∂W.law = 0 := by
    rw [hGeq, integral_sub (hFL.integrable one_le_two) (integrable_const _), integral_const]
    simp
  have h3 : Integrable (fun x => W.observe U p t (.flux a c) x * G x) W.law :=
    hFL.integrable_mul hGL
  have h4 : ∀ x, G x ^ 2 = W.observe U p t (.flux a c) x * G x -
      (∫ x', W.observe U p t (.flux a c) x' ∂W.law) * G x := fun x => by
    rw [hG x]
    ring
  have h2 : ∫ x, G x ^ 2 ∂W.law = ∫ x, W.observe U p t (.flux a c) x * G x ∂W.law := by
    rw [integral_congr_ae (ae_of_all _ h4),
      integral_sub h3 ((hGL.integrable one_le_two).const_mul _), integral_const_mul, hG0,
      mul_zero, sub_zero]
  rw [h2]
  refine (integral_congr_ae ?_).trans (h1.trans ?_)
  · filter_upwards [hF1] with x hx
    rw [hx]
  · congr 1
    rw [tsum_univ (fun y => ∫ q, mz y ((P y).recordMap q) * vecDot p (y.point - x₀) *
      ((ν.prod W.law)[fun q => G q.2 |
        MeasurableSpace.comap (P y).recordMap inferInstance]) q ∂ν.prod W.law)]
    exact tsum_congr fun y => integral_congr_ae (ae_of_all _ fun q => mul_assoc _ _ _)

/-- The eighth moment of a centred observation, from the bound of its eighth norm. -/
theorem lintegral_centred_pow_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (F : Ω → ℝ) (hF : Measurable F) {P T C8 et v : ℝ} (hP : 0 < P)
    (hT : 0 < T) (het : 0 ≤ et) (hv : 0 ≤ v)
    (h : lqNorm 8 (fun x => ENNReal.ofReal |F x|) Q ≤
      ENNReal.ofReal ((P * T) ^ C8) *
        (ENNReal.ofReal et * ENNReal.ofReal v) ^ (1 / 2 : ℝ)) :
    ∫⁻ x, ‖F x - ∫ x', F x' ∂Q‖ₑ ^ 8 ∂Q ≤
      ENNReal.ofReal (4 * (P * T) ^ (2 * C8) * (et * v)) ^ 4 := by
  have hPT0 : 0 < P * T := mul_pos hP hT
  rw [← ENNReal.ofReal_mul het, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg het hv) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity)] at h
  set B : ℝ := (P * T) ^ C8 * √(et * v) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ∫⁻ x, ‖F x‖ₑ ^ 8 ∂Q ≤ ENNReal.ofReal B ^ 8 := by
    have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 8 by norm_num)
    unfold lqNorm at h2
    rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one,
      show (8 : ℝ) = (8 : ℕ) by norm_num] at h2
    simp only [ENNReal.rpow_natCast] at h2
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) h2
    rw [← ofReal_norm, Real.norm_eq_abs]
  refine (lintegral_sub_integral_pow_le Q _ hF h1).trans (le_of_eq ?_)
  have h3 : (2 * B) ^ 8 = (4 * (P * T) ^ (2 * C8) * (et * v)) ^ 4 := by
    have h4 : √(et * v) ^ 8 = (et * v) ^ 4 := by
      rw [show 8 = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg het hv)]
    have h5 : ((P * T) ^ C8) ^ 8 = ((P * T) ^ (2 * C8)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hPT0.le,
        ← Real.rpow_mul hPT0.le]
      congr 1
      push_cast
      ring
    rw [hB, mul_pow, mul_pow, h4, h5, mul_pow, mul_pow]
    ring
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), h3]

/-- The starting mass at a start in terms of the record. -/
theorem exists_mass_weight (hE : W.IsEnvironment s K U) (hd : 1 ≤ d) (ht : 0 < t)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n))))
    (hPm : ∀ y, Measurable (P y).recordMap)
    (hRE : RecordsEnvWalk W.transpose t (max s.k 1) 1 ν P path) :
    ∃ w : Contact d n → Ξ × Sample d S → ℝ,
      (∀ y, Measurable[MeasurableSpace.comap (P y).recordMap inferInstance] (w y)) ∧
      ∀ y, ∀ᵐ q ∂ν.prod W.law, ENNReal.ofReal (w y q) = ENNReal.ofReal (W.mass q.2 y) := by
  have hprob := hE.isProbabilityMeasure
  have hne : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure W.law
  have hE' := (EnvironmentTranspose.proof d n s S W K U hE).1
  obtain ⟨mb, hmbm, hmbe⟩ := LongRecord.exists_mass_record (Q := W.law) (ν := ν) (k := s.k)
    (R := max s.k 1) (m := W.mass) (le_max_left _ _) hE.mass_local (W8.isMeasurableEnv hE).mass
    (W := fun x => W.transpose.walk t x) (LongRecord.ae_isAdmissible hd hE' ht) hRE
  refine ⟨fun y q => (mb y ((P y).recordMap q)).toReal,
    fun y => ((hmbm y).comp (comap_measurable _)).ennreal_toReal, fun y => ?_⟩
  have h1 : ∀ᵐ z ∂W.law.prod ν, mb y ((P y).recordMap z.swap) =
      ENNReal.ofReal (W.mass z.1 y) := by
    refine (Measure.ae_prod_iff_ae_ae ?_).2 (hmbe y)
    exact measurableSet_eq_fun ((hmbm y).comp ((hPm y).comp measurable_swap))
      (((W8.isMeasurableEnv hE).mass y).comp measurable_fst).ennreal_ofReal
  have h2 := (Measure.measurePreserving_swap (μ := ν) (ν := W.law)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with q hq
  change mb y ((P y).recordMap q) = ENNReal.ofReal (W.mass q.2 y) at hq
  rw [hq, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

/-- The mass of the event that the recorded path lies in a set. -/
theorem lintegral_mass_event (hE : W.IsEnvironment s K U) (hd : 1 ≤ d) (ht : 0 < t)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n))))
    (hPm : ∀ y, Measurable (P y).recordMap)
    (hRE : RecordsEnvWalk W.transpose t (max s.k 1) 1 ν P fun y w => [(path y w).flatten])
    (Sp : Finset (Fin d → ℤ)) (L : Mat d) (y : Contact d n)
    (hbad : MeasurableSet
      ((fun q => (path y ((P y).recordMap q)).flatten) ⁻¹' badPaths Sp L y)) :
    ∫⁻ q, ((fun q => (path y ((P y).recordMap q)).flatten) ⁻¹' badPaths Sp L y).indicator
        (fun q => ENNReal.ofReal (W.mass q.2 y)) q ∂ν.prod W.law =
      badMass W.transpose t Sp L y := by
  classical
  have hprob := hE.isProbabilityMeasure
  have hE' := (EnvironmentTranspose.proof d n s S W K U hE).1
  have hmassm : Measurable fun q : Ξ × Sample d S => ENNReal.ofReal (W.mass q.2 y) :=
    (((W8.isMeasurableEnv hE).mass y).comp measurable_snd).ennreal_ofReal
  rw [lintegral_prod_symm _ (hmassm.indicator hbad).aemeasurable]
  have hadm : ∀ᵐ x ∂W.law, (W.transpose.walk t x).IsAdmissible :=
    LongRecord.ae_isAdmissible hd hE' ht
  refine lintegral_congr_ae ?_
  filter_upwards [hadm] with x hx
  set A := (fun q : Ξ × Sample d S => (path y ((P y).recordMap q)).flatten) ⁻¹' badPaths Sp L y
    with hA
  have h1 : ∀ ξ, A.indicator (fun q => ENNReal.ofReal (W.mass q.2 y)) (ξ, x) =
      ENNReal.ofReal (W.mass x y) * (fun l => if l ∈ badPaths Sp L y then 1 else 0)
        (path y ((P y).recordMap (ξ, x))).flatten := fun ξ => by
    by_cases h : (path y ((P y).recordMap (ξ, x))).flatten ∈ badPaths Sp L y
    · rw [Set.indicator_of_mem (show (ξ, x) ∈ A from h)]
      simp only [ite_eq_left h, mul_one]
    · rw [Set.indicator_of_notMem (show (ξ, x) ∉ A from h)]
      simp only [ite_eq_right h, mul_zero]
  rw [lintegral_congr h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (W.mass x y) * _ =
    ENNReal.ofReal (W.mass x y) * (W.transpose.walk t x).prob y (badPaths Sp L y)
  congr 1
  have h2 := W8.lintegral_record_lexpect (hRE y) (hPm y) x hx
    fun l => if l ∈ badPaths Sp L y then 1 else 0
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h2
  exact h2

/-- The masses of the paths that reach the data and leave the ellipsoid, summed over the cells with
the weight `(1 + |z - z₀|)²`: near the data by the exit bound, far from them by the range of the
walk. -/
theorem sum_exit_le (hE : W.IsEnvironment s K U) {Sp : Finset (Fin d → ℤ)} {L : Mat d}
    {z₀ : Fin d → ℤ} {Rs D mm : ℕ} {P T Cx Cm K1 w' w₀ cr M2 A1 A2 : ℝ}
    (hP : 1 ≤ P) (hT : 1 ≤ T) (hCx : 0 ≤ Cx) (hCm : 0 ≤ Cm) (hK1 : 2 ≤ K1)
    (hDlow : T ^ K1 ≤ D) (hDup : (D : ℝ) ≤ 2 * T ^ K1) (hcr : 0 ≤ cr) (hM2 : M2 = (P * T) ^ Cm)
    (ht : 1 ≤ t) (htT : t ≤ T) (hA1 : A1 = 5 ^ d * 9)
    (hA2 : A2 = √cr * 2 ^ (mm + 2 * d + 2) * 8 * 2 ^ (2 * d) * (W8.latticeSum d).toReal)
    (hw₀ : w₀ = 2 * (K1 * (d + 2) + w')) (hmm : 2 * (d : ℝ) + 2 + Cm / 2 + w' ≤ mm)
    (hRs : 2 * (Rs + 1) ≤ D) (hSp : ∀ z ∈ Sp, latticeSize (z - z₀) ≤ Rs)
    (hnear : ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (W.transpose.mass x (0, a)) *
      (W.transpose.walk t x).prob (0, a) {l | Leaves L (0, a) l} ∂W.transpose.law ≤
      ENNReal.ofReal (P ^ Cx * T ^ (-w₀)))
    (hface : ∀ z : Fin d → ℤ,
      ∫⁻ x, ENNReal.ofReal (faceSum z (W.mass x)) ^ 2 ∂W.law ≤ ENNReal.ofReal M2)
    (hrange : ∀ᵐ x ∂W.transpose.law, ∀ y, (W.transpose.walk t x).lexpect y (fun l =>
      ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst y l).ncard +
        Metric.diam (WalkPath.visited Prod.fst y l)) ^ (2 * (mm + 2 * d + 2)))) ≤
      ENNReal.ofReal (cr * t ^ (2 * (mm + 2 * d + 2)))) :
    ∑' z : Fin d → ℤ, ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) *
        cellBad W.transpose t Sp L z ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((A1 + A2) * P ^ ((Cx + Cm) / 2) * T ^ (-w')) := by
  have hprob := hE.isProbabilityMeasure
  have hE' := (EnvironmentTranspose.proof d n s S W K U hE).1
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hD1r : (1 : ℝ) ≤ D := (Real.one_le_rpow hT (by linarith)).trans hDlow
  have hD1 : 1 ≤ D := by exact_mod_cast hD1r
  have hM20 : 0 ≤ M2 := by rw [hM2]; positivity
  have hM21 : 1 ≤ M2 := hM2 ▸ Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hP hT) hCm
  have hmass1 : ∀ z, ∑ a : FacePlace d n,
      ∫⁻ x, ENNReal.ofReal (W.transpose.mass x (z, a)) ∂W.transpose.law ≤
      ENNReal.ofReal (2 * M2) := by
    intro z
    change ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (W.mass x (z, a)) ∂W.law ≤ _
    rw [← lintegral_finsetSum _ fun a _ => ((W8.isMeasurableEnv hE).mass _).ennreal_ofReal]
    have h1 : ∀ᵐ x ∂W.law, ∑ a : FacePlace d n, ENNReal.ofReal (W.mass x (z, a)) ≤
        1 + ENNReal.ofReal (faceSum z (W.mass x)) ^ 2 := by
      filter_upwards [W8.ae_goodSample hE] with x hx
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hx.mass_nonneg _]
      change ENNReal.ofReal (faceSum z (W.mass x)) ≤ _
      rcases le_total (ENNReal.ofReal (faceSum z (W.mass x))) 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, two_mul,
      ENNReal.ofReal_add hM20 hM20]
    exact add_le_add (ENNReal.one_le_ofReal.2 hM21) (hface z)
  have h := tsum_cellBad_le (E := W.transpose) (t := t) (L := L) (z₀ := z₀) (Sp := Sp) hE'
    (Rs := Rs) (D := D) (m := mm) (ε := P ^ Cx * T ^ (-w₀)) (c := cr) (M1 := 2 * M2) hcr
    (by positivity) ht0 hD1 hRs hSp hnear hmass1 hrange
  refine h.trans ?_
  have hLS := W8.latticeSum_ne_top d
  rw [← ENNReal.ofReal_toReal hLS, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn1 := near_numbers (P := P) (T := T) (Cx := Cx) (Cm := Cm) (K1 := K1) (w' := w')
    (w₀ := w₀) (D := (D : ℝ)) (A1 := A1) (d := d) hP hT hCm (by linarith) (Nat.cast_nonneg D)
    hDup hA1 hw₀
  have hf1 := far_numbers (P := P) (T := T) (Cx := Cx) (Cm := Cm) (K1 := K1) (w' := w')
    (D := (D : ℝ)) (cr := cr) (M2 := M2) (t := t) (L := (W8.latticeSum d).toReal) (A2 := A2)
    (d := d) (mm := mm) hP hT hCx hK1 hDlow hcr hM2 ht0 htT ENNReal.toReal_nonneg hA2 hmm
  refine (add_le_add hn1 hf1).trans_eq ?_
  ring

end HDHC.H5
