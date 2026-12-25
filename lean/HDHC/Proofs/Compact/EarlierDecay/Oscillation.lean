module

public import HDHC.Proofs.Walk.IterationChoice.Data
import HDHC.Proofs.Walk.IterationChoice.Facts

/-!
# The oscillation of the increments from the oscillation of stationary solutions

Helpers of the target `EarlierDecay.Stmt`. The bound of (8.3) for one time and one set of cells is
taken as a hypothesis, in the form that `StationaryOscillation.Stmt` gives it, and is applied to
`v_0 = u_{T_0}` with the slope `p` and to `v_j = u_{T_j} - u_{T_{j-1}}` with slope zero.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K13

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {p : Vec d} {s : WalkConst}
  {K U ca cq : ℝ}

/-- The mean of `(c φ)²` for a constant `c`. -/
private theorem meanSq_smul (hE : E.IsEnvironment s K U) {f : Sample d S → Contact d n → ℝ}
    (hf : ∀ y, Measurable fun x => f x y) (c : ℝ) :
    E.meanSq (fun x y => -(c * f x y)) = ENNReal.ofReal (c ^ 2) * E.meanSq f := by
  rw [WalkEnv.meanSq, WalkEnv.meanSq,
    ← lintegral_const_mul _ (W9.measurable_faceMass hE hf 0).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  simp only [faceSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The data of the oscillation bound for `v_j`, with the source measured at the time `T_j`:
`T_j [F²]_m ≤ 10 M 2^{-σ j} N²`. -/
theorem exists_datum (hK1 : 1 ≤ K) (hE : E.IsEnvironment s K U) (hf : W9.MassiveFacts E p K U ca cq)
    {T₀ : ℝ} (hT1 : 1 ≤ T₀) (j J : ℕ) (hj : j ≤ J) {M σ : ℝ} (hM : 1 ≤ M)
    (hσ1 : σ ≤ 1)
    (hx : ∀ j' ≤ J, E.corrLevel p T₀ j' ≤
      ENNReal.ofReal (M * 2 ^ (-(σ * j'))) * E.energyMax p T₀ J)
    (hDinc : ∀ j', 1 ≤ j' → E.meanEnergy (E.increment p T₀ j') ≤ E.corrLevel p T₀ j' / 8) :
    ∃ F, W9.OscDatum E p K cq (dyadicTime T₀ j) (M * 2 ^ (-(σ * j))) (E.energyMax p T₀ J)
        (if j = 0 then E.volt p T₀ else E.increment p T₀ j) F ∧
      ENNReal.ofReal (dyadicTime T₀ j) * E.meanSq F ≤
        ENNReal.ofReal (10 * (M * 2 ^ (-(σ * j)))) * E.energyMax p T₀ J := by
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have htj0 : ∀ j, 0 < dyadicTime T₀ j := fun j => by linarith [htj j]
  have hpos : ∀ᵐ x ∂E.law, ∀ y, 0 < E.mass x y := by
    filter_upwards [hE.isSpeedMass] with x hx y
    exact (contactArea_pos d n).trans_le (hx.area_le y)
  have hm0 : ∀ i : ℕ, 0 ≤ M * 2 ^ (-(σ * i)) := fun i =>
    mul_nonneg (by linarith) (by positivity)
  set N2 := E.energyMax p T₀ J with hN2
  cases j with
  | zero =>
    have h0 : dyadicTime T₀ 0 = T₀ := by simp [dyadicTime]
    have hm2 : M * 2 ^ (-(σ * ((0 : ℕ) : ℝ))) = M := by simp
    rw [h0, hm2, ite_eq_left rfl]
    have hsl0 : E.slopeEnergy p T₀ ≤ N2 := by
      have h := Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
        (Finset.mem_range.2 (Nat.succ_pos J))
      rwa [h0] at h
    obtain ⟨F, hF⟩ := W9.oscDatum_first hE hf hT1 hM hsl0
    refine ⟨F, hF, ?_⟩
    have hae : ∀ᵐ x ∂E.law, ∀ y, F x y = -(T₀⁻¹ * E.corr p T₀ x y) := by
      filter_upwards [hF.equation, hf.equation T₀ hT1, hpos] with x h1 h2 h3 y
      have h4 := (h1 y).symm.trans (h2 y)
      refine mul_left_cancel₀ (h3 y).ne' ?_
      rw [h4]
      ring
    have hsq : E.meanSq F = E.meanSq fun x y => -(T₀⁻¹ * E.corr p T₀ x y) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      simp only [hx]
    have hT0 : (0 : ℝ) ≤ T₀⁻¹ := inv_nonneg.2 (by linarith)
    have h5 : ENNReal.ofReal T₀ * ENNReal.ofReal (T₀⁻¹ ^ 2) = ENNReal.ofReal T₀⁻¹ := by
      rw [← ENNReal.ofReal_mul (by linarith)]
      congr 1
      have : T₀ ≠ 0 := by linarith
      field_simp
    rw [hsq, meanSq_smul hE (hf.meas T₀ hT1), ← mul_assoc, h5]
    refine le_trans (le_trans le_add_self hsl0) (le_mul_of_one_le_left' ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | succ j' =>
    rw [ite_eq_right (Nat.succ_ne_zero j')]
    set t := dyadicTime T₀ (j' + 1) with htdef
    set t' := dyadicTime T₀ j' with ht'def
    have hsucc : t = 2 * t' := by
      simp only [htdef, ht'def, dyadicTime, pow_succ]
      ring
    have ht1 : 1 ≤ t := hT1.trans (htj _)
    have ht'1 : 1 ≤ t' := hT1.trans (htj _)
    have ht0 : 0 < t := by linarith
    have ht'0 : 0 < t' := by linarith
    set m2 := M * 2 ^ (-(σ * ((j' + 1 : ℕ) : ℝ))) with hm2
    set m2' := M * 2 ^ (-(σ * (j' : ℝ))) with hm2'
    have hm2le : m2' ≤ 2 * m2 := by
      have h1 : (2 : ℝ) ^ (-(σ * j')) ≤ 2 * 2 ^ (-(σ * ((j' + 1 : ℕ) : ℝ))) := by
        conv_rhs => arg 1; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        linarith
      rw [hm2, hm2']
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (by ring)
    have hxa := hx (j' + 1) hj
    have hxb := hx j' (by omega)
    rw [← hm2] at hxa
    rw [← hm2'] at hxb
    obtain ⟨F, hF⟩ := W9.oscDatum_increment hK1 hE hf hT1 j' (hm0 (j' + 1)) (hm0 j') hm2le hxa
      hxb (hDinc _ (by omega))
    refine ⟨F, hF, ?_⟩
    have hae : ∀ᵐ x ∂E.law, ∀ y, F x y =
        -(t⁻¹ * E.corr p t x y - t'⁻¹ * E.corr p t' x y) := by
      filter_upwards [hF.equation, hf.equation t ht1, hf.equation t' ht'1, hpos,
        hE.isNetworkField] with x h1 h2 h3 h4 h5 y
      have hn : ∀ z, IsNetwork (E.field x z) := fun z => (h5.regular z).isNetwork
      have hvv : E.increment p T₀ (j' + 1) x = fun y => E.volt p t x y - E.volt p t' x y := by
        funext y
        simp only [WalkEnv.increment, WalkEnv.corr, htdef, ht'def]
        ring
      have h6 : (globalNet (E.field x)).op (E.increment p T₀ (j' + 1) x) y =
          (globalNet (E.field x)).op (E.volt p t x) y -
            (globalNet (E.field x)).op (E.volt p t' x) y := by
        rw [hvv]
        have h : ∀ z, E.field x z *ᵥ cellVolt (fun y => E.volt p t x y - E.volt p t' x y) z =
            E.field x z *ᵥ cellVolt (E.volt p t x) z -
              E.field x z *ᵥ cellVolt (E.volt p t' x) z := fun z => by
          rw [← mulVec_sub]
          rfl
        simp only [W3.op_globalNet hn, W3.glueSum_eq, h, Pi.sub_apply]
        ring
      have h7 := (h1 y).symm.trans (h6.trans (congrArg₂ (· - ·) (h2 y) (h3 y)))
      refine mul_left_cancel₀ (h4 y).ne' ?_
      rw [h7]
      ring
    have hfm : ∀ c : ℝ, 1 ≤ c → Measurable fun x =>
        ENNReal.ofReal (faceSum 0 fun y => E.mass x y * E.corr p c x y ^ 2) := fun c hc =>
      (W9.measurable_faceMass hE (hf.meas c hc) 0).ennreal_ofReal
    have hsq : E.meanSq F ≤ ENNReal.ofReal (2 * t⁻¹ ^ 2) * E.meanSq (E.corr p t) +
        ENNReal.ofReal (2 * t'⁻¹ ^ 2) * E.meanSq (E.corr p t') := by
      rw [WalkEnv.meanSq, WalkEnv.meanSq, WalkEnv.meanSq,
        ← lintegral_const_mul _ (hfm t ht1), ← lintegral_const_mul _ (hfm t' ht'1),
        ← lintegral_add_left ((hfm t ht1).const_mul _)]
      refine lintegral_mono_ae ?_
      filter_upwards [hae, W9.mass_nonneg_ae hE] with x hx hm
      have hn : ∀ c : Contact d n → ℝ, 0 ≤ faceSum 0 fun y => E.mass x y * c y ^ 2 :=
        fun c => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hn _))
          (mul_nonneg (by positivity) (hn _))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 : F x (0, c) ^ 2 ≤ 2 * t⁻¹ ^ 2 * E.corr p t x (0, c) ^ 2 +
          2 * t'⁻¹ ^ 2 * E.corr p t' x (0, c) ^ 2 := by
        rw [hx, neg_sq]
        nlinarith [sq_nonneg (t⁻¹ * E.corr p t x (0, c) + t'⁻¹ * E.corr p t' x (0, c))]
      exact (mul_le_mul_of_nonneg_left h1 (hm _)).trans_eq (by ring)
    have h1 : ENNReal.ofReal t * ENNReal.ofReal (2 * t⁻¹ ^ 2) =
        2 * ENNReal.ofReal t⁻¹ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul ht0.le,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      have := ht0.ne'
      field_simp
    have h2 : ENNReal.ofReal t * ENNReal.ofReal (2 * t'⁻¹ ^ 2) =
        4 * ENNReal.ofReal t'⁻¹ := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul ht0.le,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have := ht'0.ne'
      rw [hsucc]
      field_simp
      ring
    refine (mul_le_mul_right hsq _).trans ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2, mul_assoc, mul_assoc]
    change 2 * E.corrLevel p T₀ (j' + 1) + 4 * E.corrLevel p T₀ j' ≤ _
    refine (add_le_add (mul_le_mul_right hxa _) (mul_le_mul_right hxb _)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    refine mul_le_mul_left ?_ _
    have h3 := hm0 (j' + 1)
    have h4 := hm0 j'
    rw [← hm2] at h3
    rw [← hm2'] at h4
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- (8.3) applied to the increments: if the oscillation bound holds at the time `T_j` for the cells
of `Λ` and the radius `r`, then `v_j` is close to the mean of its cell `C_0` on the faces of the
cells of `Λ`. -/
theorem increment_osc (d : ℕ) (s : WalkConst) (ca cq : ℝ) (hd1 : 1 ≤ d) : ∃ co : ℝ, 0 ≤ co ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d),
      W9.MassiveFacts E p K U ca cq → ∀ T₀ : ℝ, 1 ≤ T₀ → U ≤ T₀ → ∀ (j J : ℕ), j ≤ J →
      ∀ M σ : ℝ, 1 ≤ M → 0 ≤ σ → σ ≤ 1 →
      (∀ j' ≤ J, E.corrLevel p T₀ j' ≤
        ENNReal.ofReal (M * 2 ^ (-(σ * j'))) * E.energyMax p T₀ J) →
      (∀ j', 1 ≤ j' → E.meanEnergy (E.increment p T₀ j') ≤ E.corrLevel p T₀ j' / 8) →
      ∀ (Λ : Set (Fin d → ℤ)) (C δ Mx r : ℝ), 0 ≤ C → 0 ≤ δ → max (cq + ca + 2) 5 ≤ Mx →
      1 ≤ r →
      (∀ (v f : Sample d S → Contact d n → ℝ) (p' : Vec d) (𝓔 : ℝ≥0∞),
        (∀ y, Measurable fun x => v x y) → (∀ y, Measurable fun x => f x y) →
        IsStationaryFun E.law (fun x y => v x y - vecDot p' y.point) → IsStationaryFun E.law f →
        (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * f x y) →
        E.meanEnergy v + ENNReal.ofReal (dyadicTime T₀ j) * E.meanSq f ≤ 𝓔 →
        lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
            ENNReal.ofReal (dyadicTime T₀ j) * lqNorm 2 (fun x => ENNReal.ofReal
              (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law ≤
          ENNReal.ofReal ((2 * K * dyadicTime T₀ j) ^ Mx) * 𝓔 →
        ∀ z ∈ Λ, ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y *
            (v x y - vecDot p' (intVec z) - areaMean (cellVolt (v x) 0)) ^ 2) ∂E.law ≤
          lossFactor K (dyadicTime T₀ j) C δ * ENNReal.ofReal (U * r ^ 2) * 𝓔) →
      ∃ b : Sample d S → ℝ, Measurable b ∧ MemLp b 2 E.law ∧
        ∀ z ∈ Λ, ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
            E.mass x y * (E.increment p T₀ j x y - b x) ^ 2) ∂E.law ≤
          ENNReal.ofReal ((2 * K) ^ (C + co) * dyadicTime T₀ j ^ δ *
            (U * r ^ 2 * (M * 2 ^ (-(σ * j))))) * E.energyMax p T₀ J := by
  obtain ⟨cm, hcm0, hcm⟩ := W9.lintegral_faceMass_le d s
  set c₃ : ℝ := max (cm + ca) 0 with hc₃
  have hc₃0 : 0 ≤ c₃ := le_max_right _ _
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨c₃ + (22 + 2 * d), by linarith, ?_⟩
  intro n S _ _ E K U hK hU hE p hf T₀ hT1 hUT j J hj M σ hM hσ0 hσ1 hx hDinc Λ C δ Mx r hC
    hδ0 hMx hr hso
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  obtain ⟨F, hF, hsrc⟩ := exists_datum hK hE hf hT1 j J hj hM hσ1 hx hDinc
  set t := dyadicTime T₀ j with htdef
  have ht1 : 1 ≤ t := hT1.trans (htj j)
  have hUt : U ≤ t := hUT.trans (htj j)
  have ht0 : 0 < t := by linarith
  set N2 := E.energyMax p T₀ J with hN2def
  have hsl0 : E.slopeEnergy p T₀ ≤ N2 := by
    have h := Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
      (Finset.mem_range.2 (Nat.succ_pos J))
    rwa [show dyadicTime T₀ 0 = T₀ by simp [dyadicTime]] at h
  have hp2 : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ ca * U) * N2 :=
    (hf.slope T₀ hT1).trans (mul_le_mul_right hsl0 _)
  have hp0 : 0 ≤ vecNormSq p := by
    rw [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  set m2 : ℝ := M * 2 ^ (-(σ * j)) with hm2
  have hMs : 0 ≤ m2 := mul_nonneg (by linarith) (by positivity)
  have htm : 1 ≤ t * m2 := by
    have h1 : (1 : ℝ) ≤ 2 ^ j * 2 ^ (-(σ * j)) := by
      rw [← Real.rpow_natCast 2 j, ← Real.rpow_add two_pos]
      refine Real.one_le_rpow one_le_two ?_
      have := mul_le_of_le_one_left (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hσ1
      linarith
    refine h1.trans ?_
    rw [htdef, dyadicTime, hm2]
    refine mul_le_mul (le_mul_of_one_le_right (by positivity) hT1)
      (le_mul_of_one_le_left (by positivity) hM) (by positivity) ?_
    exact mul_nonneg (by positivity) (by linarith)
  set v : Sample d S → Contact d n → ℝ :=
    if j = 0 then E.volt p T₀ else E.increment p T₀ j with hv
  set b : Sample d S → ℝ := fun x => areaMean (cellVolt (v x) 0) with hb
  have hvm : ∀ y, Measurable fun x => v x y := by
    intro y
    by_cases h : j = 0
    · simp only [hv, ite_eq_left h]
      exact hf.measurable_volt hT1 y
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp only [hv, ite_eq_right h]
      exact (hf.meas _ (hT1.trans (htj _)) y).sub (hf.meas _ (hT1.trans (htj _)) y)
  have hbm : Measurable b := by
    simp only [hb, areaMean, cellVolt]
    exact (Finset.measurable_sum _ fun c _ => (hvm _).const_smul (contactArea d n)).const_smul
      (2 * (d : ℝ))⁻¹
  have hbmem : MemLp b 2 E.law := by
    have := hE.isProbabilityMeasure
    have hvb : ∃ bound, ∀ᵐ x ∂E.law, ∀ a : Terminal d n, ‖cellVolt (v x) 0 a‖ ≤ bound := by
      by_cases h : j = 0
      · obtain ⟨c0, hc0⟩ := hf.bdd T₀ hT1
        refine ⟨c0 + ∑ a : Terminal d n, |vecDot p (glue 0 a).point|, ?_⟩
        filter_upwards [hc0] with x hx a
        have h1 : cellVolt (v x) 0 a =
            E.corr p T₀ x (glue 0 a) + vecDot p (glue 0 a).point := by
          simp only [hv, ite_eq_left h, cellVolt, WalkEnv.corr, sub_add_cancel]
        rw [h1, Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (hx _)
          (Finset.single_le_sum (f := fun a : Terminal d n => |vecDot p (glue 0 a).point|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        obtain ⟨c1, hc1⟩ := hf.bdd _ (hT1.trans (htj (j' + 1)))
        obtain ⟨c2, hc2⟩ := hf.bdd _ (hT1.trans (htj j'))
        refine ⟨c1 + c2, ?_⟩
        filter_upwards [hc1, hc2] with x h1 h2 a
        simp only [hv, ite_eq_right h, cellVolt, WalkEnv.increment, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (h1 _) (h2 _))
    obtain ⟨bound, hbound⟩ := hvb
    refine MemLp.of_bound hbm.aestronglyMeasurable bound ?_
    filter_upwards [hbound] with x hx
    exact norm_areaMean_le_of_le hd1 hx
  refine ⟨b, hbm, hbmem, fun z hz => ?_⟩
  set p' : Vec d := if j = 0 then p else 0 with hp'
  have hstat : IsStationaryFun E.law fun x y => v x y - vecDot p' y.point := by
    by_cases h : j = 0
    · simp only [hv, hp', ite_eq_left h]
      exact hf.stat T₀ hT1
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp only [hv, hp', ite_eq_right h]
      intro a
      filter_upwards [hf.stat _ (hT1.trans (htj (j' + 1))) a, hf.stat _ (hT1.trans (htj j')) a]
        with x h1 h2 y
      have h0 : ∀ w : Vec d, vecDot 0 w = 0 := fun w => by simp [vecDot]
      simp only [h0, sub_zero, WalkEnv.increment, h1 y, h2 y]
  set 𝓔 : ℝ≥0∞ := ENNReal.ofReal (11 * m2) * N2 with h𝓔
  have hen : E.meanEnergy v + ENNReal.ofReal t * E.meanSq F ≤ 𝓔 := by
    refine (add_le_add hF.energy hsrc).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add hMs (by positivity), h𝓔]
    congr 2
    ring
  have hmom : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
      ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
      ENNReal.ofReal ((2 * K * t) ^ Mx) * 𝓔 := by
    have ht1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.2 ht1
    have h1 : ∀ a c : ℝ≥0∞, a + ENNReal.ofReal t * c ≤ ENNReal.ofReal t * (a + c) := fun a c => by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left' ht1') le_rfl
    refine (h1 _ _).trans ((mul_le_mul_right hF.moment _).trans ?_)
    have h2 : N2 ≤ ENNReal.ofReal (t * m2) * N2 :=
      le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 htm)
    have h3 : ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * vecNormSq p) ≤
        ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * ((2 * K) ^ ca * U)) *
          (ENNReal.ofReal (t * m2) * N2) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (p := (2 * K) ^ cq * t ^ 2) (by positivity), mul_assoc]
      exact mul_le_mul_right (hp2.trans (mul_le_mul_right h2 _)) _
    refine (mul_le_mul_right (mul_le_mul_right h3 _) _).trans ?_
    have h4 : 4 * ((2 * K) ^ cq * t ^ 2 * ((2 * K) ^ ca * U)) * t * t ≤ (2 * K * t) ^ Mx := by
      have h5 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h6 : (2 * K) ^ (cq + ca + 2) ≤ (2 * K) ^ Mx :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left _ _).trans hMx)
      have h7 : t ^ (5 : ℕ) ≤ t ^ Mx := by
        rw [← Real.rpow_natCast t 5]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by exact_mod_cast (le_max_right _ _).trans hMx)
      calc 4 * ((2 * K) ^ cq * t ^ 2 * ((2 * K) ^ ca * U)) * t * t
          = (4 * (2 * K) ^ cq * (2 * K) ^ ca) * t ^ 4 * U := by ring
        _ ≤ ((2 * K) ^ (2 : ℝ) * (2 * K) ^ cq * (2 * K) ^ ca) * t ^ 4 * t := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) hUt hU0.le
              (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h5 (by positivity)) (by positivity)
        _ = (2 * K) ^ (cq + ca + 2) * t ^ (5 : ℕ) := by
            rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
            ring
        _ ≤ (2 * K) ^ Mx * t ^ Mx := mul_le_mul h6 h7 (by positivity) (by positivity)
        _ = (2 * K * t) ^ Mx := (Real.mul_rpow h2K0.le ht0.le).symm
    have h8 : ENNReal.ofReal (t * m2) * N2 ≤ ENNReal.ofReal t * 𝓔 := by
      rw [h𝓔, ← mul_assoc (ENNReal.ofReal t), ← ENNReal.ofReal_mul ht0.le]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h8 _) _) _).trans ?_
    set X : ℝ := (2 * K) ^ cq * t ^ 2 * ((2 * K) ^ ca * U) with hX
    have hX0 : 0 ≤ X := by positivity
    clear_value X
    have e : ENNReal.ofReal t * (4 * (ENNReal.ofReal X * (ENNReal.ofReal t * 𝓔))) =
        ENNReal.ofReal (4 * X * t * t) * 𝓔 := by
      rw [ENNReal.ofReal_mul (p := 4 * X * t) (mul_nonneg (mul_nonneg (by norm_num) hX0) ht0.le),
        ENNReal.ofReal_mul (p := 4 * X) (mul_nonneg (by norm_num) hX0),
        ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    rw [e]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h4) _
  have hmain := hso v F p' 𝓔 hvm hF.meas hstat hF.stat hF.equation hen hmom z hz
  set Y : ℝ := U * r ^ 2 * m2 with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hU0.le (sq_nonneg _)) hMs
  have htδ : 1 ≤ t ^ δ := Real.one_le_rpow ht1 hδ0
  set Q : ℝ := (2 * K) ^ C * t ^ δ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hC) htδ
  have hbig : lossFactor K t C δ * ENNReal.ofReal (U * r ^ 2) * 𝓔 =
      ENNReal.ofReal (11 * Q * Y) * N2 := by
    rw [lossFactor, ← hQ, h𝓔, ← ENNReal.ofReal_mul hQ0, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), hY]
    congr 2
    ring
  rw [hbig] at hmain
  have hfin : 22 * Q * Y + 2 * d * (2 * K) ^ c₃ * Y ≤
      (2 * K) ^ (C + (c₃ + (22 + 2 * d))) * t ^ δ * Y := by
    have e : (2 * K) ^ (C + (c₃ + (22 + 2 * d))) * t ^ δ * Y =
        (2 * K) ^ (22 + 2 * d : ℝ) * ((2 * K) ^ c₃ * Q) * Y := by
      rw [hQ, Real.rpow_add h2K0 C, Real.rpow_add h2K0 c₃]
      ring
    rw [e]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hY0
    have h1 : (22 + 2 * d : ℝ) ≤ (2 * K) ^ (22 + 2 * d : ℝ) :=
      W9.le_rpow_self_of_two_le h2K (by positivity)
    have h2 : 1 ≤ (2 * K) ^ c₃ := Real.one_le_rpow (by linarith) hc₃0
    have h3 : Q ≤ (2 * K) ^ c₃ * Q := le_mul_of_one_le_left hQ0 h2
    have h4 : (2 * K) ^ c₃ ≤ (2 * K) ^ c₃ * Q := le_mul_of_one_le_right (by positivity) hQ1
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * d)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    linear_combination h5 + 22 * h3
  by_cases h : j = 0
  · have hvv : v = E.volt p T₀ := by simp only [hv, ite_eq_left h]
    have hinc : E.increment p T₀ j = E.corr p T₀ := by rw [h]; rfl
    have hpp : p' = p := by simp only [hp', ite_eq_left h]
    have hm21 : 1 ≤ m2 := by
      rw [hm2, h]
      simpa using hM
    rw [hpp] at hmain
    have hsplit : ∀ᵐ x ∂E.law, ENNReal.ofReal
        (faceSum z fun y => E.mass x y * (E.corr p T₀ x y - b x) ^ 2) ≤
        2 * ENNReal.ofReal (faceSum z fun y =>
            E.mass x y * (v x y - vecDot p (intVec z) - b x) ^ 2) +
          ENNReal.ofReal (2 * d * vecNormSq p) * ENNReal.ofReal (faceSum z (E.mass x)) := by
      filter_upwards [W9.mass_nonneg_ae hE] with x hm
      have hs : 0 ≤ faceSum z fun y => E.mass x y * (v x y - vecDot p (intVec z) - b x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
      have hs' : 0 ≤ faceSum z (E.mass x) := Finset.sum_nonneg fun _ _ => hm _
      have hA : (0 : ℝ) ≤ 2 * d * vecNormSq p := mul_nonneg (by positivity) hp0
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_add (mul_nonneg zero_le_two hs) (mul_nonneg hA hs')]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      set w : ℝ := vecDot p (Contact.point ((0, c) : Contact d n)) with hw
      have hw2 : w ^ 2 ≤ d * vecNormSq p := by
        have := W9.sq_vecDot_point_le p (z := 0) (l := 0) (by simp [latticeSize]) c
        simpa [hw] using this
      have hpt : vecDot p (Contact.point ((z, c) : Contact d n)) = vecDot p (intVec z) + w := by
        have e : Contact.point ((z, c) : Contact d n) =
            intVec z + Contact.point ((0, c) : Contact d n) := by
          funext i
          simp [Contact.point, intVec]
        rw [e, hw]
        simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hcorr : E.corr p T₀ x (z, c) - b x =
          (v x (z, c) - vecDot p (intVec z) - b x) - w := by
        simp only [WalkEnv.corr, hvv, hpt]
        ring
      rw [hcorr]
      set a : ℝ := v x (z, c) - vecDot p (intVec z) - b x with ha
      have h1 : (a - w) ^ 2 ≤ 2 * a ^ 2 + 2 * (d * vecNormSq p) := by
        nlinarith [sq_nonneg (a + w)]
      exact (mul_le_mul_of_nonneg_left h1 (hm _)).trans_eq (by ring)
    rw [hinc]
    refine (lintegral_mono_ae hsplit).trans ?_
    have hmm : Measurable fun x => ENNReal.ofReal (faceSum z (E.mass x)) :=
      (Finset.measurable_sum _ fun _ _ => hE.measurable_mass _).ennreal_ofReal
    have hvmz : Measurable fun x => ENNReal.ofReal (faceSum z fun y =>
        E.mass x y * (v x y - vecDot p (intVec z) - b x) ^ 2) :=
      (Finset.measurable_sum _ fun _ _ => (hE.measurable_mass _).mul
        ((((hvm _).sub_const _).sub hbm).pow_const 2)).ennreal_ofReal
    rw [lintegral_add_left (hvmz.const_mul _), lintegral_const_mul _ hvmz,
      lintegral_const_mul _ hmm]
    have h1 : ENNReal.ofReal (2 * d * vecNormSq p) * ENNReal.ofReal ((2 * K) ^ cm) ≤
        ENNReal.ofReal (2 * d * (2 * K) ^ c₃ * Y) * N2 := by
      have hA : (0 : ℝ) ≤ 2 * d * (2 * K) ^ cm := by positivity
      have e : 2 * d * vecNormSq p * (2 * K) ^ cm = 2 * d * (2 * K) ^ cm * vecNormSq p := by ring
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hp0), e, ENNReal.ofReal_mul hA]
      refine (mul_le_mul_right hp2 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h2 : (2 * K) ^ (cm + ca) ≤ (2 * K) ^ c₃ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      have h3 : U ≤ Y := by
        rw [hY, mul_assoc]
        exact le_mul_of_one_le_right hU0.le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hm21)
      calc 2 * d * (2 * K) ^ cm * ((2 * K) ^ ca * U) = 2 * d * (2 * K) ^ (cm + ca) * U := by
            rw [Real.rpow_add h2K0]
            ring
        _ ≤ 2 * d * (2 * K) ^ c₃ * Y :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 hU0.le (by positivity)
    refine (add_le_add (mul_le_mul_right hmain _)
      ((mul_le_mul_right (hcm n S E K U hK hE z) _).trans h1)).trans ?_
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two (by positivity))
        (mul_nonneg (by positivity) hY0)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linear_combination hfin)) _
  · have hinc : E.increment p T₀ j = v := by simp only [hv, ite_eq_right h]
    have hpp : p' = 0 := by simp only [hp', ite_eq_right h]
    have h0 : ∀ w : Vec d, vecDot 0 w = 0 := fun w => by simp [vecDot]
    rw [hpp] at hmain
    simp only [h0, sub_zero] at hmain
    rw [hinc]
    refine hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h1 : 11 * Q * Y ≤ 22 * Q * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hQ0) hY0
    have h2 : (0 : ℝ) ≤ 2 * d * (2 * K) ^ c₃ * Y := mul_nonneg (by positivity) hY0
    linarith

end HDHC.K13
