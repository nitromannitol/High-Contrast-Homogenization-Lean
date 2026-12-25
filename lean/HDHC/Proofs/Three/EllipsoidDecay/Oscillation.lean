module

public import HDHC.Proofs.Walk.IterationChoice.Data
public import HDHC.Proofs.Walk.IterationChoice.Facts
public import HDHC.Proofs.Walk.AdjointObservation.Points
public import HDHC.Defs.SanityLinear
public import HDHC.Defs.Compact.Minimum

/-!
# The oscillation of the increments on an ellipsoid

Helpers for `EllipsoidDecay.Stmt`: the bound of `StationaryOscillation` for one environment
(`OscBound`) gives the hypothesis (OSC) of the iteration for every average weight on the cells of an
ellipsoid.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllDecay

open W9

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The conclusion of `StationaryOscillation` on the faces, for one environment: `R` is the radius
`S_U`, `A` the matrix `A_U`, `c` the constant of the loss `δ` and `M` the exponent of the range. -/
@[expose] def OscBound (E : WalkEnv d n S) (K U R : ℝ) (A : Mat d) (c δ M : ℝ) : Prop :=
  ∀ t : ℝ, U ≤ t → U * R ^ 2 ≤ t →
    ∀ (v f : Sample d S → Contact d n → ℝ) (p : Vec d) (𝓔 : ℝ≥0∞),
      (∀ y, Measurable fun x => v x y) → (∀ y, Measurable fun x => f x y) →
      IsStationaryFun E.law (fun x y => v x y - vecDot p y.point) → IsStationaryFun E.law f →
      (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * f x y) →
      E.meanEnergy v + ENNReal.ofReal t * E.meanSq f ≤ 𝓔 →
      lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
          ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
            (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K * t) ^ M) * 𝓔 →
      ∀ r : ℝ, R ≤ r → r ≤ (2 * K * t) ^ M →
      ∀ z : Fin d → ℤ, intVec z ∈ ellipsoid 0 (r • A) →
        ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y *
            (v x y - vecDot p (intVec z) - areaMean (cellVolt (v x) 0)) ^ 2) ∂E.law ≤
          lossFactor K t c δ * ENNReal.ofReal (U * r ^ 2) * 𝓔

/-- The mean of `Σ_z π_z f_z` for an average weight `π`. -/
theorem lintegral_tsum_weight_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {π : (Fin d → ℤ) → ℝ} (hπ : IsAverageWeight π)
    (f : (Fin d → ℤ) → X → ℝ) (hf : ∀ z, Measurable (f z)) {B : ℝ≥0∞}
    (h : ∀ z, π z ≠ 0 → ∫⁻ x, ENNReal.ofReal (f z x) ∂μ ≤ B) :
    ∫⁻ x, ∑' z, ENNReal.ofReal (π z * f z x) ∂μ ≤ B := by
  have h1 : ∀ x, ∑' z, ENNReal.ofReal (π z * f z x) =
      ∑ z ∈ hπ.finite.toFinset, ENNReal.ofReal (π z) * ENNReal.ofReal (f z x) := by
    intro x
    rw [tsum_eq_sum (s := hπ.finite.toFinset) fun z hz => by
      have h0 : π z = 0 := by
        by_contra h0
        exact hz (hπ.finite.mem_toFinset.2 h0)
      simp [h0]]
    exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_mul (hπ.nonneg z)
  have h2 : ∑ z ∈ hπ.finite.toFinset, ENNReal.ofReal (π z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hπ.nonneg z, ← ENNReal.ofReal_one]
    congr 1
    rw [← hπ.sum]
    refine (tsum_eq_sum fun z hz => ?_).symm
    by_contra h0
    exact hz (hπ.finite.mem_toFinset.2 h0)
  simp only [h1]
  rw [lintegral_finsetSum _ fun z _ => ((hf z).ennreal_ofReal.const_mul _)]
  refine (Finset.sum_le_sum fun z hz => ?_).trans_eq (show
    ∑ z ∈ hπ.finite.toFinset, ENNReal.ofReal (π z) * B = B by
    rw [← Finset.sum_mul, h2, one_mul])
  rw [lintegral_const_mul _ (hf z).ennreal_ofReal]
  exact mul_le_mul_right (h z (hπ.finite.mem_toFinset.1 hz)) _

/-- `|p · (y - z)|² ≤ d |p|²` for `y ∈ P_z`. -/
theorem sq_vecDot_sub_le (p : Vec d) (z : Fin d → ℤ) (c : FacePlace d n) :
    (vecDot p (Contact.point ((z, c) : Contact d n)) - vecDot p (intVec z)) ^ 2 ≤
      d * vecNormSq p := by
  set a : Terminal d n := ⟨c.1, true, c.2⟩ with ha
  have h1 : vecDot p (Contact.point ((z, c) : Contact d n)) - vecDot p (intVec z) =
      ∑ i, p i * a.point i := by
    simp only [vecDot, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Contact.point, Pi.add_apply, ← ha]
    ring
  have h2 : ∑ i, a.point i ^ 2 ≤ (d : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp)
    have h3 := AdjointObservation.abs_point_le a i
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h3.trans (by norm_num))
  have h4 : vecNormSq p = ∑ i, p i ^ 2 := by
    simp only [vecNormSq, vecDot, sq]
  rw [h1, h4, mul_comm]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun i _ => sq_nonneg _))

variable {E : WalkEnv d n S} {p : Vec d} {s : WalkConst} {K U ca cq : ℝ}

/-- From `u - p · z - b` to the corrector `φ = u - p · x` minus `b` on a face. -/
theorem lintegral_corr_face_le (hE : E.IsEnvironment s K U) {t : ℝ}
    (hvm : ∀ y, Measurable fun x => E.volt p t x y) {b : Sample d S → ℝ} (hb : Measurable b)
    (z : Fin d → ℤ) :
    ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y * (E.corr p t x y - b x) ^ 2) ∂E.law ≤
      2 * ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
          E.mass x y * (E.volt p t x y - vecDot p (intVec z) - b x) ^ 2) ∂E.law +
        ENNReal.ofReal (2 * d * vecNormSq p) *
          ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ∂E.law := by
  have hp0 : 0 ≤ vecNormSq p := vecNormSq_nonneg p
  have hA0 : (0 : ℝ) ≤ 2 * d * vecNormSq p := mul_nonneg (by positivity) hp0
  have hfm : Measurable fun x => ENNReal.ofReal (faceSum z (E.mass x)) :=
    (Finset.measurable_sum _ fun _ _ => hE.measurable_mass _).ennreal_ofReal
  have hgm : Measurable fun x => ENNReal.ofReal (faceSum z fun y =>
      E.mass x y * (E.volt p t x y - vecDot p (intVec z) - b x) ^ 2) :=
    (Finset.measurable_sum _ fun _ _ => (hE.measurable_mass _).mul
      ((((hvm _).sub_const _).sub hb).pow_const 2)).ennreal_ofReal
  have hpt : ∀ᵐ x ∂E.law,
      ENNReal.ofReal (faceSum z fun y => E.mass x y * (E.corr p t x y - b x) ^ 2) ≤
        2 * ENNReal.ofReal (faceSum z fun y =>
            E.mass x y * (E.volt p t x y - vecDot p (intVec z) - b x) ^ 2) +
          ENNReal.ofReal (2 * d * vecNormSq p) * ENNReal.ofReal (faceSum z (E.mass x)) := by
    filter_upwards [hE.isSpeedMass] with x hx
    have hm : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hx.area_le y)
    have h1 : 0 ≤ faceSum z fun y =>
        E.mass x y * (E.volt p t x y - vecDot p (intVec z) - b x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
    have h2 : 0 ≤ faceSum z (E.mass x) := Finset.sum_nonneg fun _ _ => hm _
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hA0,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two h1) (mul_nonneg hA0 h2)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h3 := sq_vecDot_sub_le p z c
    set α := E.volt p t x (z, c) - vecDot p (intVec z) - b x with hα
    set β := vecDot p (Contact.point ((z, c) : Contact d n)) - vecDot p (intVec z) with hβ
    have h4 : E.corr p t x (z, c) - b x = α - β := by
      simp only [WalkEnv.corr, hα, hβ]
      ring
    have h5 : (α - β) ^ 2 ≤ 2 * α ^ 2 + 2 * d * vecNormSq p := by
      have h6 := sq_nonneg (α + β)
      nlinarith
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h5 (hm _)).trans_eq ?_
    ring
  refine (lintegral_mono_ae hpt).trans_eq ?_
  rw [lintegral_add_left (hgm.const_mul 2), lintegral_const_mul _ hgm,
    lintegral_const_mul _ hfm]

/-- The source of a datum is `q` times smaller if its function is `-(a - b)` with small means. -/
private theorem meanSq_le_of_eq (hE : E.IsEnvironment s K U)
    {v F G : Sample d S → Contact d n → ℝ}
    (hF : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * F x y)
    (hG : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * G x y) :
    E.meanSq F = E.meanSq G := by
  refine lintegral_congr_ae ?_
  filter_upwards [hF, hG, hE.isSpeedMass] with x h1 h2 h3
  have h4 : ∀ y, F x y = G x y := fun y => by
    have h5 : E.mass x y ≠ 0 := ((contactArea_pos d n).trans_le (h3.area_le y)).ne'
    exact mul_left_cancel₀ h5 ((h1 y).symm.trans (h2 y))
  simp only [h4]

/-- The data of (OSC) for `v_j`, with the energy `𝓔 = 11 m N²`. -/
theorem exists_datum (hK : 1 ≤ K) (hE : E.IsEnvironment s K U)
    (hf : MassiveFacts E p K U ca cq) {T₀ : ℝ} (hT1 : 1 ≤ T₀) (j J : ℕ) (hj : j ≤ J)
    {M σ : ℝ} (hM : 1 ≤ M) (hσ1 : σ ≤ 1)
    (hx : ∀ j' ≤ J, E.corrLevel p T₀ j' ≤
      ENNReal.ofReal (M * 2 ^ (-(σ * j'))) * E.energyMax p T₀ J)
    (hDinc : ∀ j', 1 ≤ j' → E.meanEnergy (E.increment p T₀ j') ≤ E.corrLevel p T₀ j' / 8) :
    ∃ (v F : Sample d S → Contact d n → ℝ) (q : Vec d),
      (∀ y, Measurable fun x => v x y) ∧ (∀ y, Measurable fun x => F x y) ∧
      IsStationaryFun E.law (fun x y => v x y - vecDot q y.point) ∧ IsStationaryFun E.law F ∧
      (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * F x y) ∧
      E.meanEnergy v + ENNReal.ofReal (dyadicTime T₀ j) * E.meanSq F ≤
        ENNReal.ofReal (11 * (M * 2 ^ (-(σ * j)))) * E.energyMax p T₀ J ∧
      lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
          lqNorm 2 (fun x => ENNReal.ofReal
            (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
        4 * ENNReal.ofReal ((2 * K) ^ cq * dyadicTime T₀ j ^ 2 * vecNormSq p) ∧
      (j = 0 → v = E.volt p T₀ ∧ q = p) ∧ (j ≠ 0 → v = E.increment p T₀ j ∧ q = 0) := by
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have htj0 : ∀ j, 0 < dyadicTime T₀ j := fun j => by linarith [htj j]
  have hsl : ∀ j' ≤ J, E.slopeEnergy p (dyadicTime T₀ j') ≤ E.energyMax p T₀ J := fun j' hj' =>
    Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj'))
  set N2 := E.energyMax p T₀ J with hN2
  set m2 : ℝ := M * 2 ^ (-(σ * j)) with hm2
  have hMs : 0 ≤ m2 := mul_nonneg (by linarith) (by positivity)
  cases j with
  | zero =>
    have h0 : dyadicTime T₀ 0 = T₀ := by simp [dyadicTime]
    have hm21 : 1 ≤ m2 := by simpa [hm2] using hM
    have hsl0 : E.slopeEnergy p T₀ ≤ N2 := h0 ▸ hsl 0 (Nat.zero_le _)
    obtain ⟨F, hF⟩ := oscDatum_first hE hf hT1 hm21 hsl0
    refine ⟨E.volt p T₀, F, p, hf.measurable_volt hT1, hF.meas, hf.stat T₀ hT1, hF.stat,
      hF.equation, ?_, ?_, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
    swap
    · rw [h0]
      exact hF.moment
    · have hT0 : 0 < T₀ := by linarith
      have hsrc : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (E.volt p T₀ x) y =
          E.mass x y * (-(T₀⁻¹ * E.corr p T₀ x y)) := by
        filter_upwards [hf.equation T₀ hT1] with x hx y
        rw [hx y]
        ring
      have h1 : E.meanSq F = ENNReal.ofReal (T₀⁻¹ ^ 2) * E.meanSq (E.corr p T₀) := by
        rw [meanSq_le_of_eq hE hF.equation hsrc, WalkEnv.meanSq, WalkEnv.meanSq,
          ← lintegral_const_mul _ (measurable_faceMass hE (hf.meas T₀ hT1) 0).ennreal_ofReal]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        simp only [faceSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ENNReal.ofReal T₀ * E.meanSq F =
          ENNReal.ofReal T₀⁻¹ * E.meanSq (E.corr p T₀) := by
        rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hT0.le]
        congr 2
        field_simp
      have h3 : E.meanEnergy (E.volt p T₀) + ENNReal.ofReal T₀⁻¹ * E.meanSq (E.corr p T₀) ≤
          N2 := hsl0
      rw [h0, h2]
      refine h3.trans (le_mul_of_one_le_left' ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  | succ j' =>
    have hsucc : dyadicTime T₀ (j' + 1) = 2 * dyadicTime T₀ j' := by
      simp only [dyadicTime, pow_succ]
      ring
    have hm2' : M * 2 ^ (-(σ * j')) ≤ 2 * m2 := by
      have h1 : (2 : ℝ) ^ (-(σ * j')) ≤ 2 * 2 ^ (-(σ * (j' + 1 : ℕ))) := by
        conv_rhs => arg 1; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        linarith
      rw [hm2]
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (by ring)
    have hxa := hx (j' + 1) hj
    have hxb := hx j' (by omega)
    have hm2'0 : 0 ≤ M * 2 ^ (-(σ * j')) := mul_nonneg (by linarith) (by positivity)
    obtain ⟨F, hF⟩ := oscDatum_increment hK hE hf hT1 j' hMs hm2'0 hm2' hxa hxb
      (hDinc _ (by omega))
    set t := dyadicTime T₀ (j' + 1) with ht
    set t' := dyadicTime T₀ j' with ht'
    have ht1 : 1 ≤ t := hT1.trans (htj _)
    have ht'1 : 1 ≤ t' := hT1.trans (htj _)
    have ht0 : 0 < t := by linarith
    have ht'0 : 0 < t' := by linarith
    have hvm : ∀ y, Measurable fun x => E.increment p T₀ (j' + 1) x y := fun y =>
      (hf.meas _ ht1 y).sub (hf.meas _ ht'1 y)
    have hstat : IsStationaryFun E.law
        (fun x y => E.increment p T₀ (j' + 1) x y - vecDot (0 : Vec d) y.point) := by
      intro a
      filter_upwards [hf.stat t ht1 a, hf.stat t' ht'1 a] with x h1 h2 y
      simp only [WalkEnv.increment, ← ht, ← ht', h1 y, h2 y, vecDot, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero]
    refine ⟨E.increment p T₀ (j' + 1), F, 0, hvm, hF.meas, hstat, hF.stat, hF.equation, ?_,
      hF.moment, fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨rfl, rfl⟩⟩
    have hsrc : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (E.increment p T₀ (j' + 1) x) y =
        E.mass x y * (-(t⁻¹ * E.corr p t x y - t'⁻¹ * E.corr p t' x y)) := by
      filter_upwards [hf.equation t ht1, hf.equation t' ht'1, hE.isNetworkField] with x h1 h2 h3 y
      have hn : ∀ z, IsNetwork (E.field x z) := fun z => (h3.regular z).isNetwork
      have hv : E.increment p T₀ (j' + 1) x = fun y => E.volt p t x y - E.volt p t' x y := by
        funext y
        simp only [WalkEnv.increment, WalkEnv.corr, ← ht, ← ht']
        ring
      have hop : (globalNet (E.field x)).op (fun y => E.volt p t x y - E.volt p t' x y) y =
          (globalNet (E.field x)).op (E.volt p t x) y -
            (globalNet (E.field x)).op (E.volt p t' x) y := by
        have h : ∀ z, E.field x z *ᵥ cellVolt (fun y => E.volt p t x y - E.volt p t' x y) z =
            E.field x z *ᵥ cellVolt (E.volt p t x) z -
              E.field x z *ᵥ cellVolt (E.volt p t' x) z := fun z => by
          rw [← mulVec_sub]
          rfl
        simp only [W3.op_globalNet hn, W3.glueSum_eq, h, Pi.sub_apply]
        ring
      rw [hv, hop, h1 y, h2 y]
      ring
    have hmF : E.meanSq F ≤ ENNReal.ofReal (2 * t⁻¹ ^ 2) * E.meanSq (E.corr p t) +
        ENNReal.ofReal (2 * t'⁻¹ ^ 2) * E.meanSq (E.corr p t') := by
      have hg := (measurable_faceMass hE (hf.meas t ht1) 0).ennreal_ofReal
      have hg' := (measurable_faceMass hE (hf.meas t' ht'1) 0).ennreal_ofReal
      rw [meanSq_le_of_eq hE hF.equation hsrc, WalkEnv.meanSq, WalkEnv.meanSq, WalkEnv.meanSq,
        ← lintegral_const_mul _ hg, ← lintegral_const_mul _ hg',
        ← lintegral_add_left (hg.const_mul _)]
      refine lintegral_mono_ae ?_
      filter_upwards [mass_nonneg_ae hE] with x hm
      have hn : ∀ c : Contact d n → ℝ, 0 ≤ faceSum 0 fun y => E.mass x y * c y ^ 2 :=
        fun c => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hn _))
          (mul_nonneg (by positivity) (hn _))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 : (-(t⁻¹ * E.corr p t x (0, c) - t'⁻¹ * E.corr p t' x (0, c))) ^ 2 ≤
          2 * t⁻¹ ^ 2 * E.corr p t x (0, c) ^ 2 +
            2 * t'⁻¹ ^ 2 * E.corr p t' x (0, c) ^ 2 := by
        nlinarith [sq_nonneg (t⁻¹ * E.corr p t x (0, c) + t'⁻¹ * E.corr p t' x (0, c))]
      refine (mul_le_mul_of_nonneg_left h1 (hm _)).trans_eq ?_
      ring
    have h1 : ENNReal.ofReal t * E.meanSq F ≤
        2 * E.corrLevel p T₀ (j' + 1) + 4 * E.corrLevel p T₀ j' := by
      refine (mul_le_mul_right hmF _).trans_eq ?_
      have e1 : t * (2 * t⁻¹ ^ 2) = 2 * t⁻¹ := by field_simp
      have e2 : t * (2 * t'⁻¹ ^ 2) = 4 * t'⁻¹ := by
        rw [hsucc]
        field_simp
        ring
      rw [WalkEnv.corrLevel, WalkEnv.corrLevel, ← ht, ← ht', mul_add, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul ht0.le, e1, e2,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_four, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_ofNat, mul_assoc, mul_assoc]
    have h2 : E.meanEnergy (E.increment p T₀ (j' + 1)) ≤ ENNReal.ofReal m2 * N2 :=
      hF.energy
    have h3 : E.corrLevel p T₀ j' ≤ 2 * (ENNReal.ofReal m2 * N2) := by
      refine hxb.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hm2'
    refine (add_le_add h2 (h1.trans (add_le_add (mul_le_mul_right hxa _)
      (mul_le_mul_right h3 _)))).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 11), ENNReal.ofReal_ofNat]
    ring

/-- (OSC) for the increment `v_j` and an average weight on the cells of the ellipsoid of
`l A`. -/
theorem spread_le_of_oscBound (d : ℕ) (s : WalkConst) (ca cq : ℝ) (hd1 : 1 ≤ d) :
    ∃ cm : ℝ, 0 ≤ cm ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d), MassiveFacts E p K U ca cq →
      ∀ (R : ℝ) (A : Mat d) (c δ M₀ : ℝ), 0 ≤ c → 0 < δ → 5 ≤ M₀ → cq + ca + 8 ≤ M₀ →
      OscBound E K U R A c δ M₀ → ∀ T₀ : ℝ, 1 ≤ T₀ → U ≤ T₀ → U * R ^ 2 ≤ T₀ →
      ∀ (j J : ℕ), j ≤ J → ∀ M σ : ℝ, 1 ≤ M → 0 ≤ σ → σ ≤ 1 →
      (∀ j' ≤ J, E.corrLevel p T₀ j' ≤
        ENNReal.ofReal (M * 2 ^ (-(σ * j'))) * E.energyMax p T₀ J) →
      (∀ j', 1 ≤ j' → E.meanEnergy (E.increment p T₀ j') ≤ E.corrLevel p T₀ j' / 8) →
      ∀ l : ℝ, 1 ≤ l → R ≤ l → l ≤ dyadicTime T₀ j →
      ∀ π : (Fin d → ℤ) → ℝ, IsAverageWeight π →
      (∀ z, π z ≠ 0 → intVec z ∈ ellipsoid 0 (l • A)) →
        ∃ b : Sample d S → ℝ, Measurable b ∧ MemLp b 2 E.law ∧
          E.spread p T₀ π j b ≤
            ENNReal.ofReal (M * ((2 * K) ^ (c + cm + ca + (8 + 4 * d)) * dyadicTime T₀ j ^ δ *
              (U * l ^ 2 * 2 ^ (-(σ * j)) / dyadicTime T₀ j))) * E.energyMax p T₀ J := by
  obtain ⟨cm₀, hcm0, hcm⟩ := lintegral_faceMass_le d s
  set cm : ℝ := cm₀ + max (-ca) 0 with hcm'
  refine ⟨cm, add_nonneg hcm0 (le_max_right _ _), ?_⟩
  intro n S _ _ E K U hK hU hE p hf R A c δ M₀ hc0 hδ0 hM5 hM0 hosc T₀ hT1 hUT hRT j J hj M σ hM
    hσ0 hσ1 hx hDinc l hl1 hRl hlT π hπ hsupp
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  set t := dyadicTime T₀ j with htdef
  have ht1 : 1 ≤ t := hT1.trans (htj j)
  have hUt : U ≤ t := hUT.trans (htj j)
  have ht0 : 0 < t := by linarith
  set N2 := E.energyMax p T₀ J with hN2def
  have hsl0 : E.slopeEnergy p T₀ ≤ N2 := by
    have h : E.slopeEnergy p (dyadicTime T₀ 0) ≤ N2 :=
      Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
        (Finset.mem_range.2 (Nat.succ_pos _))
    rwa [show dyadicTime T₀ 0 = T₀ by simp [dyadicTime]] at h
  have hp2 : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ ca * U) * N2 :=
    (hf.slope T₀ hT1).trans (mul_le_mul_right hsl0 _)
  have hp0 : 0 ≤ vecNormSq p := vecNormSq_nonneg p
  set m2 : ℝ := M * 2 ^ (-(σ * j)) with hm2
  have hMs : 0 ≤ m2 := mul_nonneg (by linarith) (by positivity)
  have hm21 : t⁻¹ ≤ m2 := by
    have h1 : t⁻¹ ≤ (2 ^ j : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      rw [htdef, dyadicTime]
      exact le_mul_of_one_le_right (by positivity) hT1
    have h2 : (2 ^ j : ℝ)⁻¹ ≤ 2 ^ (-(σ * j)) := by
      rw [← Real.rpow_natCast 2 j, ← Real.rpow_neg zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _) hσ1))
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) hM))
  obtain ⟨v, F, q, hvm, hFm, hvs, hFs, heq, hD, hlq, hj0, hj1⟩ :=
    exists_datum hK hE hf hT1 j J hj hM hσ1 hx hDinc
  rw [← htdef, ← hm2, ← hN2def] at hD
  rw [← htdef] at hlq
  set b : Sample d S → ℝ := fun x => areaMean (cellVolt (v x) 0) with hb
  have hbm : Measurable b := by
    simp only [hb, areaMean, cellVolt]
    exact (Finset.measurable_sum _ fun c _ => (hvm _).const_smul (contactArea d n)).const_smul
      (2 * (d : ℝ))⁻¹
  have hvb : ∃ bound, ∀ᵐ x ∂E.law, ∀ a : Terminal d n, ‖cellVolt (v x) 0 a‖ ≤ bound := by
    by_cases h : j = 0
    · obtain ⟨c0, hc0⟩ := hf.bdd T₀ hT1
      refine ⟨c0 + ∑ a : Terminal d n, |vecDot p (glue 0 a).point|, ?_⟩
      filter_upwards [hc0] with x hx a
      have h1 : cellVolt (v x) 0 a =
          E.corr p T₀ x (glue 0 a) + vecDot p (glue 0 a).point := by
        rw [(hj0 h).1]
        simp only [cellVolt, WalkEnv.corr, sub_add_cancel]
      rw [h1, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hx _)
        (Finset.single_le_sum (f := fun a : Terminal d n => |vecDot p (glue 0 a).point|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨c1, hc1⟩ := hf.bdd _ (hT1.trans (htj (j' + 1)))
      obtain ⟨c2, hc2⟩ := hf.bdd _ (hT1.trans (htj j'))
      refine ⟨c1 + c2, ?_⟩
      filter_upwards [hc1, hc2] with x h1 h2 a
      rw [(hj1 h).1]
      simp only [cellVolt, WalkEnv.increment, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (h1 _) (h2 _))
  have hbmem : MemLp b 2 E.law := by
    have := hE.isProbabilityMeasure
    obtain ⟨bound, hbound⟩ := hvb
    refine MemLp.of_bound hbm.aestronglyMeasurable bound ?_
    filter_upwards [hbound] with x hx
    exact norm_areaMean_le_of_le hd1 hx
  refine ⟨b, hbm, hbmem, ?_⟩
  -- the hypothesis on the moments
  have hbig : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
      ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K * t) ^ M₀) * (ENNReal.ofReal (11 * m2) * N2) := by
    have h1 : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
        ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
          (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
        ENNReal.ofReal t * (4 * ENNReal.ofReal ((2 * K) ^ cq * t ^ 2 * vecNormSq p)) := by
      refine le_trans ?_ (mul_le_mul_right hlq _)
      rw [mul_add]
      refine add_le_add (le_mul_of_one_le_left' ?_) le_rfl
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ht1
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (p := (2 * K) ^ cq * t ^ 2) (by positivity)]
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hp2 _) _) _).trans ?_
    rw [← ENNReal.ofReal_ofNat 4]
    simp only [← mul_assoc]
    rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 : (4 : ℝ) ≤ (2 * K) ^ (8 : ℝ) :=
      le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) h2K (by norm_num : (0 : ℝ) ≤ 8))
    have h6 : (2 * K) ^ (8 : ℝ) * (2 * K) ^ cq * (2 * K) ^ ca ≤ (2 * K) ^ M₀ := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
    have h7 : t ^ (5 : ℕ) ≤ t ^ M₀ := by
      rw [← Real.rpow_natCast t 5]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by exact_mod_cast hM5)
    have h8 : t * t ^ 2 * U ≤ t ^ (4 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hUt (show 0 ≤ t * t ^ 2 by positivity)
      linear_combination this
    have h9 : t ^ (4 : ℕ) ≤ t ^ (5 : ℕ) * m2 := by
      have h10 : 1 ≤ t * m2 := by
        have := mul_le_mul_of_nonneg_left hm21 ht0.le
        rwa [mul_inv_cancel₀ ht0.ne'] at this
      have := mul_le_mul_of_nonneg_left h10 (show 0 ≤ t ^ 4 by positivity)
      linear_combination this
    have h11 : 0 ≤ (2 * K) ^ cq * (2 * K) ^ ca := by positivity
    calc t * 4 * ((2 * K) ^ cq * t ^ 2) * ((2 * K) ^ ca * U)
        = (4 * ((2 * K) ^ cq * (2 * K) ^ ca)) * (t * t ^ 2 * U) := by ring
      _ ≤ ((2 * K) ^ (8 : ℝ) * ((2 * K) ^ cq * (2 * K) ^ ca)) * (t ^ (5 : ℕ) * m2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h4 h11) (h8.trans h9)
            (by positivity) (by positivity)
      _ = ((2 * K) ^ (8 : ℝ) * (2 * K) ^ cq * (2 * K) ^ ca) * t ^ (5 : ℕ) * m2 := by ring
      _ ≤ (2 * K) ^ M₀ * t ^ M₀ * m2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h6 h7 (by positivity) (by positivity)) hMs
      _ ≤ (2 * K * t) ^ M₀ * (11 * m2) := by
          rw [Real.mul_rpow h2K0.le ht0.le]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRt : U * R ^ 2 ≤ t := hRT.trans (htj j)
  have hlM : l ≤ (2 * K * t) ^ M₀ := by
    refine hlT.trans ?_
    have h1 : t ≤ 2 * K * t := le_mul_of_one_le_left ht0.le h2K1
    refine h1.trans ?_
    conv_lhs => rw [← Real.rpow_one (2 * K * t)]
    exact Real.rpow_le_rpow_of_exponent_le (ht1.trans h1) (by linarith)
  have hcell := hosc t hUt hRt v F q _ hvm hFm hvs hFs heq hD hbig l hRl hlM
  set Y : ℝ := U * l ^ 2 * m2 with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hU0.le (sq_nonneg _)) hMs
  have htδ : 1 ≤ t ^ δ := Real.one_le_rpow ht1 hδ0.le
  -- the bound on one cell
  have hface : ∀ z, π z ≠ 0 → ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
        E.mass x y * (E.increment p T₀ j x y - b x) ^ 2) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ (c + cm + ca + (8 + 4 * d)) * t ^ δ * Y) * N2 := by
    intro z hz
    have h := hcell z (hsupp z hz)
    have h11 : lossFactor K t c δ * ENNReal.ofReal (U * l ^ 2) *
        (ENNReal.ofReal (11 * m2) * N2) =
        ENNReal.ofReal (11 * ((2 * K) ^ c * t ^ δ) * Y) * N2 := by
      rw [lossFactor, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), hY]
      ring_nf
    rw [h11] at h
    have hfin : 22 * ((2 * K) ^ c * t ^ δ) + 2 * d * (2 * K) ^ (cm + ca) ≤
        (2 * K) ^ (c + cm + ca + (8 + 4 * d)) * t ^ δ := by
      have hbig : (22 : ℝ) + 2 * d ≤ (2 * K) ^ (8 + 4 * d : ℝ) := by
        have h1 : (22 : ℝ) + 2 * d ≤ 2 ^ (8 + 4 * d : ℝ) := by
          have h2 : (2 : ℝ) ^ (8 + 4 * d : ℝ) = 2 ^ (8 : ℕ) * 2 ^ (4 * d : ℝ) := by
            rw [Real.rpow_add two_pos]
            norm_num
          have h3 : (4 * d : ℝ) ≤ 2 ^ (4 * d : ℝ) := self_le_two_rpow _
          have h4 : (1 : ℝ) ≤ 2 ^ (4 * d : ℝ) :=
            Real.one_le_rpow one_le_two (by positivity)
          rw [h2]
          norm_num
          linarith
        exact h1.trans (Real.rpow_le_rpow zero_le_two h2K (by positivity))
      have hca : 0 ≤ cm + ca := by
        have := le_max_left (-ca) 0
        rw [hcm']
        linarith
      have h1 : (2 * K) ^ c ≤ (2 * K) ^ (c + cm + ca) :=
        Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)
      have h2 : (2 * K) ^ (cm + ca) ≤ (2 * K) ^ (c + cm + ca) * t ^ δ :=
        (Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)).trans
          (le_mul_of_one_le_right (by positivity) htδ)
      have h3 : 22 * ((2 * K) ^ c * t ^ δ) + 2 * d * (2 * K) ^ (cm + ca) ≤
          (22 + 2 * d) * ((2 * K) ^ (c + cm + ca) * t ^ δ) := by
        have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * d by positivity)
        have h5 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ t ^ δ by positivity)
        linear_combination h4 + 22 * h5
      refine h3.trans ((mul_le_mul_of_nonneg_right hbig (by positivity)).trans_eq ?_)
      rw [Real.rpow_add h2K0 (c + cm + ca)]
      ring
    by_cases hj' : j = 0
    · obtain ⟨hv, hq⟩ := hj0 hj'
      have hinc : E.increment p T₀ j = E.corr p T₀ := by rw [hj']; rfl
      have hm21' : 1 ≤ m2 := by
        rw [hm2, hj']
        simpa using hM
      simp only [hq] at h
      rw [hinc]
      have hbv : (fun x => areaMean (cellVolt (v x) 0)) = b := hb.symm
      have h' : ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y *
            (E.volt p T₀ x y - vecDot p (intVec z) - b x) ^ 2) ∂E.law ≤
          ENNReal.ofReal (11 * ((2 * K) ^ c * t ^ δ) * Y) * N2 := by
        rw [← hbv, ← hv]
        exact h
      refine (lintegral_corr_face_le hE (hf.measurable_volt hT1) hbm z).trans ?_
      refine (add_le_add (mul_le_mul_right h' _) (mul_le_mul_right
        (hcm n S E K U hK hE z) _)).trans ?_
      have hp3 : ENNReal.ofReal (2 * d * vecNormSq p) * ENNReal.ofReal ((2 * K) ^ cm₀) ≤
          ENNReal.ofReal (2 * d * (2 * K) ^ (cm + ca) * Y) * N2 := by
        have h1 : 2 * d * vecNormSq p * (2 * K) ^ cm₀ =
            (2 * d * (2 * K) ^ cm₀) * vecNormSq p := by ring
        rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hp0), h1,
          ENNReal.ofReal_mul (by positivity)]
        refine (mul_le_mul_right hp2 _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h2 : U ≤ Y := by
          rw [hY]
          calc U = U * 1 * 1 := by ring
            _ ≤ U * l ^ 2 * m2 := mul_le_mul
                (mul_le_mul_of_nonneg_left (one_le_pow₀ hl1) hU0.le) hm21' zero_le_one
                (by positivity)
        have h3 : (2 * K) ^ cm₀ * (2 * K) ^ ca ≤ (2 * K) ^ (cm + ca) := by
          rw [← Real.rpow_add h2K0]
          refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
          have := le_max_right (-ca) 0
          rw [hcm']
          linarith
        calc 2 * d * (2 * K) ^ cm₀ * ((2 * K) ^ ca * U)
            = 2 * d * ((2 * K) ^ cm₀ * (2 * K) ^ ca) * U := by ring
          _ ≤ 2 * d * (2 * K) ^ (cm + ca) * Y :=
              mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 hU0.le
                (by positivity)
      refine (add_le_add le_rfl hp3).trans ?_
      rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (mul_nonneg zero_le_two (mul_nonneg (by positivity) hY0))
          (mul_nonneg (by positivity) hY0)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have := mul_le_mul_of_nonneg_right hfin hY0
      linear_combination this
    · obtain ⟨hv, hq⟩ := hj1 hj'
      have hvx : ∀ x y, E.increment p T₀ j x y = v x y := fun x y => by rw [hv]
      have h0 : vecDot q (intVec z) = 0 := by
        simp [hq, vecDot]
      simp only [h0, sub_zero] at h
      simp only [hvx]
      refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hfin) hY0
      have h1 : 0 ≤ (2 * K) ^ c * t ^ δ := by positivity
      have h2 : (0 : ℝ) ≤ 2 * d * (2 * K) ^ (cm + ca) := by positivity
      linarith
  have hincm : ∀ y, Measurable fun x => E.increment p T₀ j x y := by
    intro y
    cases j with
    | zero => exact hf.meas T₀ hT1 y
    | succ j => exact (hf.meas _ (hT1.trans (htj _)) y).sub (hf.meas _ (hT1.trans (htj _)) y)
  have hfmeas : ∀ z, Measurable fun x => faceSum z fun y =>
      E.mass x y * (E.increment p T₀ j x y - b x) ^ 2 := fun z =>
    Finset.measurable_sum _ fun _ _ => (hE.measurable_mass _).mul
      (((hincm _).sub hbm).pow_const 2)
  have hav := lintegral_tsum_weight_le (μ := E.law) hπ _ hfmeas hface
  rw [WalkEnv.spread, ← htdef]
  refine (mul_le_mul_right hav _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
  rw [hY, hm2]
  ring

end HDHC.EllDecay
