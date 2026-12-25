module

public import HDHC.Statements.Three.TestMoments
public import HDHC.Proofs.Three.TestMoments.Bounds
import HDHC.Proofs.Closing.Walk
import HDHC.Proofs.Compact.EarlierDecay.Matrices
import HDHC.Proofs.Compact.FirstAverages
import HDHC.Proofs.Compact.RandomIntegral
import HDHC.Proofs.ThreeStart.LinearVariance.Samplewise
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.FluxVariance.Mass
import HDHC.Proofs.Walk.UnitPriceBounds

/-!
# `TestMoments.Stmt`: moments of the tests

Used in AC18c and AC18d. The bound is crude. A mass test is bounded by `max |φ_t|` times the mass of
its box. A unit test is bounded cell by cell by the dual bound, with the moments of the energy of
one cell, which are at most `t² |p|²`. In both cases `|p|² ≤ (2K)^c U e_t`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H3

variable {d : ℕ}

/-- A constant is below the same power of a number that is at least two. -/
theorem le_rpow_abs {P : ℝ} (hP : 2 ≤ P) (c : ℝ) : c ≤ P ^ |c| := by
  have h1 := W8.le_two_mul_rpow_self (abs_nonneg c) (K := 1) le_rfl
  rw [mul_one] at h1
  exact (le_abs_self c).trans (h1.trans (Real.rpow_le_rpow zero_le_two hP (abs_nonneg c)))

/-- A power of `2K` is below a power of `P ≥ 2K`. -/
theorem rpow_le_rpow_abs {K P a : ℝ} (hK : 1 ≤ 2 * K) (hP : 2 * K ≤ P) : (2 * K) ^ a ≤ P ^ |a| :=
  (Real.rpow_le_rpow_of_exponent_le hK (le_abs_self a)).trans
    (Real.rpow_le_rpow (by linarith) hP (abs_nonneg a))

/-- The cells within distance `ρ` of a point. -/
theorem exists_cells_near (x₀ : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ Z : Finset (Fin d → ℤ), (∀ z : Fin d → ℤ, (∀ i, |x₀ i - z i| ≤ ρ) → z ∈ Z) ∧
      (Z.card : ℝ) ≤ (2 * ρ + 1) ^ d := by
  refine ⟨Finset.Icc (fun i => ⌈x₀ i - ρ⌉) fun i => ⌊x₀ i + ρ⌋, fun z hz => ?_, ?_⟩
  · refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩ <;> have h := abs_le.1 (hz i)
    · exact Int.ceil_le.2 (by linarith [h.2])
    · exact Int.le_floor.2 (by linarith [h.1])
  rw [Pi.card_Icc, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => 2 * ρ + 1) (fun _ _ => Nat.cast_nonneg _)
    fun i _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [Int.card_Icc]
  rcases le_total (⌊x₀ i + ρ⌋ + 1 - ⌈x₀ i - ρ⌉) 0 with h0 | h0
  · rw [Int.toNat_of_nonpos h0, Nat.cast_zero]
    positivity
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    linarith [Int.floor_le (x₀ i + ρ), Int.le_ceil (x₀ i - ρ)]

/-- The norm of `ofReal |F|` from a pointwise bound by a finite sum. -/
theorem lqNorm_le_of_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ} (hq : 1 ≤ q)
    {F : Ω → ℝ} (Z : Finset ι) {C : ℝ} (hC : 0 ≤ C) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ Z, Measurable (X i)) {M : ℝ}
    (hM : ∀ i ∈ Z, lqNorm q (X i) μ ≤ ENNReal.ofReal M)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal |F x| ≤ ENNReal.ofReal C * ∑ i ∈ Z, X i x) :
    lqNorm q (fun x => ENNReal.ofReal |F x|) μ ≤ ENNReal.ofReal (C * (Z.card * M)) := by
  have hq0 : 0 < q := by linarith
  refine (lqNorm_mono_ae hq0.le h).trans ?_
  rw [lqNorm_const_mul hq0 ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC]
  refine mul_le_mul' le_rfl ((lqNorm_finset_sum_le hq Z fun i hi => (hX i hi).aemeasurable).trans
    ((Finset.sum_le_sum hM).trans_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- The form of the right side of `TestMoments`. -/
theorem ofReal_mul_rpow_half {P C e B : ℝ} (he : 0 ≤ e) (hP : 0 ≤ P) :
    ENNReal.ofReal (P ^ C) * (ENNReal.ofReal e * ENNReal.ofReal B) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (P ^ C * √(e * B)) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hP _), ← ENNReal.ofReal_mul he,
    Real.sqrt_eq_rpow]
  rcases le_total 0 (e * B) with h | h
  · rw [ENNReal.ofReal_rpow_of_nonneg h (by norm_num)]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.zero_rpow_of_pos (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_eq_zero'.2 h, ENNReal.ofReal_zero]

/-- A number whose square is at most `P^a e B` is at most `P^C (e B)^{1/2}`, `2 C ≥ a`. -/
theorem le_rpow_mul_sqrt {P C a x y : ℝ} (hP : 1 ≤ P) (hy : 0 ≤ y) (ha : a ≤ 2 * C)
    (h : x ^ 2 ≤ P ^ a * y) : x ≤ P ^ C * √y := by
  have h1 : x ^ 2 ≤ (P ^ C) ^ 2 * y := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hy)
    rw [← Real.rpow_natCast (P ^ C), ← Real.rpow_mul (by linarith), mul_comm C]
    exact Real.rpow_le_rpow_of_exponent_le hP (by simpa using ha)
  have h2 := Real.le_sqrt_of_sq_le h1
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg (by linarith) _)] at h2

end HDHC.H3

namespace HDHC

open H3 in
/-- Lemma `th:mom`: all moments of a test are at most `(2KT)^C (e_t B_F)^{1/2}`. -/
theorem TestMoments.proof : TestMoments.Stmt := by
  intro d 𝔟 E₀ β e h s c E M q hd _ hE hβ hc hEE hM hq
  have hd1 : 1 ≤ d := by omega
  have hq0 : 0 < q := by linarith
  obtain ⟨cR, hR⟩ := (AffineResolvent.proof d hd1).1 1
  obtain ⟨cM, hcM0, hcM⟩ := exists_level_bounds d 𝔟 s c hd
  obtain ⟨cA, cq, hA⟩ := AffineEnvironment.proof d s hd1
  obtain ⟨cm, hcm0, hcm⟩ := W8.lintegral_faceSum_mass_rpow d s hq
  obtain ⟨cU, hcU1, hcU⟩ := abs_cellTerm_le UnitPriceBounds.proof d s.c hd1
  set cH : ℝ := max (s.cH (cU * q)) 0 with hcH
  have hcH0 : 0 ≤ cH := le_max_right _ _
  set C₁ : ℝ := |cR| + |cA| + d + cm + 2 with hC₁
  set G : ℝ := 2 * cU * (1 + 2 * d) with hG
  set C₂ : ℝ := cM * d + 2 * ((cM + 4) * d) + (|G| + cM + |cq q| + cH + |cA| + 4) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun n S _ _ V K hn hK F m κ₀ hm => ?_⟩
  intro r T t ht htT side o B htest p W
  have hF := hm.level
  have hV := hm.cellEnv
  have hU : 1 ≤ F.U := hF.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨hr, _, _⟩ := level_shape hd hE hβ hc hEE hn hK hV hF
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K1 hU
  have hTU : 2 * K * F.U ≤ T := by
    refine le_trans (le_of_eq (Real.rpow_one _).symm) ?_
    exact Real.rpow_le_rpow_of_exponent_le h2KU hM
  have h2KT : 2 * K ≤ T := le_trans (le_mul_of_one_le_right (by linarith) hU) hTU
  have hUT : F.U ≤ T := le_trans (le_mul_of_one_le_left (by linarith) h2K1) hTU
  have hT1 : 1 ≤ T := h2KU.trans hTU
  have ht₀1 : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hr)
  have ht1 : 1 ≤ t := ht₀1.trans ht
  have ht0 : 0 < t := by linarith
  set P : ℝ := 2 * K * T with hP
  have hTP : T ≤ P := le_mul_of_one_le_left (by linarith) h2K1
  have h2KP : 2 * K ≤ P := le_mul_of_one_le_right (by linarith) hT1
  have hP2 : 2 ≤ P := h2K.trans h2KP
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have htP : t ≤ P := htT.trans hTP
  have hUP : F.U ≤ P := hUT.trans hTP
  obtain ⟨hEs, hlaw, hmass⟩ := isEnvironment_side hm.environment side
  change W.IsEnvironment s K F.U at hEs
  change W.law = V.law at hlaw
  change W.mass = m at hmass
  obtain ⟨hcorr, _, hdiff, _, _, _, hfin, hp, hmom⟩ :=
    hA n S W K F.U hK.le hU hEs p t ht1
  set en : ℝ := (W.slopeEnergy p t).toReal with hen
  have hen0 : 0 ≤ en := ENNReal.toReal_nonneg
  have hsl : W.slopeEnergy p t = ENNReal.ofReal en := (ENNReal.ofReal_toReal hfin.ne).symm
  have hp2 : vecNormSq p ≤ (2 * K) ^ cA * F.U * en := by
    rw [hsl, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _) hU0.le)] at hp
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (by linarith) _) hU0.le) hen0)).1 hp
  have hp0 : 0 ≤ vecNormSq p := LinearVarianceT1.vecNormSq_nonneg' p
  rw [hsl, ofReal_mul_rpow_half hen0 hP0.le, ← hlaw]
  have hup : ∀ C : ℝ, C ≤ C₁ + C₂ → ∀ x y : ℝ, x ≤ P ^ C * √y → x ≤ P ^ (C₁ + C₂) * √y :=
    fun C hC x y hx => hx.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hP1 hC) (Real.sqrt_nonneg _))
  cases htest with
  | mass a lo hi hside hsupp =>
    set R : ℝ := √(∑ z ∈ Finset.Icc lo hi, a z ^ 2) with hRd
    have hR2 : R ^ 2 = ∑ z ∈ Finset.Icc lo hi, a z ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    set φ : ℝ := |cR| * t * √(vecNormSq p) with hφ
    have hφ0 : 0 ≤ φ := by positivity
    have hbound : lqNorm q (fun x => ENNReal.ofReal |W.observe F.U p t (.mass a) x|) W.law ≤
        ENNReal.ofReal ((φ * R) * ((Finset.Icc lo hi).card * (2 * K) ^ cm)) := by
      refine lqNorm_le_of_sum hq (Finset.Icc lo hi) (mul_nonneg hφ0 hR0)
        (X := fun z x => ENNReal.ofReal (faceSum z (W.mass x)))
        (fun z _ => W8.measurable_ofReal_faceSum_mass hEs z)
        (M := (2 * K) ^ cm) (fun z _ => ?_) ?_
      · refine (ENNReal.rpow_le_rpow (hcm n S W K F.U hK.le hEs z) (by positivity)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity),
          ← Real.rpow_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K1 ?_)
        rw [mul_one_div, div_le_iff₀ hq0]
        exact le_mul_of_one_le_right hcm0 hq
      filter_upwards [hEs.isNetworkField, hEs.isSpeedMass] with x hfield hspeed
      have hm0 : ∀ y, 0 ≤ W.mass x y := fun y =>
        (AdjointObservation.contactArea_pos d n).le.trans (hspeed.area_le y)
      have hcor : ∀ y, |W.corr p t x y| ≤ φ := fun y => by
        have h1 := ((hR n s.k F.U W.rateBound s.c s.c (W.field x) (W.weights x) (W.mass x)
          hfield hspeed t ht1).2 p y).2 rfl
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le)
          (Real.sqrt_nonneg _)
      have e : W.observe F.U p t (.mass a) x =
          ∑ z ∈ Finset.Icc lo hi, a z * faceSum z fun y => W.mass x y * W.corr p t x y := by
        change ∑' z, a z * (faceSum z fun y => W.mass x y * W.corr p t x y) = _
        exact tsum_eq_sum fun z hz => by rw [hsupp z hz, zero_mul]
      have hz : ∀ z ∈ Finset.Icc lo hi,
          |a z * faceSum z fun y => W.mass x y * W.corr p t x y| ≤
            (φ * R) * faceSum z (W.mass x) := by
        intro z hz
        have h1 : |a z| ≤ R := by
          rw [hRd, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun z => a z ^ 2) (fun _ _ => sq_nonneg _) hz)
        have h2 : |faceSum z fun y => W.mass x y * W.corr p t x y| ≤
            φ * faceSum z (W.mass x) := by
          unfold faceSum
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hm0 _), mul_comm φ]
          exact mul_le_mul_of_nonneg_left (hcor _) (hm0 _)
        rw [abs_mul, mul_comm φ R, mul_assoc]
        exact mul_le_mul h1 h2 (abs_nonneg _) hR0
      rw [e, ← ENNReal.ofReal_sum_of_nonneg
        (fun z _ => show 0 ≤ faceSum z (W.mass x) from Finset.sum_nonneg fun _ _ => hm0 _),
        ← ENNReal.ofReal_mul (mul_nonneg hφ0 hR0), Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hz))
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    refine hup C₁ (by linarith) _ _ (le_rpow_mul_sqrt
      (a := 2 * (|cR| + d + cm) + |cA| + 2) hP1
      (mul_nonneg hen0 (mul_nonneg ht0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      (by rw [hC₁]; linarith [abs_nonneg cA]) ?_)
    rw [← hR2]
    have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ P ^ (d : ℝ) := by
      rw [Real.rpow_natCast]
      refine le_trans ?_ (pow_le_pow_left₀ (by linarith) hTP d)
      rw [Pi.card_Icc, Nat.cast_prod]
      refine (Finset.prod_le_prod₀ (g := fun _ => T) (fun _ _ => Nat.cast_nonneg _)
        fun i _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      rw [Int.card_Icc]
      rcases le_total (hi i + 1 - lo i) 0 with h0 | h0
      · rw [Int.toNat_of_nonpos h0, Nat.cast_zero]
        linarith
      · rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
        push_cast
        linarith [hside i]
    have h1 : |cR| ≤ P ^ |cR| := by simpa using le_rpow_abs hP2 |cR|
    have h2 : (2 * K) ^ cm ≤ P ^ cm := Real.rpow_le_rpow (by linarith) h2KP hcm0
    have h3 : (2 * K) ^ cA ≤ P ^ |cA| := rpow_le_rpow_abs h2K1 h2KP
    set X : ℝ := |cR| * (Finset.Icc lo hi).card * (2 * K) ^ cm with hX
    have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (by linarith) _)
    have hXle : X ≤ P ^ (|cR| + d + cm) := by
      rw [Real.rpow_add hP0, Real.rpow_add hP0]
      exact mul_le_mul (mul_le_mul h1 hcard (Nat.cast_nonneg _) (Real.rpow_nonneg hP0.le _)) h2
        (Real.rpow_nonneg (by linarith) _) (by positivity)
    have hp3 : vecNormSq p ≤ P ^ |cA| * P * en :=
      hp2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul h3 hUP hU0.le (Real.rpow_nonneg hP0.le _)) hen0)
    have e1 : (φ * R * ((Finset.Icc lo hi).card * (2 * K) ^ cm)) ^ 2 =
        X ^ 2 * vecNormSq p * (t * t) * R ^ 2 := by
      have e2 : √(vecNormSq p) ^ 2 = vecNormSq p := Real.sq_sqrt hp0
      rw [hφ, hX]
      linear_combination (|cR| ^ 2 * t ^ 2 * R ^ 2 *
        (((Finset.Icc lo hi).card : ℝ) * (2 * K) ^ cm) ^ 2) * e2
    have e3 : P ^ (2 * (|cR| + d + cm) + |cA| + 2) =
        (P ^ (|cR| + d + cm)) ^ 2 * (P ^ |cA| * P) * P := by
      rw [sq, ← Real.rpow_add hP0, ← Real.rpow_add_one hP0.ne', ← Real.rpow_add hP0,
        ← Real.rpow_add_one hP0.ne']
      congr 1
      ring
    rw [e1, e3]
    have h4 : X ^ 2 * vecNormSq p * (t * t) * R ^ 2 ≤
        (P ^ (|cR| + d + cm)) ^ 2 * (P ^ |cA| * P * en) * (P * t) * R ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hX0 hXle 2) hp3
        hp0 (sq_nonneg _)) (mul_le_mul_of_nonneg_right htP ht0.le) (mul_self_nonneg _)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hP0.le _) hP0.le)
          hen0))) (sq_nonneg _)
    exact h4.trans_eq (by ring)
  | unit l χ x₀ b hrl hlT hker hform =>
    have hl1 : 1 ≤ l := hr.trans hrl
    have hl0 : 0 < l := by linarith
    obtain ⟨hMlow, hMup, hload⟩ := hcM n S V K hK F m κ₀ hm
    have hMpd : F.M.PosDef := ThreeRatio.posDef_M hF
    have hb := hload side b hform
    have hA0 : 0 < F.A.det := by
      rw [Level.A, K13.det_psdSqrt hMpd.posSemidef]
      exact Real.sqrt_pos.2 hMpd.det_pos
    set v : ℝ := l ^ d * F.A.det with hv
    have hv0 : 0 < v := mul_pos (pow_pos hl0 d) hA0
    set ψ : (Fin d → ℤ) → ℝ := fun z => v⁻¹ * χ ((l • F.A)⁻¹ *ᵥ (x₀ - intVec z)) with hψ
    have hψle : ∀ z, |ψ z| ≤ v⁻¹ := fun z => by
      rw [hψ, abs_mul, abs_of_pos (inv_pos.2 hv0)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hv0.le) (K7.abs_le_one_of_isKernel hker _)
    -- the cells of the support
    set ρ : ℝ := l * √((2 * K) ^ cM * F.U) with hρ
    have hρ0 : 0 ≤ ρ := mul_nonneg hl0.le (Real.sqrt_nonneg _)
    obtain ⟨Z, hZ, hZcard⟩ := exists_cells_near x₀ hρ0
    have hψ0 : ∀ z ∉ Z, ψ z = 0 := by
      intro z hz
      by_contra hne
      refine hz (hZ z fun i => ?_)
      have hχ : χ ((l • F.A)⁻¹ *ᵥ (x₀ - intVec z)) ≠ 0 := fun h0 => hne (by simp [hψ, h0])
      set w := (l • F.A)⁻¹ *ᵥ (x₀ - intVec z) with hw
      have hw1 : vecNormSq w < 1 := K7.vecNormSq_lt_of_isKernel hker hχ
      have hdet : IsUnit (l • F.A).det := by
        rw [det_smul, Fintype.card_fin]
        exact (mul_pos (pow_pos hl0 d) hA0).ne'.isUnit
      have hlw : (l • F.A) *ᵥ w = x₀ - intVec z := by
        rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
      have hAw : vecNormSq (F.A *ᵥ w) ≤ (2 * K) ^ cM * F.U := by
        rw [Level.A, CompactK1.vecNormSq_psdSqrt hMpd.posSemidef]
        refine (hMup w).trans (mul_le_of_le_one_right ?_ hw1.le)
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) hU0.le
      have h1 : |(F.A *ᵥ w) i| ≤ √((2 * K) ^ cM * F.U) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt (le_trans (le_of_eq (sq _)) (le_trans ?_ hAw))
        exact Finset.single_le_sum (f := fun i => (F.A *ᵥ w) i * (F.A *ᵥ w) i)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h2 := congrFun hlw i
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h2
      change |x₀ i - (z i : ℝ)| ≤ ρ
      have e : x₀ i - (z i : ℝ) = l * (F.A *ᵥ w) i := h2.symm
      rw [e, abs_mul, abs_of_pos hl0]
      exact mul_le_mul_of_nonneg_left h1 hl0.le
    -- one cell
    set Q : ℝ := cU * (1 + 2 * d) * (v⁻¹) ^ 2 * ((2 * K) ^ cM * F.U) with hQ
    have hQ0 : 0 ≤ Q := by
      have : 0 ≤ cU := by linarith
      positivity
    set C₀ : ℝ := √(2 * Q) with hC₀
    set X : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
      (ENNReal.ofReal (cellE (W.field x) z (W.volt p t x)) *
        ENNReal.ofReal (W.weights x z) ^ cU) ^ (1 / 2 : ℝ) with hXd
    have hEm : ∀ z, Measurable fun x =>
        ENNReal.ofReal (cellE (W.field x) z (W.volt p t x)) :=
      fun z => (measurable_cellE_volt hEs hcorr z).ennreal_ofReal
    have hHm : ∀ z, Measurable fun x => ENNReal.ofReal (W.weights x z) ^ cU := fun z =>
      ((hEs.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const cU
    have hXm : ∀ z, Measurable (X z) := fun z => ((hEm z).mul (hHm z)).pow_const _
    set ME : ℝ := (2 * K) ^ cq q * t ^ 2 * vecNormSq p with hME
    set MH : ℝ := (2 * K) ^ cH with hMH
    have hME0 : 0 ≤ ME := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (sq_nonneg _)) hp0
    have hMH0 : 0 ≤ MH := Real.rpow_nonneg (by linarith) _
    have hXle : ∀ z, lqNorm q (X z) W.law ≤ ENNReal.ofReal (√(ME * MH)) := by
      intro z
      have h1 : lqNorm q (fun x => ENNReal.ofReal (cellE (W.field x) z (W.volt p t x))) W.law ≤
          ENNReal.ofReal ME := by
        rw [lqNorm_cellE_eq hEs hcorr hdiff z q]
        exact le_self_add.trans (hmom q hq)
      have h2 : lqNorm q (fun x => ENNReal.ofReal (W.weights x z) ^ cU) W.law ≤
          ENNReal.ofReal MH := by
        have hcq : 1 ≤ cU * q := one_le_mul_of_one_le_of_one_le hcU1 hq
        have h3 : ∫⁻ x, (ENNReal.ofReal (W.weights x z) ^ cU) ^ q ∂W.law ≤
            ENNReal.ofReal ((2 * K) ^ cH) := by
          have h4 : ∫⁻ x, ENNReal.ofReal (W.weights x z) ^ (cU * q) ∂W.law =
              ∫⁻ x, ENNReal.ofReal (W.weights x 0) ^ (cU * q) ∂W.law := by
            have hm0' : Measurable fun x => ENNReal.ofReal (W.weights x 0) ^ (cU * q) :=
              ((hEs.measurable_weight.comp
                (measurable_pi_apply (0 : Fin d → ℤ))).ennreal_ofReal).pow_const _
            conv_rhs => rw [← WalkW7.lintegral_comp_shift hEs z hm0']
            refine lintegral_congr fun x => ?_
            change _ = ENNReal.ofReal (W.weight (x (0 + z))) ^ (cU * q)
            rw [zero_add]
            rfl
          simp only [← ENNReal.rpow_mul]
          rw [h4]
          exact (hEs.moment _ hcq).trans (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)))
        refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity),
          ← Real.rpow_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K1 ?_)
        rw [mul_one_div, div_le_iff₀ hq0]
        exact le_mul_of_one_le_right hcH0 hq
      refine (lqNorm_sqrt_mul_le hq0 (hEm z) (hHm z)).trans ?_
      refine (ENNReal.rpow_le_rpow (mul_le_mul' h1 h2) (by norm_num)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hME0,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hME0 hMH0) (by norm_num),
        ← Real.sqrt_eq_rpow]
    have hbound : lqNorm q (fun x => ENNReal.ofReal
        |W.observe F.U p t (F.unitTest l χ x₀ b) x|) W.law ≤
          ENNReal.ofReal (C₀ * (Z.card * √(ME * MH))) := by
      refine lqNorm_le_of_sum hq Z (Real.sqrt_nonneg _) (X := X) (fun z _ => hXm z)
        (fun z _ => hXle z) ?_
      filter_upwards [hEs.isNetworkField] with x hfield
      have e : W.observe F.U p t (F.unitTest l χ x₀ b) x =
          ∑ z ∈ Z, ((W.field x z *ᵥ cellVolt (W.volt p t x) z) ⬝ᵥ cellFlatVolt (ψ z • b.1) +
            (√F.U)⁻¹ * (flatCurrent (ψ z • b.2) ⬝ᵥ cellVolt (W.volt p t x) z)) := by
        change ∑' z, ((W.field x z *ᵥ cellVolt (W.volt p t x) z) ⬝ᵥ cellFlatVolt (ψ z • b.1) +
          (√F.U)⁻¹ * (flatCurrent (ψ z • b.2) ⬝ᵥ cellVolt (W.volt p t x) z)) = _
        refine tsum_eq_sum fun z hz => ?_
        have h1 : (cellFlatVolt (ψ z • b.1) : Terminal d n → ℝ) = 0 := by
          funext y; simp [cellFlatVolt, vecDot, hψ0 z hz]
        have h2 : (flatCurrent (ψ z • b.2) : Terminal d n → ℝ) = 0 := by
          funext y; simp [flatCurrent, vecDot, hψ0 z hz]
        rw [h1, h2, dotProduct_zero, zero_dotProduct, mul_zero, add_zero]
      have hz : ∀ z, ENNReal.ofReal |(W.field x z *ᵥ cellVolt (W.volt p t x) z) ⬝ᵥ
            cellFlatVolt (ψ z • b.1) +
            (√F.U)⁻¹ * (flatCurrent (ψ z • b.2) ⬝ᵥ cellVolt (W.volt p t x) z)| ≤
          ENNReal.ofReal C₀ * X z x := by
        intro z
        have hH : 1 ≤ W.weights x z := hfield.one_le_H z
        have h1 := hcU n F.U (W.weights x z) hU hH (W.field x z) (hfield.regular z) (ψ z • b.1)
          (ψ z • b.2) (cellVolt (W.volt p t x) z)
        set en' : ℝ := energy (W.field x z) (cellVolt (W.volt p t x) z) with hen'
        have hHc : 0 ≤ W.weights x z ^ cU := Real.rpow_nonneg (by linarith) _
        have hsq : ∀ u : Vec d, vecNormSq (ψ z • u) ≤ (v⁻¹) ^ 2 * vecNormSq u := fun u => by
          rw [CompactK1.vecNormSq_smul]
          refine mul_le_mul_of_nonneg_right ?_ (LinearVarianceT1.vecNormSq_nonneg' u)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψle z) 2
        have h2 : vecNormSq (ψ z • b.1) + 2 * d * vecNormSq (ψ z • b.2) ≤
            (1 + 2 * d) * ((v⁻¹) ^ 2 * ((2 * K) ^ cM * F.U)) := by
          have h3 := LinearVarianceT1.vecNormSq_nonneg' b.1
          have h4 := LinearVarianceT1.vecNormSq_nonneg' b.2
          have h5 : vecNormSq (ψ z • b.1) ≤ (v⁻¹) ^ 2 * ((2 * K) ^ cM * F.U) :=
            (hsq b.1).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
          have h6 : vecNormSq (ψ z • b.2) ≤ (v⁻¹) ^ 2 * ((2 * K) ^ cM * F.U) :=
            (hsq b.2).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
          have h7 := mul_le_mul_of_nonneg_left h6
            (show (0 : ℝ) ≤ 2 * d by positivity)
          linarith
        have h8 : √(2 * en' * (cU * W.weights x z ^ cU *
              (vecNormSq (ψ z • b.1) + 2 * d * vecNormSq (ψ z • b.2)))) ≤
            C₀ * √(en' * W.weights x z ^ cU) := by
          rcases le_total 0 en' with hen0' | hen0'
          · rw [hC₀, ← Real.sqrt_mul (mul_nonneg zero_le_two hQ0)]
            refine Real.sqrt_le_sqrt ?_
            have h9 : cU * W.weights x z ^ cU *
                  (vecNormSq (ψ z • b.1) + 2 * d * vecNormSq (ψ z • b.2)) ≤
                W.weights x z ^ cU * Q := by
              refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hHc)).trans_eq ?_
              rw [hQ]; ring
            exact (mul_le_mul_of_nonneg_left h9 (mul_nonneg zero_le_two hen0')).trans_eq (by ring)
          · rw [Real.sqrt_eq_zero'.2]
            · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            refine mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos zero_le_two hen0')
              (mul_nonneg (mul_nonneg (by linarith) hHc)
                (add_nonneg (LinearVarianceT1.vecNormSq_nonneg' _)
                  (mul_nonneg (by positivity) (LinearVarianceT1.vecNormSq_nonneg' _))))
        have hXz : X z x = ENNReal.ofReal (√(en' * W.weights x z ^ cU)) := by
          have h9 : cellE (W.field x) z (W.volt p t x) = en' := rfl
          simp only [hXd]
          rw [h9, ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ cU),
            ← ENNReal.ofReal_mul' hHc, Real.sqrt_eq_rpow]
          rcases le_total 0 (en' * W.weights x z ^ cU) with h10 | h10
          · rw [ENNReal.ofReal_rpow_of_nonneg h10 (by norm_num)]
          · rw [ENNReal.ofReal_of_nonpos h10, ENNReal.zero_rpow_of_pos (by norm_num),
              ← Real.sqrt_eq_rpow, Real.sqrt_eq_zero'.2 h10, ENNReal.ofReal_zero]
        rw [hXz, ← ENNReal.ofReal_mul (show 0 ≤ C₀ from Real.sqrt_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h1.trans h8)
      rw [e, Finset.mul_sum]
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      exact Finset.sum_le_sum fun z _ => hz z
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    refine hup C₂ (by linarith) _ _ (le_rpow_mul_sqrt (a := 2 * C₂) hP1
      (mul_nonneg hen0 (inv_nonneg.2 hv0.le)) le_rfl ?_)
    -- the sizes
    have hvinv : v⁻¹ ≤ P ^ (cM * d) := by
      have h1 := det_A_ge (F := F) hd1 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * K) (-cM))
        hMpd hMlow
      have h2 : ((2 * K) ^ (-(cM * d))) ^ 2 ≤ F.A.det ^ 2 := by
        refine le_trans ?_ h1
        rw [← Real.rpow_natCast ((2 * K) ^ (-cM)), ← Real.rpow_mul (by linarith),
          ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
        have : (0 : ℝ) ≤ cM * d := by positivity
        push_cast
        linarith
      have h3 : (2 * K) ^ (-(cM * d)) ≤ F.A.det :=
        (sq_le_sq₀ (Real.rpow_nonneg (by linarith) _) hA0.le).1 h2
      have h4 : (2 * K) ^ (-(cM * d)) ≤ v :=
        h3.trans (le_mul_of_one_le_left hA0.le (one_le_pow₀ hl1))
      refine (inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h4).trans ?_
      rw [Real.rpow_neg (by linarith), inv_inv]
      exact Real.rpow_le_rpow (by linarith) h2KP (by positivity)
    have hρP : 2 * ρ + 1 ≤ P ^ (cM + 4) := by
      have h1 : (2 * K) ^ cM * F.U ≤ (P ^ (cM + 1)) := by
        rw [Real.rpow_add_one hP0.ne']
        exact mul_le_mul (Real.rpow_le_rpow (by linarith) h2KP hcM0) hUP hU0.le
          (Real.rpow_nonneg hP0.le _)
      have h2 : √((2 * K) ^ cM * F.U) ≤ P ^ (cM + 1) := by
        refine (Real.sqrt_le_sqrt h1).trans ((Real.sqrt_le_left (Real.rpow_nonneg hP0.le _)).2 ?_)
        exact le_self_pow₀ (Real.one_le_rpow hP1 (by linarith)) two_ne_zero
      have h3 : ρ ≤ P ^ (cM + 2) := by
        have e : P ^ (cM + 2) = P * P ^ (cM + 1) := by
          rw [show cM + 2 = (cM + 1) + 1 by ring, Real.rpow_add_one hP0.ne', mul_comm]
        rw [e]
        exact mul_le_mul (hlT.trans hTP) h2 (Real.sqrt_nonneg _) hP0.le
      have h4 : 1 ≤ P ^ (cM + 2) := Real.one_le_rpow hP1 (by linarith)
      have h5 : (4 : ℝ) ≤ P ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact le_trans (le_of_eq (by norm_num)) (pow_le_pow_left₀ zero_le_two hP2 2)
      have e : P ^ (cM + 4) = P ^ (2 : ℝ) * P ^ (cM + 2) := by
        rw [← Real.rpow_add hP0]; congr 1; ring
      have h6 := mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h4)
      rw [e]
      linarith
    have hZP : (Z.card : ℝ) ≤ P ^ ((cM + 4) * d) := by
      rw [Real.rpow_mul hP0.le, Real.rpow_natCast]
      exact hZcard.trans (pow_le_pow_left₀ (by positivity) hρP d)
    set D : ℝ := G * (2 * K) ^ cM * F.U * (2 * K) ^ cq q * t ^ 2 * (2 * K) ^ cH *
      ((2 * K) ^ cA * F.U) with hD
    have hG0 : 0 ≤ G := by
      have : 0 ≤ cU := by linarith
      positivity
    have hDle : D ≤ P ^ (|G| + cM + |cq q| + cH + |cA| + 4) := by
      have h1 : G ≤ P ^ |G| := le_rpow_abs hP2 G
      have h2 : (2 * K) ^ cM ≤ P ^ cM := Real.rpow_le_rpow (by linarith) h2KP hcM0
      have h3 : (2 * K) ^ cq q ≤ P ^ |cq q| := rpow_le_rpow_abs h2K1 h2KP
      have h4 : t ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ ht0.le htP 2
      have h5 : (2 * K) ^ cH ≤ P ^ cH := Real.rpow_le_rpow (by linarith) h2KP hcH0
      have h6 : (2 * K) ^ cA ≤ P ^ |cA| := rpow_le_rpow_abs h2K1 h2KP
      have e : P ^ (|G| + cM + |cq q| + cH + |cA| + 4) =
          P ^ |G| * P ^ cM * P * P ^ |cq q| * P ^ 2 * P ^ cH * (P ^ |cA| * P) := by
        rw [show |G| + cM + |cq q| + cH + |cA| + 4 =
            |G| + cM + 1 + |cq q| + 2 + cH + (|cA| + 1) by ring]
        simp only [Real.rpow_add hP0, Real.rpow_one, Real.rpow_two]
      rw [e, hD]
      have hK0 : ∀ a : ℝ, 0 ≤ (2 * K) ^ a := fun a => Real.rpow_nonneg (by linarith) a
      have hP0' : ∀ a : ℝ, 0 ≤ P ^ a := fun a => Real.rpow_nonneg hP0.le a
      gcongr
    have e1 : (C₀ * (Z.card * √(ME * MH))) ^ 2 =
        2 * Q * (Z.card : ℝ) ^ 2 * (ME * MH) := by
      rw [mul_pow, mul_pow, hC₀, Real.sq_sqrt (mul_nonneg zero_le_two hQ0),
        Real.sq_sqrt (mul_nonneg hME0 hMH0)]
      ring
    have h1 : 2 * Q * (Z.card : ℝ) ^ 2 * (ME * MH) ≤ (v⁻¹ * (Z.card : ℝ) ^ 2 * D) * (en * v⁻¹) := by
      have h2 : ME ≤ (2 * K) ^ cq q * t ^ 2 * ((2 * K) ^ cA * F.U * en) :=
        mul_le_mul_of_nonneg_left hp2 (mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hMH0)
        (mul_nonneg (mul_nonneg zero_le_two hQ0) (sq_nonneg _))).trans_eq ?_
      rw [hQ, hMH, hD, hG]
      ring
    have h3 : v⁻¹ * (Z.card : ℝ) ^ 2 * D ≤ P ^ (2 * C₂) := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hP1
        (show C₂ ≤ 2 * C₂ by linarith))
      have e : P ^ C₂ = P ^ (cM * d) * (P ^ ((cM + 4) * d)) ^ 2 *
          P ^ (|G| + cM + |cq q| + cH + |cA| + 4) := by
        rw [sq, ← Real.rpow_add hP0, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
        congr 1
        rw [hC₂]; ring
      rw [e]
      have hD0 : 0 ≤ D := by
        have hK0 : ∀ a : ℝ, 0 ≤ (2 * K) ^ a := fun a => Real.rpow_nonneg (by linarith) a
        rw [hD]
        have := hK0 cM
        have := hK0 (cq q)
        have := hK0 cH
        have := hK0 cA
        positivity
      exact mul_le_mul (mul_le_mul hvinv (pow_le_pow_left₀ (Nat.cast_nonneg _) hZP 2)
        (sq_nonneg _) (Real.rpow_nonneg hP0.le _)) hDle hD0
        (mul_nonneg (Real.rpow_nonneg hP0.le _) (sq_nonneg _))
    rw [e1]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (mul_nonneg hen0 (inv_nonneg.2 hv0.le)))

end HDHC
