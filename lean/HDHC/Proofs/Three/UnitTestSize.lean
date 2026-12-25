module

public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.LocalMeasurement.Level
public import HDHC.Proofs.Three.UnitTestSize.Bounds
public import HDHC.Proofs.Three.UnitTestSize.Sample
public import HDHC.Statements.Three.EllipsoidExit
public import HDHC.Statements.Three.UnitTestSize

/-!
# The size of a unit test

`UnitTestSize.Stmt`. `proof_of` takes `EllipsoidExit.Stmt` (node AC18a) as a hypothesis; `proof`
supplies it.

In one sample `|F|² ≤ (2 / t) B 𝗆` (`Energy.lean`). The energy `B` of the adjoint solution is at
most six times the cost of the smooth load corrected at the level of the sample (`Cost.lean`), so it
is of size `1 / (r^d det A)`. The sum `𝗆` over the starts is of size `t e (rt^d det A)`,
`rt² = t / U`: near starts are counted by their mass, starts at a middle distance leave a small
ellipsoid, and far starts have a long range (`Starts.lean`, `Moments.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open H7 in
theorem UnitTestSize.proof_of (hEx : EllipsoidExit.Stmt) : UnitTestSize.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s
  have hd3 := hstd.three_le
  have hd : 1 ≤ d := by omega
  obtain ⟨G, profZ, r₀, hG0, hload⟩ := LowerLevelLoads.proof d 𝔟 E₀ β e m₀ hd3 hstd.compare
    hstd.threshold hstd.shape hstd.two_le hstd.compact c E hstd.one_le_class hstd.radius
  obtain ⟨C₂, hC₂0, htwo⟩ := hstd.threshold.two_levels e c 0 hstd.shape.quarter_le
    hstd.shape.le_half hstd.one_le_class
  have hE0 : 0 ≤ E := (hstd.threshold.nonneg e c).trans hstd.radius
  have hM1 := hstd.one_le_range
  have main : ∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∃ C : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ) (F : Level d n S)
      (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool) (χ : Vec d → ℝ)
      (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b → ∀ x₀ p : Vec d,
      lqNorm q (fun x => ENNReal.ofReal |(F.sideEnv V m κ₀ side).observe F.U p t
          (F.unitTest (F.radius β e E K) χ x₀ b) x|) V.law ≤
        lossFactor K (F.timeBound K M) C δ * ENNReal.ofReal (√(F.slopeSq p *
          (t / (F.U * F.radius β e E K ^ 2)) ^ (d / 2 : ℝ))) := by
    intro q δ hq hδ
    have hq0 : 0 < q := by linarith
    set ε : ℝ := δ / (d + 4) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨cm, hcm0, hcm⟩ := lqNorm_faceSum_le d s hq
    obtain ⟨cm', hcm'0, hcm'⟩ := lqNorm_faceSum_le d s (q := 2 * q - 1) (by linarith)
    obtain ⟨cR0, hcR⟩ := (WalkRange.proof d 1 hd).1 (2 * d + 4)
    set cR : ℝ := max cR0 0 with hcRd
    have hcR0 : 0 ≤ cR := le_max_right _ _
    set a : ℝ := d + 8 with ha
    set w₀ : ℝ := 2 * q * (a * (d + 2) + 2) with hw₀
    have hw0 : 0 < w₀ := by
      have : 0 < a * (d + 2) + 2 := by positivity
      positivity
    obtain ⟨cE, hcE0, hexit⟩ := hEx d 𝔟 E₀ β e m₀ hd3 hstd.compare hstd.threshold hstd.shape
      hstd.two_le hstd.compact s c E M ε w₀ hstd.one_le_class hstd.radius hM1 hε0 hw0
    set cZ : ℝ := max (profZ s 0 0 0 q ε) 0 with hcZ
    set CPi : ℝ := CompactK10.costConst d (m₀ + d + 1) * ((d : ℝ) ^ (m₀ + d + 1)) ^ 2 with hCp
    have hCp0 : 0 ≤ CPi := by
      have h1 := CompactK10.overlapConst_nonneg hd
      have h2 := CompactK10.ballVol_nonneg d
      rw [hCp, CompactK10.costConst]
      positivity
    set Asum : ℝ := 9 * (4 * ((d : ℝ) + 1)) ^ d * CompactK10.ballVol d + d * 3 ^ d * 4 ^ (d + 2) +
      d * 2 ^ (2 * d + 4) * cR * 3 ^ (2 * d) * (W8.latticeSum d).toReal with hAsum
    have hAsum0 : 0 ≤ Asum := by
      have h1 := CompactK10.ballVol_nonneg d
      have h2 : 0 ≤ (W8.latticeSum d).toReal := ENNReal.toReal_nonneg
      positivity
    set X : ℝ := (C₂ + E) * (d + 2) + (cE / (2 * q) + cm') + cm with hX
    have hX0 : 0 ≤ X := by
      have := add_nonneg hC₂0 hE0
      positivity
    set K0 : ℝ := 12 * CPi * Asum with hK0d
    have hK00 : 0 ≤ K0 := mul_nonneg (mul_nonneg (by norm_num) hCp0) hAsum0
    refine ⟨(cZ + X + K0) / 2, fun n S _ _ V K F m κ₀ t side χ b hset x₀ p => ?_⟩
    -- the setting
    have hK := hset.one_lt
    have hK1 : 1 ≤ K := hK.le
    have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
    have h2K : (0 : ℝ) < 2 * K := by linarith
    have hn := hset.mesh
    have hF := hset.level.level
    have hV := hset.level.cellEnv
    have hEnv := hset.level.environment
    set r : ℝ := F.radius β e E K with hr
    set T : ℝ := F.timeBound K M with hT
    set W := F.sideEnv V m κ₀ side with hWd
    have hW : W.IsEnvironment s K F.U := LongRecord.isEnvironment_sideEnv hEnv side
    have hG : W.transpose.IsEnvironment s K F.U :=
      (EnvironmentTranspose.proof d n s S W K F.U hW).1
    have hlaw : W.law = V.law := by rw [hWd]; cases side <;> rfl
    have hGlaw : W.transpose.law = V.law := hlaw
    have hmass : W.mass = m := by rw [hWd]; cases side <;> rfl
    have hGside : W.transpose = F.sideEnv V m κ₀ (!side) := by
      rw [hWd]; cases side <;> rfl
    have : IsProbabilityMeasure V.law := hlaw ▸ hW.isProbabilityMeasure
    have hU : 1 ≤ F.U := hF.one_le
    have hU0 : 0 < F.U := by linarith
    have hUT : F.U ≤ T := by
      have h1 : F.U ≤ 2 * K * F.U := le_mul_of_one_le_left hU0.le h2K1
      have h2 : (1 : ℝ) ≤ 2 * K * F.U := hU.trans h1
      refine h1.trans ?_
      rw [hT, Level.timeBound]
      exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h2 hM1)
    have hT1 : 1 ≤ T := hU.trans hUT
    have hT0 : 0 < T := by linarith
    have hr1 : 1 ≤ r := (LongRecord.one_le_visitVolume hd hstd.threshold hstd.shape
      hstd.one_le_class hstd.radius hn hK hV hF hset.le_time).1
    have hr0 : 0 < r := by linarith
    have hUr : F.U * r ^ 2 ≤ t := hset.le_time
    have htU : F.U ≤ t :=
      (le_mul_of_one_le_right hU0.le (one_le_pow₀ hr1)).trans hUr
    have ht1 : 1 ≤ t := hU.trans htU
    have ht0 : 0 < t := by linarith
    have htT : t ≤ T := hset.time_le
    set rt : ℝ := √(t / F.U) with hrt
    have hrt2 : rt ^ 2 = t / F.U := Real.sq_sqrt (by positivity)
    have hrrt : r ≤ rt := by
      rw [hrt]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hU0, mul_comm]
      exact hUr
    have hrt0 : 0 < rt := hr0.trans_le hrrt
    have hrad : HasRadiusGE (r • F.A) (10 * d) := by
      obtain ⟨-, h, -⟩ := hstd.threshold.one_level β e c E hstd.shape hstd.one_le_class
        hstd.radius n S V K hn hK hV F hF
      intro w
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
        (vecNormSq_nonneg w)) (h w)
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hU (by linarith [hstd.shape.half_lt]))
    have hframe : Frame F.A r rt :=
      ⟨K11.posDef_A hF, K11.transpose_A F, hr1, hrrt, hrad⟩
    have hdetr := hframe.det_pos
    have hdetA : 0 < F.A.det := hframe.posDef.det_pos
    have hdet : (r • F.A).det = r ^ d * F.A.det := by rw [det_smul, Fintype.card_fin]
    have hrad1 : HasRadiusGE (r • F.A) 1 := by
      intro w
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one ?_ 2)
        (vecNormSq_nonneg w)) (hrad w)
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hV1 : 1 ≤ r ^ d * F.A.det := hdet ▸
      LongRecord.one_le_det (hframe.posDef.smul hr0).posSemidef le_rfl hrad1
    set eS : ℝ := F.slopeSq p with heS
    have heS' : vecNormSq (F.A *ᵥ p) = F.U * eS := by
      rw [heS, Level.slopeSq, mul_div_cancel₀ _ hU0.ne']
    have heS0 : 0 ≤ eS := div_nonneg (vecNormSq_nonneg _) hU0.le
    have hpN : vecNormSq p ≤ T * eS := by
      have h1 := hrad p
      have h2 : vecNormSq ((r • F.A) *ᵥ p) = r ^ 2 * (F.U * eS) := by
        rw [← heS', smul_mulVec]
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h3 : (1 : ℝ) ≤ (10 * d) ^ 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        exact one_le_pow₀ (by linarith)
      have h4 : r ^ 2 * (F.U * eS) ≤ T * eS := by
        rw [← mul_assoc, mul_comm (r ^ 2)]
        exact mul_le_mul_of_nonneg_right (hUr.trans htT) heS0
      exact (le_mul_of_one_le_left (vecNormSq_nonneg p) h3).trans (h1.trans (h2 ▸ h4))
    -- the loads corrected at the level of the sample
    have hχ : IsKernel (m₀ + d + 2) χ := hset.kernel
    set bs : BlockVec d := sideLoad side b with hbs
    have hformq : ∀ u : ℝ, F.form (u • bs) ≤ u ^ 2 :=
      form_sideLoad_le F side b hset.form_le
    set b' : Vec d → BlockVec d := CompactK10.testFun χ (r • F.A) x₀ |> fun f v => f v • bs
      with hb'
    have hload' : IsLoadField (m₀ + d + 1) b' :=
      isLoadField_unitLoad hχ hdetr.ne' x₀ bs _
    obtain ⟨Y, hY, hZall⟩ := hload n S V K hn hK hV F hF
    obtain ⟨Z, hZ, -, hbound⟩ := hZall s 0 0 0 F m κ₀ t le_rfl le_rfl hset.level rfl
      (by rw [neg_zero, Real.rpow_zero, one_mul]; exact hUr) ht0
    set PI : (Fin d → ℤ) → ℝ≥0∞ := fun k =>
      patchIntegral F.form (r • F.A) (m₀ + d + 1) b' k with hPI
    have hPIsum : ∑' k, PI k ≤ ENNReal.ofReal (CPi / (r ^ d * F.A.det)) := by
      rw [← hdet]
      exact tsum_patchIntegral_unitLoad_le hd hχ (by omega) hdetr x₀ F.form bs hformq
    set Bbar : Sample d S → ℝ≥0∞ := fun x => 6 * ∑' k, PI k * Z k x with hBbar
    have hBbarm : Measurable Bbar :=
      (Measurable.tsum fun k => (hZ.measurable k).const_mul _).const_mul _
    -- the sum over the starts
    set τ : ℝ := T ^ ε with hτd
    have hτ : 1 ≤ τ := Real.one_le_rpow hT1 hε0.le
    set R : ℝ := 4 * (2 * K) ^ (C₂ + E) * T ^ a with hRd
    have hP1 : 1 ≤ (2 * K) ^ (C₂ + E) := Real.one_le_rpow h2K1 (by linarith)
    have hTa1 : 1 ≤ T ^ a := Real.one_le_rpow hT1 (by positivity)
    have hTaR : T ^ a ≤ R := by
      rw [hRd]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have hR4 : 4 ≤ R := by
      rw [hRd, mul_assoc]
      exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hP1 hTa1)
    have hop : 2 * opNorm (r • F.A) ≤ R := by
      obtain ⟨-, -, -, -, -, h⟩ := htwo β E hstd.shape hstd.radius n S V K hn hK hV F F hF rfl
      have h1 : F.U ^ (β + 1 / 2) ≤ T ^ a := by
        have h2 : β + 1 / 2 ≤ a := by
          have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith [hstd.shape.le_four]
        exact (Real.rpow_le_rpow_of_exponent_le hU h2).trans
          (Real.rpow_le_rpow hU0.le hUT (by positivity))
      have h4 : opNorm (r • F.A) ≤ (2 * K) ^ (C₂ + E) * T ^ a :=
        h.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      rw [hRd, mul_assoc]
      have h5 : 0 ≤ (2 * K) ^ (C₂ + E) * T ^ a := by positivity
      linarith
    set z₀ : Fin d → ℤ := fun i => ⌊x₀ i⌋ with hz₀d
    have hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ R / 2 := by
      intro i
      have h1 := Int.floor_le (x₀ i)
      have h2 := Int.lt_floor_add_one (x₀ i)
      rw [hz₀d, abs_le]
      constructor <;> linarith
    set mbar : Sample d S → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (F.A *ᵥ p)) *
          ∑ w ∈ cellsIn x₀ ((4 * τ * rt) • F.A), ENNReal.ofReal (faceSum w (W.mass x)) +
        ENNReal.ofReal (vecNormSq p * ((d : ℝ) * R ^ 2)) *
          exitSum W t ((τ * rt) • F.A)
            (Finset.Icc (W8.cellBoxLo x₀ R) (W8.cellBoxHi x₀ R)) x +
        ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4) * cR * t ^ (2 * d + 4) *
            (R ^ 2)⁻¹ * 3 ^ (2 * d)) * farSum W z₀ x with hmbar
    have hmbarm : Measurable mbar :=
      (((Finset.measurable_sum _ fun w _ =>
        W8.measurable_ofReal_faceSum_mass hW w).const_mul _).add
          ((measurable_exitSum hW hG t _ _).const_mul _)).add
        ((measurable_farSum hW z₀).const_mul _)
    -- the bound in one sample
    have hsample : ∀ᵐ x ∂V.law,
        ENNReal.ofReal |W.observe F.U p t (F.unitTest r χ x₀ b) x| ^ 2 ≤
          ENNReal.ofReal (2 * t⁻¹) * (Bbar x * mbar x) := by
      have hgood : ∀ᵐ x ∂V.law, W8.GoodSample W s F.U x := hlaw ▸ W8.ae_goodSample hW
      have hadm : ∀ᵐ x ∂V.law, (W.transpose.walk t x).IsAdmissible :=
        hGlaw ▸ LongRecord.ae_isAdmissible hd hG ht0
      filter_upwards [hgood, hadm, hbound, hY.isCorrection, hY.eq_zero]
        with x hx hax hbx hcor hzero
      have hrange : ∀ y, (W.transpose.walk t x).lexpect y (fun l =>
          ENNReal.ofReal (W8.rangeSize y l ^ (2 * d + 4))) ≤
            ENNReal.ofReal (cR * t ^ (2 * d + 4)) := by
        intro y
        have h := hcR n s.k F.U W.rateBound (max s.c 1) (max s.c 1)
          (fun z => (W.field x z).transpose) (W.weights x) (W.mass x) hx.transposed
          hx.transposedMass t ht1 y
        rw [WalkW7.lexpectLifetimes_one] at h
        exact h.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      rw [← Real.norm_eq_abs, ofReal_norm]
      exact sample_le (s := s) (side := side) hd hχ ht1 hframe hτ (by linarith) hop hcR0 hx
        hax x₀ p b (hbx b' hload').1 (fun k => hcor k b' hload')
        (fun k hk => hzero k b' hload' hk) hz₀ hrange
    -- the moment of the energy
    have hZq : ∀ k, lqNorm q (Z k) V.law ≤ ENNReal.ofReal ((2 * K) ^ cZ * T ^ ε) := by
      intro k
      have h := hZ.tame k q ε hq hε0
      rw [mul_one, lossFactor] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
        (Real.rpow_le_rpow hU0.le hUT hε0.le) (Real.rpow_nonneg hU0.le _)
        (Real.rpow_nonneg h2K.le _)))
    have hPI0 : 0 ≤ CPi / (r ^ d * F.A.det) := div_nonneg hCp0 (by linarith)
    have hBq : lqNorm q Bbar V.law ≤ ENNReal.ofReal
        (6 * (CPi / (r ^ d * F.A.det)) * ((2 * K) ^ cZ * T ^ ε)) :=
      energy_moment hq hPI0 hZ.measurable hZq hPIsum
    -- the moment of the sum over the starts
    have hVt1 : 1 ≤ rt ^ d * F.A.det := hV1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr0.le hrrt d) hdetA.le)
    have h0 : ∑ u : FacePlace d n, ∫⁻ x, ENNReal.ofReal (W.mass x (0, u)) *
        (W.transpose.walk t x).prob (0, u) (exitSet ((τ * rt) • F.A) (0, u)) ∂W.law ≤
          ENNReal.ofReal ((2 * K) ^ cE * T ^ (-w₀)) := by
      have h2 := hexit n S V K hn hK F m κ₀ hset.level t hset.le_time htT (!side)
      rw [← hGside, ← hmass, ← hlaw] at h2
      exact h2
    have hmq : lqNorm q mbar V.law ≤ ENNReal.ofReal
        (Asum * (2 * K) ^ X * (τ ^ (d + 2) * (t * eS) * (rt ^ d * F.A.det))) := by
      have hrtA : rt ^ 2 * vecNormSq (F.A *ᵥ p) = t * eS := by
        rw [hrt2, heS']
        field_simp
      have h := starts_moment (E := W) (C₂E := C₂ + E) (a := a) (w₀ := w₀) (cm := cm)
        (cm' := cm') (cE := cE) (cR := cR) hd hframe hrad1 hW hG hq hK1 hτ ht1 htT hT1 heS0
        hVt1 x₀ p z₀ (add_nonneg hC₂0 hE0) hcm0 hcm'0 hcE0 hcR0 ha.symm hw₀ hrtA hpN
        (fun w => by rw [hlaw]; exact hlaw ▸ hcm n S W K F.U hK1 hW w)
        (fun w => by rw [hlaw]; exact hlaw ▸ hcm' n S W K F.U hK1 hW w) h0
      rw [hlaw] at h
      exact h
    -- the conclusion
    refine (lqNorm_le_of_sq_le ENNReal.ofReal_ne_top hBbarm.aemeasurable hmbarm.aemeasurable
      hq hsample).trans ?_
    have hfin := final_arith (K := K) (T := T) (t := t) (τ := τ) (ε := ε) (δ := δ) (e := eS)
      (U := F.U) (r := r) (rt := rt) (detA := F.A.det) (CPi := CPi) (Asum := Asum) (cZ := cZ)
      (X := X) (K0 := K0) (d := d) hK1 hT1 ht0 hr0 hrt0 hU0 hdetA heS0 hrt2 hτd
      (by rw [hε]; field_simp) hε0.le hK0d hK00
    set Y2 : ℝ := eS * (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ) with hY2
    have hY20 : 0 ≤ Y2 := mul_nonneg heS0 (Real.rpow_nonneg (by positivity) _)
    have hb0 : 0 ≤ 6 * (CPi / (r ^ d * F.A.det)) * ((2 * K) ^ cZ * T ^ ε) :=
      mul_nonneg (mul_nonneg (by norm_num) hPI0)
        (mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hT0.le _))
    refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (mul_le_mul' hBq hmq))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
    rw [← ENNReal.ofReal_mul hb0, ← ENNReal.ofReal_mul (by positivity), lossFactor,
      ← ENNReal.ofReal_mul (by positivity)]
    have hnn : 0 ≤ 2 * t⁻¹ * ((6 * (CPi / (r ^ d * F.A.det)) * ((2 * K) ^ cZ * T ^ ε)) *
        (Asum * (2 * K) ^ X * (τ ^ (d + 2) * (t * eS) * (rt ^ d * F.A.det)))) := by
      have h1 : 0 ≤ rt ^ d * F.A.det := by linarith
      have h2 : 0 ≤ τ := by linarith
      have h3 : 0 ≤ Asum * (2 * K) ^ X * (τ ^ (d + 2) * (t * eS) * (rt ^ d * F.A.det)) :=
        mul_nonneg (mul_nonneg hAsum0 (Real.rpow_nonneg h2K.le _))
          (mul_nonneg (mul_nonneg (pow_nonneg h2 _) (mul_nonneg ht0.le heS0)) h1)
      exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 ht0.le)) (mul_nonneg hb0 h3)
    rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt hfin).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨fun q δ => if h : 1 ≤ q ∧ 0 < δ then (main q δ h.1 h.2).choose else 0, ?_⟩
  intro n S _ _ V K F m κ₀ t side χ b hset r T W x₀ p
  refine ⟨?_, fun q δ hq hδ => ?_⟩
  · have hW : W.IsEnvironment s K F.U :=
      LongRecord.isEnvironment_sideEnv hset.level.environment side
    set B := cellsIn x₀ (r • F.A) with hB
    set N : ℕ := B.sup latticeSize with hN
    refine LongRecord.measurable_observe hW F.U p t _ (fun _ => -(N : ℤ)) (fun _ => N) ?_
    intro z hz
    have hF := hset.level.level
    have hr1 : 1 ≤ r := (LongRecord.one_le_visitVolume hd hstd.threshold hstd.shape
      hstd.one_le_class hstd.radius hset.mesh hset.one_lt hset.level.cellEnv hF
      hset.le_time).1
    have hdet : (r • F.A).det ≠ 0 :=
      ((K11.posDef_A hF).smul (one_pos.trans_le hr1)).det_pos.ne'
    refine unitTest_supportedIn F hset.kernel hdet x₀ b z fun hzB => hz ?_
    have h1 : latticeSize z ≤ N := Finset.le_sup (f := latticeSize) hzB
    have h2 : ∀ i, (z i).natAbs ≤ N := fun i =>
      (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans h1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h2 i
      change -(N : ℤ) ≤ z i
      omega
    · have := h2 i
      change z i ≤ (N : ℤ)
      omega
  · have h : 1 ≤ q ∧ 0 < δ := ⟨hq, hδ⟩
    simp only [dite_eq_left h]
    exact (main q δ hq hδ).choose_spec n S V K F m κ₀ t side χ b hset x₀ p

theorem UnitTestSize.proof : UnitTestSize.Stmt :=
  UnitTestSize.proof_of EllipsoidExit.proof

end HDHC
