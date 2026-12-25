module

public import HDHC.Statements.Three.UnitTestVariance
public import HDHC.Statements.Three.LongRecordProjection
public import HDHC.Proofs.Closing.Local
public import HDHC.Proofs.Three.TestMoments
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Three.MassTestVariance.TripRecords
public import HDHC.Proofs.Three.UnitTestVariance.Box
public import HDHC.Proofs.Three.UnitTestVariance.Core

/-!
# The variance of unit tests at finite time

Target `HDHC.UnitTestVariance.Stmt`. The variance is paired with the mark (`MarkPairing`). By
Cauchy-Schwarz one factor is the second moment of the mark, which is at most the total cost of the
observation. The other one is the projection of the test on the record of the walk where the path
reaches the data: on the paths that stay in the ellipsoid of their start this is
`LongRecordProjection`, and the other paths have a small mass (`EllipsoidExit` near the data, the
range of the walk far from them).

`LongRecordProjection` is a hypothesis; `EllipsoidExit` and `TestMoments` are proved.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open H5 CompactK2

/-- AC18d(2), from `LongRecordProjection`. -/
theorem UnitTestVariance.proof_of (hL : LongRecordProjection.Stmt) : UnitTestVariance.Stmt := by
  intro d 𝔟 E₀ β e m₀ c E M hstd s δ hδ
  have hX : EllipsoidExit.Stmt := EllipsoidExit.proof
  have hTM : TestMoments.Stmt := TestMoments.proof
  have hd := hstd.three_le
  have hd1 : 1 ≤ d := by omega
  have hc := hstd.one_le_class
  have hEc := hstd.radius
  have hM1 := hstd.one_le_range
  obtain ⟨δ', hδ'⟩ : ∃ x : ℝ, x = min (δ / 2) 1 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by
    rw [hδ']
    exact lt_min (by linarith) one_pos
  have hδ'1 : δ' ≤ 1 := hδ' ▸ min_le_right _ _
  have hδ'2 : 4 * δ' ≤ 2 * δ := by
    have : δ' ≤ δ / 2 := hδ' ▸ min_le_left _ _
    linarith
  obtain ⟨Cb, hCb, hbounds⟩ := CompactK12.exists_level_bounds LevelDecay.proof d 𝔟 c hd hc
  obtain ⟨profc, hcost⟩ := CompactK12.exists_totalCost_profile LowerLevelLoads.proof
    LevelDecay.proof d 𝔟 E₀ β e m₀ hd hstd.compare hstd.threshold hstd.shape hstd.two_le
    hstd.compact c E hc hEc s 0 0 le_rfl
  obtain ⟨Cc, hCc⟩ : ∃ x : ℝ, x = |profc 1 δ'| := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := hCc ▸ abs_nonneg _
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = 2 * Cb + 2 * d + 10 := ⟨_, rfl⟩
  have hK10 : 2 ≤ K1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨CL, hCL0, hLR⟩ := hL d 𝔟 E₀ β e m₀ hd hstd.compare hstd.threshold hstd.shape
    hstd.two_le hstd.compact s c E M (K1 + 3) δ' (max s.k 1) hc hEc hM1 (by linarith) hδ'0
    (le_max_left _ _) (le_max_right _ _)
  obtain ⟨C8, hC80, hT8⟩ := hTM d 𝔟 E₀ β e (m₀ + d + 2) s c E M 8 hd hstd.compare hstd.threshold
    hstd.shape hc hEc hM1 (by norm_num)
  obtain ⟨Cm, hCm0, hmass2⟩ := LongRecord.exists_mass_moment d s 0 le_rfl
  obtain ⟨w', hw'⟩ : ∃ x : ℝ, x = Cm / 4 + 2 * C8 + 1 := ⟨_, rfl⟩
  have hw'0 : 0 < w' := by linarith
  obtain ⟨mm, hmm⟩ : ∃ m : ℕ, m = ⌈2 * (d : ℝ) + 2 + Cm / 2 + w'⌉₊ := ⟨_, rfl⟩
  have hmm' : 2 * (d : ℝ) + 2 + Cm / 2 + w' ≤ mm := hmm ▸ Nat.le_ceil _
  obtain ⟨w₀, hw₀⟩ : ∃ x : ℝ, x = 2 * (K1 * (d + 2) + w') := ⟨_, rfl⟩
  have hw₀0 : 0 < w₀ := by
    have : 0 ≤ K1 * (d + 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  obtain ⟨Cx, hCx0, hExit⟩ := hX d 𝔟 E₀ β e m₀ hd hstd.compare hstd.threshold hstd.shape
    hstd.two_le hstd.compact s c E M δ' w₀ hc hEc hM1 hδ'0 hw₀0
  obtain ⟨cr, hcr⟩ := (WalkRange.proof d 1 hd1).1 (2 * (mm + 2 * d + 2))
  obtain ⟨cr', hcr'⟩ : ∃ x : ℝ, x = max cr 0 := ⟨_, rfl⟩
  have hcr'0 : 0 ≤ cr' := hcr' ▸ le_max_right _ _
  -- the numerical constants
  obtain ⟨A1, hA1⟩ : ∃ x : ℝ, x = 5 ^ d * 9 := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  obtain ⟨A2, hA2⟩ : ∃ x : ℝ, x = √cr' * 2 ^ (mm + 2 * d + 2) * 8 * 2 ^ (2 * d) *
      (W8.latticeSum d).toReal := ⟨_, rfl⟩
  have hA20 : 0 ≤ A2 := by
    rw [hA2]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  obtain ⟨A3, hA3⟩ : ∃ x : ℝ, x = (2 * d + 2) ^ 2 + 16 * d ^ 2 * (A1 + A2) := ⟨_, rfl⟩
  have hA30 : 0 ≤ A3 := by
    rw [hA3]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (add_nonneg hA10 hA20))
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = 2 * Cb + CL + Cm + 2 * C8 + Cx := ⟨_, rfl⟩
  have hX10 : 0 ≤ X1 := by linarith
  refine ⟨(X1 + Cc) / 2 + (⌈2 * A3⌉₊ : ℝ),
    add_nonneg (div_nonneg (by linarith) zero_le_two) (Nat.cast_nonneg _), ?_⟩
  intro n S _ _ V K F m κ₀ t side χ b hset r T l hrl hlT hUl x₀ p W
  have hW : W = F.sideEnv V m κ₀ side := rfl
  clear_value W
  have hn := hset.mesh
  have hK := hset.one_lt
  have hlev := hset.level
  have hle := hset.le_time
  have htT : t ≤ T := hset.time_le
  have hχ := hset.kernel
  have hF := hlev.level
  have hV := hlev.cellEnv
  -- the basic numbers
  obtain ⟨hr1, hH1⟩ := LongRecord.one_le_visitVolume hd1 hstd.threshold hstd.shape hc hEc hn hK
    hV hF hle
  change 1 ≤ r at hr1
  change 1 ≤ F.visitVolume r t at hH1
  obtain ⟨H, hH⟩ : ∃ x : ℝ, x = F.visitVolume r t := ⟨_, rfl⟩
  rw [← hH] at hH1 ⊢
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hr0 : 0 < r := by linarith
  have hl1 : 1 ≤ l := hr1.trans hrl
  have hl0 : 0 < l := by linarith
  have ht₀1 : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU1 (one_le_pow₀ hr1)
  have ht1 : 1 ≤ t := ht₀1.trans hle
  have ht0 : 0 < t := by linarith
  have hUt : F.U ≤ t :=
    (le_mul_of_one_le_right hU0.le (one_le_pow₀ hr1 (n := 2))).trans hle
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = 2 * K := ⟨_, rfl⟩
  have hP2 : 2 ≤ P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hPU : 1 ≤ P * F.U := one_le_mul_of_one_le_of_one_le hP1 hU1
  have hTdef : T = (P * F.U) ^ M := by rw [hP]; rfl
  have hPUT : P * F.U ≤ T := by
    rw [hTdef]
    exact Real.self_le_rpow_of_one_le hPU hM1
  have hPT : P ≤ T := (le_mul_of_one_le_right hP0.le hU1).trans hPUT
  have hUT : F.U ≤ T := (le_mul_of_one_le_left hU0.le hP1).trans hPUT
  have hT2 : 2 ≤ T := hP2.trans hPT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = P ^ Cb := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := hκ ▸ Real.one_le_rpow hP1 hCb
  have hκ0 : 0 < κ := by linarith
  have hκT : κ ≤ T ^ Cb := hκ ▸ Real.rpow_le_rpow hP0.le hPT hCb
  -- the matrix of the level
  have hApd := CompactK12.posDef_levelA hF
  have hAdet : F.A.det ≠ 0 := hApd.det_pos.ne'
  have hsym : F.Aᵀ = F.A := by
    have h := hApd.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hb1, hb2, -⟩ := hbounds n S V K hn hK hV F hF
  rw [← hP, ← hκ] at hb1 hb2
  obtain ⟨hAinv, hAv⟩ := eLen_level hAdet hκ1 hU0.le hb1 hb2
  obtain ⟨-, -, hLpd, -, hLrad⟩ := CompactK12.posDef_and_radius hd1 hstd.threshold hstd.shape hc
    hEc hn hK hV hF hrl
  have hVl1 : 1 ≤ (l • F.A).det := LongRecord.one_le_det hLpd.posSemidef le_rfl hLrad
  obtain ⟨Vl, hVl⟩ : ∃ x : ℝ, x = (l • F.A).det := ⟨_, rfl⟩
  have hVl' : l ^ d * F.A.det = Vl := by rw [hVl, det_smul, Fintype.card_fin]
  rw [← hVl] at hVl1
  have hVl0 : 0 < Vl := by linarith
  -- the environments
  have hE : W.IsEnvironment s K F.U := by
    rw [hW]
    exact LongRecord.isEnvironment_sideEnv hlev.environment side
  have hE' : W.transpose.IsEnvironment s K F.U :=
    (EnvironmentTranspose.proof d n s S W K F.U hE).1
  have htr : W.transpose = F.sideEnv V m κ₀ (!side) := by
    rw [hW]
    cases side <;> rfl
  have hWlaw : W.law = V.law := by
    rw [hW]
    exact CompactK12.sideEnv_law side
  have hWmass : W.mass = m := by
    rw [hW]
    cases side <;> rfl
  have hWprob := hE.isProbabilityMeasure
  have hmm : ∀ y, Measurable fun x => W.mass x y := (W8.isMeasurableEnv hE).mass
  have hm0 : ∀ᵐ x ∂W.law, ∀ y, 0 ≤ W.mass x y :=
    (W8.ae_goodSample hE).mono fun x hx y => hx.mass_nonneg y
  have hfin : W.slopeEnergy p t < ∞ := by
    obtain ⟨c0, cq, h0⟩ := AffineEnvironment.proof d s hd1
    obtain ⟨-, -, -, -, -, -, hfin, -, -⟩ := h0 n S W K F.U hK.le hU1 hE p t ht1
    exact hfin
  obtain ⟨et, het⟩ : ∃ x : ℝ, x = (W.slopeEnergy p t).toReal := ⟨_, rfl⟩
  have het0 : 0 ≤ et := het ▸ ENNReal.toReal_nonneg
  have hEt : W.slopeEnergy p t = ENNReal.ofReal et := by
    rw [het, ENNReal.ofReal_toReal hfin.ne]
  obtain ⟨es, hes⟩ : ∃ x : ℝ, x = F.slopeSq p := ⟨_, rfl⟩
  have hAp : vecNormSq (F.A *ᵥ p) = es * F.U := by
    rw [hes, Level.slopeSq, div_mul_cancel₀ _ hU0.ne']
  have hes0 : 0 ≤ es := by
    rw [hes, Level.slopeSq, vecNormSq_eq_eLen_sq]
    exact div_nonneg (sq_nonneg _) hU0.le
  -- the data
  obtain ⟨ψ, hψ⟩ : ∃ f : (Fin d → ℤ) → ℝ,
      f = fun z => Vl⁻¹ * χ ((l • F.A)⁻¹ *ᵥ (x₀ - intVec z)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ f : (Fin d → ℤ) → Vec d, f = fun z => ψ z • b.1 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ f : (Fin d → ℤ) → Vec d, f = fun z => ψ z • b.2 := ⟨_, rfl⟩
  have ho : F.unitTest l χ x₀ b = Observation.flux a c' := by
    simp only [Level.unitTest, hVl', ha, hc', hψ]
  have hostd : F.unitTest l χ x₀ b = testFlux (sampleWeight χ (l • F.A) x₀) b := by
    rw [ho, ha, hc', hψ, hVl]
    rfl
  have hψA : ∀ z, ψ z ≠ 0 → eLen (F.A⁻¹ *ᵥ (x₀ - intVec z)) ≤ l := fun z hz => by
    rw [hψ] at hz
    exact eLen_inv_le_of_weight_ne hAdet hl0 hχ.support (right_ne_zero_of_mul hz)
  have hψB : ∀ z, ψ z ≠ 0 → eLen (x₀ - intVec z) ≤ κ * √F.U * l := fun z hz => by
    have h2 := hAv (F.A⁻¹ *ᵥ (x₀ - intVec z))
    rw [mulVec_mulVec, mul_nonsing_inv _ hAdet.isUnit, one_mulVec] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hψA z hz)
      (mul_nonneg hκ0.le (Real.sqrt_nonneg _)))
  obtain ⟨Sp, hψSp, hSpψ, hSpR⟩ := exists_support ψ x₀ hψB
  obtain ⟨z₀, hz₀⟩ : ∃ z : Fin d → ℤ, z = fun i => ⌊x₀ i⌋ := ⟨_, rfl⟩
  rw [← hz₀] at hSpR
  have hac : ∀ z ∉ Sp, a z = 0 ∧ c' z = 0 := fun z hz => by
    have h : ψ z = 0 := by
      by_contra h
      exact hz (hψSp z h)
    simp only [ha, hc', h, zero_smul, and_self]
  -- the box
  obtain ⟨D, hD⟩ : ∃ N : ℕ, N = ⌈T ^ K1⌉₊ := ⟨_, rfl⟩
  have hTK1 : 1 ≤ T ^ K1 := Real.one_le_rpow hT1 (by linarith)
  have hDlow : T ^ K1 ≤ D := hD ▸ Nat.le_ceil _
  have hDup : (D : ℝ) ≤ 2 * T ^ K1 := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hTK1)
    rw [← hD] at h
    linarith
  have hRsD := support_radius_le (κ := κ) (U := F.U) (l := l) (Cb := Cb) (K1 := K1) (D := D) hT2
    hκ0.le hκT hCb hU1 hUT hl0.le hlT (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith) hDlow
  obtain ⟨lo, hlo⟩ : ∃ f : Fin d → ℤ, f = fun i => z₀ i - (D : ℤ) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ f : Fin d → ℤ, f = fun i => z₀ i + (D : ℤ) := ⟨_, rfl⟩
  have hmemD : ∀ z : Fin d → ℤ, latticeSize (z - z₀) ≤ D → z ∈ Finset.Icc lo hi := by
    intro z hz
    rw [hlo, hhi]
    exact mem_box_of_latticeSize_le hz
  have hsupp : (Observation.flux a c').SupportedIn (Set.Icc lo hi) := by
    intro z hz
    refine hac z fun h => hz ?_
    exact Finset.mem_Icc.1 (hmemD z ((hSpR z h).trans (by omega)))
  have hside : ∀ i, (hi i : ℝ) - lo i + 1 ≤ T ^ (K1 + 3) := by
    intro i
    have h1 : (hi i : ℝ) - lo i + 1 = 2 * D + 1 := by
      rw [hlo, hhi]
      push_cast
      ring
    have h2 := eight_mul_rpow_le (a := K1) (b := K1 + 3) hT2 le_rfl
    rw [h1]
    linarith
  -- the records
  obtain ⟨Ξ, mΞ, ν, hν, Pr, path, hRW, hRE⟩ := exists_trip_records hE' ht₀1 hle
  -- the test
  have hFm : Measurable (W.observe F.U p t (Observation.flux a c')) :=
    LongRecord.measurable_observe hE F.U p t _ lo hi hsupp
  have hFL : MemLp (W.observe F.U p t (Observation.flux a c')) 2 W.law :=
    W8.memLp_observe AffineEnvironment.proof hd1 hE hK.le hU1 p ht1
      (o := Observation.flux a c') (B := Sp) fun z hz => hac z hz
  obtain ⟨G, hG⟩ : ∃ f : Sample d S → ℝ, f = fun x =>
      W.observe F.U p t (Observation.flux a c') x -
        ∫ x', W.observe F.U p t (Observation.flux a c') x' ∂W.law := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact hFm.sub measurable_const
  have hvar : evariance (W.observe F.U p t (F.unitTest l χ x₀ b)) V.law =
      ENNReal.ofReal (∫ x, G x ^ 2 ∂W.law) := by
    rw [ho, ← hWlaw, ← hFL.ofReal_variance_eq, variance_eq_integral hFm.aemeasurable, hG]
  -- the total cost of the test
  obtain ⟨Lc, hLc⟩ : ∃ x : ℝ, x = P ^ Cc * T ^ δ' := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by
    rw [hLc]
    exact mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _)
  have htotal : ∫⁻ x, W.totalCost F.U t (Observation.flux a c') x ∂W.law ≤
      ENNReal.ofReal (Lc * Vl⁻¹) := by
    have hchain : IsChainBelow V 𝔟.compare c 0 F F := rfl
    have hform : F.form (b.1, CompactK12.sideSign side • b.2) ≤ 1 := by
      have h := hset.form_le
      cases side
      · simpa [Level.sideForm, CompactK12.sideSign] using h
      · simpa [Level.sideForm, CompactK12.sideSign] using h
    have hat : (2 * K) ^ (-(0 : ℝ)) * (F.U * F.radius β e E K ^ 2) ≤ t := by
      rw [neg_zero, Real.rpow_zero, one_mul]
      exact hle
    have h2 := hcost n S V K hn hK F F hF m κ₀ hlev hchain l χ x₀ hrl hχ side b hform t hUt hat
      1 δ' le_rfl hδ'0
    rw [← hostd, ho, ← hVl, ← hW, ← hWlaw] at h2
    have h4 : ∀ f : Sample d S → ℝ≥0∞, lqNorm 1 f W.law = ∫⁻ x, f x ∂W.law := fun f => by
      simp [lqNorm]
    rw [h4] at h2
    refine h2.trans ?_
    rw [lossFactor, ← hP, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _)
      (Real.rpow_nonneg ht0.le _))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hVl0.le))
    rw [hLc]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hP1 (hCc ▸ le_abs_self _))
      (Real.rpow_le_rpow ht0.le htT hδ'0.le) (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg hP0.le _)
  -- the projection of the test on the record, near the data
  obtain ⟨LL, hLL⟩ : ∃ x : ℝ, x = P ^ CL * T ^ δ' := ⟨_, rfl⟩
  have hLL0 : 0 ≤ LL := by
    rw [hLL]
    exact mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _)
  have htest : F.IsTest side (m₀ + d + 2) r T t (Observation.flux a c') Vl⁻¹ := by
    rw [← ho, ← hVl']
    exact .unit l χ x₀ b hrl hlT hχ hset.form_le
  have hmain : ∑ z ∈ Finset.Icc lo hi, ∑ a : FacePlace d n,
      ∫⁻ q, ENNReal.ofReal (W.mass q.2 (z, a) * ((ν.prod W.law)[fun q => G q.2 |
        MeasurableSpace.comap (Pr (z, a)).recordMap inferInstance]) q ^ 2) ∂ν.prod W.law ≤
      ENNReal.ofReal (LL * (Vl⁻¹ * H ^ 2) * et) := by
    have hRW' : ∀ y, RecordsWalk ν ((F.sideEnv V m κ₀ (!side)).walk (F.U * r ^ 2))
        (fun y' => latticeBox (max s.k 1) y'.1) (tripLaw (F.U * r ^ 2 / t)) y (Pr y) (path y) := by
      rw [← htr]
      exact hRW
    have h := hLR n S V K hn hK F m κ₀ hlev t hle htT side (!side) (Observation.flux a c')
      Vl⁻¹ htest lo hi hside hsupp p Ξ ν Pr path hRW' 
    rw [← hW, ← hWlaw, ← hWmass, ← hH] at h
    simp only [hG]
    refine h.trans (le_of_eq ?_)
    rw [hEt, lossFactor, ← hP, ← hTdef, ← hLL, ← ENNReal.ofReal_mul hLL0,
      ← ENNReal.ofReal_mul (mul_nonneg hLL0 (mul_nonneg (inv_nonneg.2 hVl0.le) (sq_nonneg _)))]
  -- the moments of the test
  obtain ⟨N8, hN8⟩ : ∃ x : ℝ, x = 4 * (P * T) ^ (2 * C8) * (et * Vl⁻¹) := ⟨_, rfl⟩
  have hPT1 : 1 ≤ P * T := one_le_mul_of_one_le_of_one_le hP1 hT1
  have hN80 : 0 ≤ N8 := by
    rw [hN8]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg het0 (inv_nonneg.2 hVl0.le))
  have hG8 : ∫⁻ x, ‖G x‖ₑ ^ 8 ∂W.law ≤ ENNReal.ofReal N8 ^ 4 := by
    have h := hT8 n S V K hn hK F m κ₀ hlev t hle htT side (Observation.flux a c') Vl⁻¹ htest p
    dsimp only at h
    rw [← hW, ← hWlaw, ← hP, ← hTdef, hEt] at h
    have h' := lintegral_centred_pow_le W.law _ hFm hP0 hT0 het0 (inv_nonneg.2 hVl0.le) h
    rw [hN8, hG]
    exact h'
  have hGi4 : Integrable (fun x => G x ^ 4) W.law :=
    integrable_pow_four_of_lintegral W.law G hGm (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hG8
  -- the mass of the bad paths
  obtain ⟨M2, hM2⟩ : ∃ x : ℝ, x = (P * T) ^ Cm := ⟨_, rfl⟩
  have hM20 : 0 ≤ M2 := by
    rw [hM2]
    exact Real.rpow_nonneg (by linarith) _
  have hface : ∀ z : Fin d → ℤ,
      ∫⁻ x, ENNReal.ofReal (faceSum z (W.mass x)) ^ 2 ∂W.law ≤ ENNReal.ofReal M2 := by
    intro z
    have h := hmass2 n S W K F.U T hE hK.le hT1 z z (fun i => by simp)
    simp only [Finset.Icc_self, Finset.sum_singleton] at h
    rw [← hP] at h
    rwa [hM2]
  obtain ⟨L, hLdef⟩ : ∃ A : Mat d, A = (T ^ δ' * √(t / F.U)) • F.A := ⟨_, rfl⟩
  -- the exit from the ellipsoid
  obtain ⟨Sb, hSb⟩ : ∃ x : ℝ, x = (A1 + A2) * P ^ ((Cx + Cm) / 2) * T ^ (-w') := ⟨_, rfl⟩
  have hSb0 : 0 ≤ Sb := by
    rw [hSb]
    exact mul_nonneg (mul_nonneg (add_nonneg hA10 hA20) (Real.rpow_nonneg hP0.le _))
      (Real.rpow_nonneg hT0.le _)
  have hexit : ∑' z : Fin d → ℤ, ENNReal.ofReal ((1 + (latticeSize (z - z₀) : ℝ)) ^ 2) *
      cellBad W.transpose t Sp L z ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal Sb := by
    have hnear : ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (W.transpose.mass x (0, a)) *
        (W.transpose.walk t x).prob (0, a) {l | Leaves L (0, a) l} ∂W.transpose.law ≤
        ENNReal.ofReal (P ^ Cx * T ^ (-w₀)) := by
      have h := hExit n S V K hn hK F m κ₀ hlev t hle htT (!side)
      rw [← htr, ← hP, ← hTdef] at h
      rw [← hWlaw, ← hWmass] at h
      rw [hLdef]
      exact h
    have hrange : ∀ᵐ x ∂W.transpose.law, ∀ y, (W.transpose.walk t x).lexpect y (fun l =>
        ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst y l).ncard +
          Metric.diam (WalkPath.visited Prod.fst y l)) ^ (2 * (mm + 2 * d + 2)))) ≤
        ENNReal.ofReal (cr' * t ^ (2 * (mm + 2 * d + 2))) := by
      filter_upwards [hE'.isNetworkField, hE'.isSpeedMass] with x h1 h2 y
      have h := hcr n s.k F.U W.transpose.rateBound s.c s.c (W.transpose.field x)
        (W.transpose.weights x) (W.transpose.mass x) h1 h2 t ht1 y
      rw [WalkW7.lexpectLifetimes_one] at h
      refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
        (pow_nonneg ht0.le _)))
      exact hcr' ▸ le_max_left _ _
    rw [hSb]
    exact sum_exit_le hE (Rs := ⌈κ * √F.U * l⌉₊ + 2) (D := D) (mm := mm) (P := P) (T := T)
      (Cx := Cx) (Cm := Cm) (K1 := K1) (w' := w') (w₀ := w₀) (cr := cr') (M2 := M2) (A1 := A1)
      (A2 := A2) hP1 hT1 hCx0 hCm0 hK10 hDlow hDup hcr'0 hM2 ht1 htT hA1 hA2 hw₀ hmm' hRsD hSpR
      hnear hface hrange
  -- the second factor
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = T ^ δ' * √(t / F.U) := ⟨_, rfl⟩
  have hTδ1 : 1 ≤ T ^ δ' := Real.one_le_rpow hT1 hδ'0.le
  have hlρ : l ≤ ρ := by
    have h1 : l ≤ √(t / F.U) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hU0, mul_comm]
      exact hUl
    rw [hρ]
    exact h1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hTδ1)
  have hρ1 : 1 ≤ ρ := hl1.trans hlρ
  obtain ⟨Φ2, hΦ2⟩ : ∃ x : ℝ, x = es * F.U * ((2 * d + 2) * κ * ρ) ^ 2 := ⟨_, rfl⟩
  have hΦ20 : 0 ≤ Φ2 := by
    rw [hΦ2]
    exact mul_nonneg (mul_nonneg hes0 hU0.le) (sq_nonneg _)
  obtain ⟨Ψ, hΨ⟩ : ∃ x : ℝ, x = κ * (es * F.U) * (2 * d) ^ 2 := ⟨_, rfl⟩
  have hΨ0 : 0 ≤ Ψ := by
    rw [hΨ]
    exact mul_nonneg (mul_nonneg hκ0.le (mul_nonneg hes0 hU0.le)) (sq_nonneg _)
  have hf_all : ∀ y : Contact d n,
      vecDot p (y.point - x₀) ^ 2 ≤ Ψ * (1 + (latticeSize (y.1 - z₀) : ℝ)) ^ 2 := by
    intro y
    have h9 : vecNormSq p ≤ κ * (es * F.U) := hAp ▸ hb1 p
    rw [hΨ, hz₀]
    exact sq_slope_le hd1 p x₀ h9 y
  have hf_in : ∀ (y : Contact d n) (w : List (WalkStep (Fin d → ℤ) (Contact d n))),
      Reaches Sp y w → ¬Leaves L y w →
      vecDot p (y.point - x₀) ^ 2 ≤ Φ2 ∧ y.1 ∈ Finset.Icc lo hi := by
    intro y w hreach hstay
    have hL' : L = ρ • F.A := by rw [hLdef, hρ]
    rw [hL'] at hstay
    obtain ⟨h1, h2⟩ := sq_slope_inside hd1 hAdet hsym hκ1 hρ1 hlρ hAinv hAv
      (Sp := Sp) (x₀ := x₀) (fun z hz => hψA z (hSpψ z hz)) p hAp.le hreach hstay
    refine ⟨by rw [hΦ2]; exact h1, hmemD _ ?_⟩
    rw [hz₀]
    exact latticeSize_le_box hT2 hκ0.le hκT hCb hU1 ht1 htT hδ'1 hρ hK1 hDlow h2
  -- the conclusion
  have hA0 : 0 ≤ LL * (Vl⁻¹ * H ^ 2) * et :=
    mul_nonneg (mul_nonneg hLL0 (mul_nonneg (inv_nonneg.2 hVl0.le) (sq_nonneg _))) het0
  have hfinal := sq_variance_le (t := t) hE hd1 hK.le hU1 ht1 p x₀ a c' Sp hac ν Pr path hRE G hGm
    hFL (fun x => by rw [hG]) L (Finset.Icc lo hi) z₀ (Q := Lc * Vl⁻¹)
    (A := LL * (Vl⁻¹ * H ^ 2) * et) (N := N8) (M2 := M2) (Sb := Sb) (Φ := Φ2) (Ψ := Ψ)
    (mul_nonneg hLc0 (inv_nonneg.2 hVl0.le)) hA0 hN80 hM20 hSb0 hΦ20 hΨ0 htotal hmain hG8 hface
    hexit hf_all hf_in
  obtain ⟨Vr, hVr⟩ : ∃ x : ℝ, x = ∫ x, G x ^ 2 ∂W.law := ⟨_, rfl⟩
  rw [← hVr] at hfinal
  obtain ⟨Y1, hY1⟩ : ∃ x : ℝ, x = Φ2 * (LL * (Vl⁻¹ * H ^ 2) * et) +
      Ψ * (M2 ^ (1 / 4 : ℝ) * N8) * Sb := ⟨_, rfl⟩
  rw [← hY1] at hfinal
  have hY1le : Y1 ≤ A3 * P ^ X1 * (T ^ δ') ^ 3 * (es * t * et * Vl⁻¹ * H ^ 2) := by
    rw [hY1, hΦ2, hρ, hLL, hΨ, hM2, hN8, hSb]
    exact second_numbers (d := d) hP1 hT1 hU0 hUT ht1 hκ hes0 het0 hVl0 hH1 hCb hCL0 hCm0 hC80
      hCx0 hw' hX1 hTδ1 hA10 hA20 hA3
  have hfinal' : Vr ^ 2 ≤ (t⁻¹) ^ 2 * ((2 * t * (P ^ Cc * T ^ δ') * Vl⁻¹) * Y1) := by
    refine hfinal.trans_eq ?_
    rw [hLc]
    ring
  have hVR := final_numbers hP2 hT1 ht0 hes0 het0 hVl0 (zero_le_one.trans hH1) hδ'2 hY1le hfinal'
  have hrhs : lossFactor K T ((X1 + Cc) / 2 + (⌈2 * A3⌉₊ : ℝ)) δ *
        ENNReal.ofReal (H / Vl) * (ENNReal.ofReal es * W.slopeEnergy p t) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (P ^ ((X1 + Cc) / 2 + (⌈2 * A3⌉₊ : ℝ)) * T ^ δ * (H * Vl⁻¹) *
        √(es * et)) := by
    have hPX : 0 ≤ P ^ ((X1 + Cc) / 2 + (⌈2 * A3⌉₊ : ℝ)) * T ^ δ :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _)
    have hHV : 0 ≤ H * Vl⁻¹ := mul_nonneg (zero_le_one.trans hH1) (inv_nonneg.2 hVl0.le)
    rw [hEt, lossFactor, ← hP, ← ENNReal.ofReal_mul hes0,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hes0 het0) (by norm_num), ← Real.sqrt_eq_rpow,
      div_eq_mul_inv H Vl, ← ENNReal.ofReal_mul hPX, ← ENNReal.ofReal_mul (mul_nonneg hPX hHV)]
  rw [hvar, ← hVr, hVl', ← hes, hrhs]
  exact ENNReal.ofReal_le_ofReal hVR

end HDHC
