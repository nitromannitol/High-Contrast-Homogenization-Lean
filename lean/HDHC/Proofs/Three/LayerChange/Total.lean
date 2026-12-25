module

public import HDHC.Proofs.Three.LayerChange.Far
public import HDHC.Proofs.Three.LayerChange.Middle
public import HDHC.Proofs.Three.LayerChange.Parts

/-!
# The sum of the square roots of the mean local costs of a unit test, assembled

Helper for node AC19c. `LocalMeasurement` enters as an argument.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

open CompactK2

/-- `Σ_z (E Φ_z)^{1/2} ≲_T (V_r / V_S)^{1/2}` for the weighted local costs `Φ_z` of a unit test at
the length of the level. -/
theorem exists_sum_cost_le (h17 : LocalMeasurement.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (c E M : ℝ) (hstd : IsStandard d 𝔟 E₀ β e m₀ c E M)
    (s : WalkConst) (kE : ℕ) {cE : ℝ} (hcE : 1 ≤ cE) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ)
      (side : Bool) (χ : Vec d → ℝ) (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b → ∀ x₀ : Vec d,
      ∑' z, (∫⁻ x, W8.weighted (F.sideEnv V m κ₀ side) kE (2 * cE)
          ((F.unitTest (F.radius β e E K) χ x₀ b).cost (F.sideEnv V m κ₀ side).rateBound F.U t
            ((F.sideEnv V m κ₀ side).field x) ((F.sideEnv V m κ₀ side).mass x)) x z
          ∂(F.sideEnv V m κ₀ side).law) ^ (1 / 2 : ℝ) ≤
        lossFactor K (F.timeBound K M) C δ *
          ENNReal.ofReal (√((t / (F.U * F.radius β e E K ^ 2)) ^ (d / 2 : ℝ))) := by
  have hd := hstd.three_le
  have hd1 : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < d := by linarith
  have hc := hstd.one_le_class
  have hEc := hstd.radius
  have hM1 := hstd.one_le_range
  obtain ⟨δ₀, hδ₀⟩ : ∃ x : ℝ, x = min (δ / d) 1 := ⟨_, rfl⟩
  have hδ00 : 0 < δ₀ := hδ₀ ▸ lt_min (div_pos hδ hd0) one_pos
  have hδ01 : δ₀ ≤ 1 := hδ₀ ▸ min_le_right _ _
  obtain ⟨δL, hδL⟩ : ∃ x : ℝ, x = min (δ / 4) 1 := ⟨_, rfl⟩
  have hδL0 : 0 < δL := hδL ▸ lt_min (by linarith) one_pos
  have hδL1 : δL ≤ 1 := hδL ▸ min_le_right _ _
  have hδsum : (d : ℝ) * δ₀ / 2 + 2 * δL ≤ δ := by
    have h1 : δ₀ ≤ δ / d := hδ₀ ▸ min_le_left _ _
    have h2 : δL ≤ δ / 4 := hδL ▸ min_le_left _ _
    rw [le_div_iff₀ hd0] at h1
    linarith
  have hδLδ : δL ≤ δ := by
    have h2 : δL ≤ δ / 4 := hδL ▸ min_le_left _ _
    linarith
  obtain ⟨aE, haE⟩ : ∃ x : ℝ, x = 2 * cE := ⟨_, rfl⟩
  have haE1 : 1 ≤ aE := by linarith
  have haE0 : 0 ≤ aE := by linarith
  obtain ⟨Cb, hCb, hbounds⟩ := CompactK12.exists_level_bounds LevelDecay.proof d 𝔟 c hd hc
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = max s.c 1 := ⟨_, rfl⟩
  have hc11 : 1 ≤ c1 := hc1 ▸ le_max_right _ _
  have hsc : s.c ≤ c1 := hc1 ▸ le_max_left _ _
  obtain ⟨cA, hcA1, hAF⟩ := AdjointFar.proof d (8 * d + 1) s.k c1 (by omega) (by omega) hc11
  obtain ⟨profc, hcost⟩ := CompactK12.exists_totalCost_profile LowerLevelLoads.proof
    LevelDecay.proof d 𝔟 E₀ β e m₀ hd hstd.compare hstd.threshold hstd.shape hstd.two_le
    hstd.compact c E hc hEc s 0 0 le_rfl
  obtain ⟨cz, hcz⟩ : ∃ x : ℝ, x = |profc 2 δL| := ⟨_, rfl⟩
  have hcz0 : 0 ≤ cz := hcz ▸ abs_nonneg _
  obtain ⟨cw, hcw⟩ := W8.lintegral_wsum_rpow d kE s (q := 2 * aE) (by linarith)
  -- the lengths
  obtain ⟨K1, hK1⟩ : ∃ x : ℝ, x = Cb + 5 := ⟨_, rfl⟩
  have hK15 : 5 ≤ K1 := by linarith
  obtain ⟨N0, hN0⟩ : ∃ N : ℕ, N = 2 * (kE + 4) + 2 * ⌈cA⌉₊ := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N : ℕ, N = 2 * N0 + 2 * kE + 5 := ⟨_, rfl⟩
  obtain ⟨bL, hbL⟩ : ∃ x : ℝ, x = d * (N2 + K1) := ⟨_, rfl⟩
  have hbL1 : 1 ≤ bL := by
    rw [hbL]
    have : (0 : ℝ) ≤ N2 := Nat.cast_nonneg _
    exact one_le_mul_of_one_le_of_one_le hd' (by linarith)
  obtain ⟨cL, qL, hL⟩ := LossMoments.proof d s aE bL 2 4 δL hd1 haE1 hbL1 one_lt_two
    (by norm_num) hδL0
  obtain ⟨cL', hcL'⟩ : ∃ x : ℝ, x = |cL| := ⟨_, rfl⟩
  have hcL0 : 0 ≤ cL' := hcL' ▸ abs_nonneg _
  -- the middle region
  obtain ⟨qm, hqm⟩ : ∃ x : ℝ, x = 2 * d * K1 + 2 := ⟨_, rfl⟩
  have hqm0 : 0 < qm := by
    have : 0 ≤ 2 * (d : ℝ) * K1 := mul_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈8 * qm / (3 * δ₀)⌉₊ := ⟨_, rfl⟩
  have hJq : qm ≤ 3 * δ₀ / 8 * J := by
    have h1 : 8 * qm / (3 * δ₀) ≤ J := hJ ▸ Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨G, hG0, hG⟩ := h17 d 𝔟 E₀ β e m₀ hd hstd.compare hstd.threshold hstd.shape hstd.two_le
    hstd.compact c E hc hEc s 0 (δ₀ / 8) le_rfl (by positivity)
  obtain ⟨q, hq0, hq⟩ := H4.exists_opNorm_L_le hstd.threshold hstd.shape hc hEc
  obtain ⟨N1, hN1⟩ : ∃ N : ℕ, N = d * d * kE + d * J + N0 + 3 := ⟨_, rfl⟩
  obtain ⟨KR, hKR⟩ : ∃ x : ℝ, x = N1 + G + q + 2 + K1 := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by
    have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    linarith
  obtain ⟨C17, hC170, hC17⟩ := hG (M * (KR + d)) (4 * M * qm)
    (mul_nonneg (by linarith) (add_nonneg hKR0 hd0.le))
    (mul_pos (mul_pos (by norm_num) (by linarith)) hqm0)
  -- the constants
  obtain ⟨Ls, hLs⟩ : ∃ x : ℝ, x = (W8.latticeSum d).toReal := ⟨_, rfl⟩
  have hLs0 : 0 ≤ Ls := hLs ▸ ENNReal.toReal_nonneg
  obtain ⟨Nb, hNb⟩ : ∃ N : ℕ, N = (2 * kE + 1) ^ d := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ x : ℝ, x = (Nb : ℝ) ^ aE * Nb := ⟨_, rfl⟩
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨NN, hNN⟩ : ∃ x : ℝ, x = ((2 * (kE + J + 2) : ℕ) : ℝ) ^ d := ⟨_, rfl⟩
  have hNN0 : 0 ≤ NN := by rw [hNN]; positivity
  obtain ⟨c4, hc4⟩ : ∃ x : ℝ,
      x = 1 + ((latticeBox 1 (0 : Fin d → ℤ)).card : ℝ) := ⟨_, rfl⟩
  have hc40 : 0 ≤ c4 := by rw [hc4]; positivity
  obtain ⟨a1, ha1⟩ : ∃ x : ℝ, x = √(NN * c3) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x : ℝ,
      x = √((N2 : ℝ) ^ (2 * d) * ((Nb : ℝ) ^ aE * (c4 + 1))) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ x : ℝ, x = √(cA * 4 ^ (8 * d + 1)) * Ls := ⟨_, rfl⟩
  have ha10 : 0 ≤ a1 := ha1 ▸ Real.sqrt_nonneg _
  have ha20 : 0 ≤ a2 := ha2 ▸ Real.sqrt_nonneg _
  have ha30 : 0 ≤ a3 := by rw [ha3]; exact mul_nonneg (Real.sqrt_nonneg _) hLs0
  obtain ⟨cm, hcm⟩ : ∃ x : ℝ, x = C17 * J + C17 / 4 + M * qm + cL' + cz := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ : ∃ x : ℝ, x = G * d + (cL' + cz) := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ x : ℝ, x = |cw| + cz := ⟨_, rfl⟩
  have hcm0 : 0 ≤ cm := by
    rw [hcm]
    have h1 : 0 ≤ C17 * J := mul_nonneg hC170 (Nat.cast_nonneg _)
    have h2 : 0 ≤ M * qm := mul_nonneg (by linarith) hqm0.le
    linarith
  have hCn0 : 0 ≤ Cn := by
    rw [hCn]
    have h1 : 0 ≤ G * d := mul_nonneg hG0 hd0.le
    linarith
  have hCf0 : 0 ≤ Cf := hCf ▸ add_nonneg (abs_nonneg _) hcz0
  refine ⟨Cn + cm + Cf + (⌈a1 + a2 + a3⌉₊ : ℝ),
    add_nonneg (add_nonneg (add_nonneg hCn0 hcm0) hCf0) (Nat.cast_nonneg _), ?_⟩
  intro n S _ _ V K F m κ₀ t side χ b hset x₀
  have hn := hset.mesh
  have hK := hset.one_lt
  have hlev := hset.level
  have hle := hset.le_time
  have htT : t ≤ F.timeBound K M := hset.time_le
  have hχ := hset.kernel
  have hF := hlev.level
  have hV := hlev.cellEnv
  obtain ⟨W, hW⟩ : ∃ W : WalkEnv d n S, W = F.sideEnv V m κ₀ side := ⟨_, rfl⟩
  rw [← hW]
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = F.timeBound K M := ⟨_, rfl⟩
  rw [← hT] at htT ⊢
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = F.radius β e E K := ⟨_, rfl⟩
  rw [← hr] at hle ⊢
  -- the basic numbers
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hone := hstd.threshold.one_level β e c E hstd.shape hc hEc n S V K hn hK hV F hF
  obtain ⟨hr1, hUr⟩ := H4.one_le_radius hstd.shape hU1 hone.1
  rw [← hr] at hr1 hUr
  have hr0 : 0 < r := by linarith
  have ht₀1 : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU1 (one_le_pow₀ hr1)
  have ht1 : 1 ≤ t := ht₀1.trans hle
  have ht0 : 0 < t := by linarith
  have hUt : F.U ≤ t := hUr.trans hle
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = 2 * K := ⟨_, rfl⟩
  have hP2 : 2 ≤ P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hPU : 1 ≤ P * F.U := one_le_mul_of_one_le_of_one_le hP1 hU1
  have hTdef : T = (P * F.U) ^ M := by rw [hT, hP]; rfl
  have hPUT : P * F.U ≤ T := by
    rw [hTdef]
    exact Real.self_le_rpow_of_one_le hPU hM1
  have hPT : P ≤ T := (le_mul_of_one_le_right hP0.le hU1).trans hPUT
  have hT2 : 2 ≤ T := hP2.trans hPT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  -- the matrix of the level
  have hApd := CompactK12.posDef_levelA hF
  have hAdet : F.A.det ≠ 0 := hApd.det_pos.ne'
  obtain ⟨hb1, hb2, -⟩ := hbounds n S V K hn hK hV F hF
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = P ^ Cb := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := hκ ▸ Real.one_le_rpow hP1 hCb
  have hκ0 : 0 < κ := by linarith
  have hκT : κ ≤ T ^ Cb := hκ ▸ Real.rpow_le_rpow hP0.le hPT hCb
  rw [← hP, ← hκ] at hb1 hb2
  obtain ⟨-, hAv⟩ := eLen_level hAdet hκ1 hU0.le hb1 hb2
  obtain ⟨O, ev, hO, hev0⟩ := H4.exists_eigenbasis (psdSqrt_posSemidef F.M)
  change IsEigenbasis F.A O ev at hO
  have hOO := H4.eig_mul_transpose hO
  have hra : ∀ i, 10 * d ≤ r * ev i := by
    intro i
    have h1 := H4.eig_le_mul_of_radius hO hev0 hr0.le (ρ := 10 * d * F.U ^ β)
      (by rw [hr]; exact hone.2.1) i
    have hβ : 0 ≤ β := by
      have := hstd.shape.half_lt
      linarith
    exact (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hU1 hβ)).trans h1
  have hevT : ∀ i, ev i ≤ T ^ q := by
    intro i
    have h1 : r * ev i ≤ T ^ q := by
      refine (H4.eig_mul_le_opNorm hO r i).trans ?_
      rw [hr]
      refine (hq n S V K hn hK hV F hF).trans (Real.rpow_le_rpow ?_ ?_ hq0)
      · rw [← hP]
        linarith
      · rw [← hP]
        exact hPUT
    exact (le_mul_of_one_le_left (hev0 i) hr1).trans h1
  have hdet : F.A.det = ∏ i, ev i := by
    have h1 : O.det * O.det = 1 := by
      have h := congrArg Matrix.det hOO
      rwa [det_mul, det_transpose, det_one] at h
    conv_lhs => rw [hO.2]
    rw [det_mul, det_mul, det_diagonal, det_transpose, mul_right_comm, h1, one_mul]
  -- the volume of the test
  obtain ⟨-, -, hLpd, -, hLrad⟩ := CompactK12.posDef_and_radius hd1 hstd.threshold hstd.shape hc
    hEc hn hK hV hF (le_of_eq hr.symm)
  have hVl1 : 1 ≤ (r • F.A).det := LongRecord.one_le_det hLpd.posSemidef le_rfl hLrad
  obtain ⟨Vl, hVl⟩ : ∃ x : ℝ, x = (r • F.A).det := ⟨_, rfl⟩
  have hVl' : r ^ d * F.A.det = Vl := by rw [hVl, det_smul, Fintype.card_fin]
  rw [← hVl] at hVl1
  have hVl0 : 0 < Vl := by linarith
  -- the diffusive scale
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = √(t / F.U) := ⟨_, rfl⟩
  have hrρ : r ≤ ρ := by
    rw [hρ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hU0, mul_comm]
    exact hle
  have hρ0 : 0 < ρ := lt_of_lt_of_le hr0 hrρ
  have hρT : ρ ≤ T := by
    rw [hρ, Real.sqrt_le_left hT0.le]
    refine (div_le_self ht0.le hU1).trans (htT.trans ?_)
    exact le_self_pow₀ hT1 two_ne_zero
  obtain ⟨τ, hτ⟩ : ∃ x : ℝ, x = (t / (F.U * r ^ 2)) ^ (d / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hτ]
  have hτρ : τ * r ^ d = ρ ^ d := by
    have h1 : t / (F.U * r ^ 2) = (ρ / r) ^ 2 := by
      rw [div_pow, hρ, Real.sq_sqrt (div_nonneg ht0.le hU0.le), div_div]
    have h2 : τ = (ρ / r) ^ d := by
      rw [hτ, h1, ← Real.rpow_natCast (ρ / r) 2,
        ← Real.rpow_mul (div_nonneg hρ0.le hr0.le), ← Real.rpow_natCast (ρ / r) d]
      congr 1
      push_cast
      ring
    rw [h2, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')]
  have hτ1 : 1 ≤ τ := by
    rw [hτ]
    refine Real.one_le_rpow ?_ (by positivity)
    rw [le_div_iff₀ (lt_of_lt_of_le one_pos ht₀1), one_mul]
    exact hle
  have hVlτ : Vl * τ = ρ ^ d * F.A.det := by
    rw [← hVl', ← hτρ]
    ring
  -- the environment
  have hE : W.IsEnvironment s K F.U := by
    rw [hW]
    exact LongRecord.isEnvironment_sideEnv hlev.environment side
  have hWlaw : W.law = V.law := by
    rw [hW]
    exact CompactK12.sideEnv_law side
  have hWmass : W.mass = m := by
    rw [hW]
    cases side <;> rfl
  have hprob := hE.isProbabilityMeasure
  have hM := W8.isMeasurableEnv hE
  have hgood : ∀ᵐ x ∂W.law, IsNetworkField F.U c1 W.rateBound (W.field x) (W.weights x) ∧
      IsSpeedMass c1 s.k (W.field x) (W.weights x) (W.mass x) := by
    have hc10 : 0 ≤ c1 := by linarith
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x h1 h2
    exact ⟨W8.isNetworkField_mono h1 hsc hc10, W8.isSpeedMass_mono h2 hsc hc10 h1.one_le_H⟩
  -- the data
  obtain ⟨ψ, hψ⟩ : ∃ f : (Fin d → ℤ) → ℝ,
      f = fun z => Vl⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z)) := ⟨_, rfl⟩
  obtain ⟨av, hav⟩ : ∃ f : (Fin d → ℤ) → Vec d, f = fun z => ψ z • b.1 := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ f : (Fin d → ℤ) → Vec d, f = fun z => ψ z • b.2 := ⟨_, rfl⟩
  have ho : F.unitTest r χ x₀ b = Observation.flux av cv := by
    simp only [Level.unitTest, hVl', hav, hcv, hψ]
  have hostd : F.unitTest r χ x₀ b = testFlux (sampleWeight χ (r • F.A) x₀) b := by
    rw [ho, hav, hcv, hψ, hVl]
    rfl
  have hψA : ∀ z, ψ z ≠ 0 → eLen (F.A⁻¹ *ᵥ (x₀ - intVec z)) ≤ r := fun z hz => by
    rw [hψ] at hz
    exact eLen_inv_le_of_weight_ne hAdet hr0 hχ.support (right_ne_zero_of_mul hz)
  have hψB : ∀ z, ψ z ≠ 0 → eLen (x₀ - intVec z) ≤ κ * √F.U * r := fun z hz => by
    have h2 := hAv (F.A⁻¹ *ᵥ (x₀ - intVec z))
    rw [mulVec_mulVec, mul_nonsing_inv _ hAdet.isUnit, one_mulVec] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hψA z hz)
      (mul_nonneg hκ0.le (Real.sqrt_nonneg _)))
  obtain ⟨Sp, hψSp, hSpψ, hSpR⟩ := exists_support ψ x₀ hψB
  obtain ⟨z₀, hz₀⟩ : ∃ z : Fin d → ℤ, z = fun i => ⌊x₀ i⌋ := ⟨_, rfl⟩
  rw [← hz₀] at hSpR
  have hac : ∀ z ∉ Sp, av z = 0 ∧ cv z = 0 := fun z hz => by
    have h : ψ z = 0 := by
      by_contra h
      exact hz (hψSp z h)
    simp only [hav, hcv, h, zero_smul, and_self]
  rw [ho]
  -- the costs
  obtain ⟨f, hf⟩ : ∃ f : Sample d S → (Fin d → ℤ) → ℝ, f = fun x =>
      (Observation.flux av cv).cost W.rateBound F.U t (W.field x) (W.mass x) := ⟨_, rfl⟩
  have hfm : ∀ z, Measurable fun x => f x z := fun z => by
    rw [hf]
    exact hM.cost F.U t _ z
  have hfx : ∀ x, (Observation.flux av cv).cost W.rateBound F.U t (W.field x) (W.mass x) = f x :=
    fun x => by rw [hf]
  simp only [hfx, ← haE]
  have hf0 : ∀ᵐ x ∂W.law, (∀ z, 1 ≤ W.weights x z) ∧ ∀ z, 0 ≤ f x z := by
    filter_upwards [hgood] with x hx
    refine ⟨hx.1.one_le_H, fun z => ?_⟩
    rw [hf]
    exact W8.cost_nonneg ht0.le hU0.le hx.1
      (fun y => (contactArea_pos d n).le.trans (hx.2.area_le y)) _ _
  -- the total cost
  obtain ⟨Z, hZ⟩ : ∃ g : Sample d S → ℝ≥0∞, g = fun x => ∑' w, ENNReal.ofReal (f x w) :=
    ⟨_, rfl⟩
  have hZm : Measurable Z := by
    rw [hZ]
    exact Measurable.tsum fun w => (hfm w).ennreal_ofReal
  have hZ2 : lqNorm 2 Z W.law ≤ ENNReal.ofReal (P ^ cz * T ^ δL * Vl⁻¹) := by
    have hchain : IsChainBelow V 𝔟.compare c 0 F F := rfl
    have hform : F.form (b.1, CompactK12.sideSign side • b.2) ≤ 1 := by
      have h := hset.form_le
      cases side
      · simpa [Level.sideForm, CompactK12.sideSign] using h
      · simpa [Level.sideForm, CompactK12.sideSign] using h
    have hat : (2 * K) ^ (-(0 : ℝ)) * (F.U * F.radius β e E K ^ 2) ≤ t := by
      rw [neg_zero, Real.rpow_zero, one_mul, ← hr]
      exact hle
    have h2 := hcost n S V K hn hK F F hF m κ₀ hlev hchain r χ x₀ (le_of_eq hr.symm) hχ side b
      hform t hUt hat 2 δL one_le_two hδL0
    rw [← hostd, ho, ← hVl, ← hW, ← hWlaw] at h2
    have h3 : W.totalCost F.U t (Observation.flux av cv) = Z := by
      funext x
      rw [hZ, hf]
      rfl
    rw [h3] at h2
    refine h2.trans ?_
    rw [lossFactor, ← hP, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _)
      (Real.rpow_nonneg ht0.le _))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hVl0.le))
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hP1 (hcz ▸ le_abs_self _))
      (Real.rpow_le_rpow ht0.le htT hδL0.le) (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg hP0.le _)
  -- the box of the near and middle regions
  obtain ⟨D, hD⟩ : ∃ N : ℕ, N = ⌈T ^ K1⌉₊ + N0 := ⟨_, rfl⟩
  have hTK1 : 1 ≤ T ^ K1 := Real.one_le_rpow hT1 (by linarith)
  have hDlow : T ^ K1 ≤ D := by
    rw [hD, Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hDup : (D : ℝ) ≤ T ^ K1 + 1 + N0 := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hTK1)
    rw [hD, Nat.cast_add]
    linarith
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin d → ℤ), A = latticeBox (D + kE) z₀ := ⟨_, rfl⟩
  have hN2T : (2 * ((D : ℝ) + kE) + 1) ≤ N2 * T ^ K1 := by
    have h1 : (N2 : ℝ) = 2 * N0 + 2 * kE + 5 := by rw [hN2]; push_cast; ring
    have h2 : (2 * (N0 : ℝ) + 2 * kE + 3) ≤ (2 * N0 + 2 * kE + 3) * T ^ K1 :=
      le_mul_of_one_le_right (by positivity) hTK1
    rw [h1]
    linarith
  have hAcard : (A.card : ℝ) ≤ (2 * K * T) ^ bL := by
    have h1 : (A.card : ℝ) = (2 * ((D : ℝ) + kE) + 1) ^ d := by
      rw [hA, W8.card_latticeBox]
      push_cast
      ring
    have hPT1 : 1 ≤ P * T := one_le_mul_of_one_le_of_one_le hP1 hT1
    have h2 : (N2 : ℝ) ≤ (P * T) ^ (N2 : ℝ) := by
      refine (hP ▸ W8.natCast_le_two_mul_pow hK.le N2).trans ?_
      exact Real.rpow_le_rpow hP0.le (le_mul_of_one_le_right hP0.le hT1) (Nat.cast_nonneg _)
    have h3 : T ^ K1 ≤ (P * T) ^ K1 :=
      Real.rpow_le_rpow hT0.le (le_mul_of_one_le_left hT0.le hP1) (by linarith)
    have h4 : (N2 : ℝ) * T ^ K1 ≤ (P * T) ^ ((N2 : ℝ) + K1) := by
      rw [Real.rpow_add (lt_of_lt_of_le one_pos hPT1)]
      exact mul_le_mul h2 h3 (Real.rpow_nonneg hT0.le _)
        (Real.rpow_nonneg (zero_le_one.trans hPT1) _)
    rw [h1, ← hP, hbL, mul_comm (d : ℝ), Real.rpow_mul (zero_le_one.trans hPT1),
      Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (hN2T.trans h4) _
  obtain ⟨Y, hY⟩ : ∃ g : Sample d S → ℝ≥0∞, g = fun x =>
      A.sup fun w => ENNReal.ofReal (W.weights x w) ^ aE := ⟨_, rfl⟩
  have hYm : Measurable Y := by
    rw [hY]
    exact measurable_finset_sup_ennreal A fun w => ((hM.weights w).ennreal_ofReal).pow_const _
  have hY4 : lqNorm 4 Y W.law ≤ ENNReal.ofReal (P ^ cL' * T ^ δL) := by
    have h := (hL n S W K F.U hK.le hU1 hE T A hT1 hAcard).1
    rw [hY]
    refine h.trans ?_
    rw [lossFactor, ← hP]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT0.le _))
    exact Real.rpow_le_rpow_of_exponent_le hP1 (hcL' ▸ le_abs_self _)
  -- the mean of the product over an event
  have hYZ : ∀ B : Set (Sample d S), MeasurableSet B →
      ∫⁻ x, B.indicator (fun x => Y x * Z x) x ∂W.law ≤
        W.law B ^ (1 / 4 : ℝ) *
          ENNReal.ofReal ((P ^ cL' * T ^ δL) * (P ^ cz * T ^ δL * Vl⁻¹)) := by
    intro B hB
    refine (lintegral_indicator_mul_le W.law hB hYm hZm).trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _)
      (Real.rpow_nonneg hT0.le _))]
    exact mul_le_mul_right (mul_le_mul' hY4 hZ2) _
  have hYZu : ∫⁻ x, Y x * Z x ∂W.law ≤
      ENNReal.ofReal ((P ^ cL' * T ^ δL) * (P ^ cz * T ^ δL * Vl⁻¹)) := by
    have h := hYZ Set.univ MeasurableSet.univ
    rwa [Set.indicator_univ, measure_univ, ENNReal.one_rpow, one_mul] at h
  -- the near region
  obtain ⟨step, hstep⟩ : ∃ g : Fin d → ℝ,
      g = fun i => P ^ G * T ^ (δ₀ / 2) * ρ * ev i := ⟨_, rfl⟩
  have hstep0 : ∀ i, 0 ≤ step i := fun i => by
    rw [hstep]
    have := hev0 i
    positivity
  obtain ⟨R, hR⟩ : ∃ g : Fin d → ℝ,
      g = fun i => (d : ℝ) * kE + J * step i + r * ev i + 2 * d := ⟨_, rfl⟩
  have hR0 : ∀ i, 0 ≤ R i := fun i => by
    rw [hR]
    have := hstep0 i
    have := hev0 i
    positivity
  obtain ⟨Nr, hNr⟩ : ∃ N : Finset (Fin d → ℤ), N = (latticeBox D z₀).filter
      (fun z => ∀ i, |(Oᵀ *ᵥ (intVec z - x₀)) i| ≤ R i) := ⟨_, rfl⟩
  have hbox : ∀ z, z ∈ latticeBox D z₀ → latticeBox kE z ⊆ A := fun z hz w hw => by
    rw [hA]
    exact W8.latticeBox_subset_latticeBox hz (by omega) hw
  have hNrcard : (Nr.card : ℝ) ≤ NN * P ^ (G * d) * T ^ ((d : ℝ) * δ₀ / 2) * (Vl * τ) := by
    have h1 := near_card hO.1 x₀ (step := step) (R := R) (ρ := ρ) (kE := kE) (J := J) hd1 hP1
      hT1 hG0 hδ00.le hr0.le hrρ hev0 hra (fun i => by rw [hstep]) (fun i => by rw [hR]) Nr
      fun z hz => by
        rw [hNr] at hz
        exact (Finset.mem_filter.1 hz).2
    rwa [← hdet, ← hVlτ, ← hNN] at h1
  have hnear : ∑ z ∈ Nr, (∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (a1 * P ^ Cn * T ^ δ * √τ) := by
    have hNrA : ∀ z ∈ Nr, latticeBox kE z ⊆ A := fun z hz => by
      rw [hNr] at hz
      exact hbox z (Finset.mem_filter.1 hz).1
    have h1 := near_region_le kE haE0 hfm hM hf0 A Nr hNrA
    have h2 : (∫⁻ x, (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ aE) *
        (∑' w, ENNReal.ofReal (f x w)) ∂W.law) ≤
        ENNReal.ofReal ((P ^ cL' * T ^ δL) * (P ^ cz * T ^ δL * Vl⁻¹)) := by
      simpa only [hY, hZ] using hYZu
    have h3 : (((2 * kE + 1) ^ d : ℕ) : ℝ≥0∞) ^ aE * (((2 * kE + 1) ^ d : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal c3 := by
      rw [← hNb, hc3, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) haE0, ENNReal.ofReal_natCast]
    rw [h3] at h1
    have h4 := h1.trans (mul_le_mul_right h2 _)
    have h5 : (Nr.card : ℝ≥0∞) * ∑ z ∈ Nr, ∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law ≤
        ENNReal.ofReal ((NN * c3) * P ^ (G * d + (cL' + cz)) * T ^ δ * τ) := by
      refine (mul_le_mul_right h4 _).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc30,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 := sum_near_numbers (d := d) (c1 := G * d) (c2 := cL' + cz) (c3 := c3) (N := NN)
        (δ := δ) hP2 hT1 hVl0 (zero_le_one.trans hτ1) hNN0 hδsum hNrcard hc30
      refine le_trans (le_of_eq ?_) h6
      rw [Real.rpow_add hP0 cL' cz]
      ring
    refine (sum_rpow_half_le _ _).trans ((rpow_half_le_sqrt h5).trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [← hCn, Real.sqrt_mul' _ (zero_le_one.trans hτ1), ha1]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hPC : 1 ≤ P ^ Cn := Real.one_le_rpow hP1 hCn0
    have hTd : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
    rw [mul_assoc (NN * c3), Real.sqrt_mul (mul_nonneg hNN0 hc30), mul_assoc (√(NN * c3))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h7 : 1 ≤ P ^ Cn * T ^ δ := one_le_mul_of_one_le_of_one_le hPC hTd
    rw [Real.sqrt_le_left (zero_le_one.trans h7)]
    exact le_self_pow₀ h7 two_ne_zero
  -- the middle region
  obtain ⟨B, hBm, hBμ, hB⟩ := H4.exists_event
    (hC17 n S V K hn hK F m κ₀ t hlev hUt (by rwa [neg_zero, Real.rpow_zero, one_mul, ← hr]) x₀)
  have hBl : W.law B ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (P ^ (C17 / 4 + M * qm) * T ^ (-qm)) :=
    bad_measure W.law hP1 hU1 ht0 hUt (zero_le_one.trans hM1) hqm0.le hTdef
      (by rw [hWlaw, hP]; exact hBμ)
  obtain ⟨Fc, hFc⟩ : ∃ x : ℝ, x = P ^ C17 * T ^ (-(3 * δ₀ / 8)) := ⟨_, rfl⟩
  have hFc0 : 0 ≤ Fc := by
    rw [hFc]
    exact mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _)
  obtain ⟨Fm, hFm⟩ : ∃ x : ℝ≥0∞, x = ENNReal.ofReal Fc ^ J *
      (1 + ((latticeBox 1 (0 : Fin d → ℤ)).card : ℝ≥0∞)) := ⟨_, rfl⟩
  have hFm' : Fm = ENNReal.ofReal (Fc ^ J * c4) := by
    rw [hFm, hc4, ENNReal.ofReal_mul (pow_nonneg hFc0 _), ENNReal.ofReal_pow hFc0,
      ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast]
  have hNP : (N1 : ℝ) ≤ P ^ (N1 : ℝ) := hP ▸ W8.natCast_le_two_mul_pow hK.le N1
  have hball := radius_numbers (d := d) (P := P) (U := F.U) (T := T) (t := t) (M := M) (KR := KR)
    (G := G) (q := q) (K1 := K1) (D := (D : ℝ)) (kE := kE) (J := J) (N0 := N0) (N1 := N1) hd1
    hP1 hU1 hUt (zero_le_one.trans hM1) hTdef hT2 hPT hG0 hq0 (by linarith) (Nat.cast_nonneg _)
    hDup hN1 hKR hNP
  have hmem : (fun x z => (W.field x z)ᵀ) ∈
      ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
        Set (Sample d S → (Fin d → ℤ) → CellMap d n)) := by
    rw [hW]
    cases side with
    | false => exact Set.mem_insert_of_mem _ rfl
    | true =>
      refine (Set.mem_insert_iff.2 (Or.inl ?_))
      funext x z
      exact transpose_transpose _
  have hPt : (0 : ℝ) < (P * t) ^ (M * (KR + d)) := Real.rpow_pos_of_pos (mul_pos hP0 ht0) _
  have hstepT : ∀ i, step i ≤ T ^ (G + q + 2) := by
    intro i
    rw [hstep]
    exact step_up hP0.le hT1 hPT hG0 hδ01 hρ0.le hρT (hev0 i) (hevT i)
  have hcontract : ∀ᵐ x ∂W.law, ∀ z ∈ latticeBox D z₀, z ∉ Nr →
      x ∉ B → ENNReal.ofReal (∑ w ∈ latticeBox kE z, f x w) ≤ Fm * Z x := by
    filter_upwards [hgood] with x hx z hzD hzN hxB
    have hfar : ∃ i, (d : ℝ) * kE + J * step i + r * ev i + 2 * d <
        |(Oᵀ *ᵥ (intVec z - x₀)) i| := by
      by_contra h
      push Not at h
      exact hzN (hNr ▸ Finset.mem_filter.2 ⟨hzD, fun i => by rw [hR]; exact h i⟩)
    have hzx : ∀ i, |(intVec z - x₀) i| ≤ D + 1 :=
      fun i => abs_sub_le_of_mem hz₀ hzD i
    have h := middle_sample (A := W.field x) (H := W.weights x) (m := W.mass x) (U := F.U)
      (κ₀ := W.rateBound) (c₁ := c1) (t := t) (k := s.k) (a := av) (c := cv) (Sp := Sp)
      (Am := F.A) (O := O) (ev := ev) (x₀ := x₀) (r := r) hd1 hx.1 hx.2 hU0.le ht1 hac hO
      hev0 hAdet hr0.le (fun w hw => hψA w (hSpψ w hw)) z kE J (step := step) hstep0 hfar
      (Rm := (d : ℝ) * kE + J * T ^ (G + q + 2)) (Dz := (D : ℝ) + 1)
      (Pb := (P * t) ^ (M * (KR + d))) (g := P ^ G * T ^ (δ₀ / 2) * ρ)
      (fun i => by rw [hstep])
      (fun i => add_le_add le_rfl (mul_le_mul_of_nonneg_left (hstepT i) (Nat.cast_nonneg _)))
      (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hT0.le _)))
      hzx hPt hball (Fc := ENNReal.ofReal Fc) fun r₁ r₂ y₁ hr₁ hr₂ hsub heq => by
        have h17x := hB x hxB _ hmem
        rw [hWmass] at heq ⊢
        have h1 := h17x O ev r₁ r₂ y₁ (T ^ (δ₀ / 2))
          ((Observation.flux av cv).adjoint W.rateBound F.U t (W.field x) (m x)) hO
          (Real.one_le_rpow hT1 (by positivity)) hr₁
          (fun i => by rw [← hP, ← hρ]; exact hr₂ i) (by rw [← hP]; exact hsub) heq
        refine h1.trans (mul_le_mul_left ?_ _)
        rw [lossFactor, ← hP, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _)
          (Real.rpow_nonneg ht0.le _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hFc]
        exact step_le hP0.le hT0 ht0.le htT hδ00.le
    rw [hFm, hZ, hf]
    exact h
  have hmid1 : ∀ z ∈ latticeBox D z₀ \ Nr, ∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law ≤
      ENNReal.ofReal ((Nb : ℝ) ^ aE * (c4 + 1) * P ^ cm * T ^ (2 - qm)) := by
    intro z hz
    obtain ⟨hzD, hzN⟩ := Finset.mem_sdiff.1 hz
    have h1 := middle_region_le (W := W) kE haE0 hfm hM A z (hbox z hzD) (B := B) (F := Fm)
      (hFm' ▸ ENNReal.ofReal_ne_top) (by
        filter_upwards [hf0, hcontract] with x h1 h2
        refine ⟨h1.1, h1.2, fun hxB => ?_⟩
        have h := h2 z hzD hzN hxB
        rwa [hZ] at h)
    have hYZ' : (fun x => (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ aE) *
        (∑' w, ENNReal.ofReal (f x w))) = fun x => Y x * Z x := by
      funext x
      rw [hY, hZ]
    have e1 : ∫⁻ x, (A.sup fun w => ENNReal.ofReal (W.weights x w) ^ aE) *
        (∑' w, ENNReal.ofReal (f x w)) ∂W.law = ∫⁻ x, Y x * Z x ∂W.law := by rw [hYZ']
    rw [e1, hYZ', ← hNb] at h1
    obtain ⟨X, hX⟩ : ∃ x : ℝ, x = (P ^ cL' * T ^ δL) * (P ^ cz * T ^ δL * Vl⁻¹) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      have h3 : 0 ≤ Vl⁻¹ := inv_nonneg.2 hVl0.le
      positivity
    have h3 : Fm * ∫⁻ x, Y x * Z x ∂W.law + ∫⁻ x, B.indicator (fun x => Y x * Z x) x ∂W.law ≤
        ENNReal.ofReal ((c4 + 1) * P ^ cm * T ^ (2 - qm)) := by
      have h4 := (hYZ B hBm).trans (mul_le_mul_left hBl _)
      rw [← hX, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _)
        (Real.rpow_nonneg hT0.le _))] at h4
      have h5 : ∫⁻ x, Y x * Z x ∂W.law ≤ ENNReal.ofReal X := by
        rw [hX]
        exact hYZu
      refine (add_le_add (mul_le_mul_right h5 _) h4).trans ?_
      rw [hFm', ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hFc0 _) hc40),
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (pow_nonneg hFc0 _) hc40) hX0)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _)) hX0)]
      exact ENNReal.ofReal_le_ofReal (mid_numbers hP1 hT1 hVl1 hC170 (zero_le_one.trans hM1)
        hqm0.le hδL1 hJq hc40 hcm hFc hX)
    refine h1.trans ((mul_le_mul_right h3 _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_natCast Nb, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) haE0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    congr 1
    ring
  have hmid : ∑ z ∈ latticeBox D z₀ \ Nr,
      (∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (a2 * P ^ cm) := by
    have hcard : (((latticeBox D z₀ \ Nr).card : ℕ) : ℝ) ≤ (N2 : ℝ) ^ d * T ^ (K1 * d) := by
      have h1 : (latticeBox D z₀ \ Nr).card ≤ (2 * D + 1) ^ d :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq (W8.card_latticeBox _ _)
      have h2 : (2 * (D : ℝ) + 1) ≤ N2 * T ^ K1 := by
        have : (0 : ℝ) ≤ kE := Nat.cast_nonneg _
        linarith
      have h3 : (((latticeBox D z₀ \ Nr).card : ℕ) : ℝ) ≤ (2 * (D : ℝ) + 1) ^ d := by
        exact_mod_cast h1
      refine h3.trans ((pow_le_pow_left₀ (by positivity) h2 _).trans_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (T ^ K1), ← Real.rpow_mul hT0.le]
    have hKc : 0 ≤ (Nb : ℝ) ^ aE * (c4 + 1) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
    rw [ha2]
    exact mid_sum _ _ (N2 := (N2 : ℝ)) (Kc := (Nb : ℝ) ^ aE * (c4 + 1)) (Nat.cast_nonneg _) hKc
      hP1 hT1 hcm0 hqm rfl hcard hmid1
  -- the far region
  have hfar : ∑' z, (if D < latticeSize (z - z₀) then
        (∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law) ^ (1 / 2 : ℝ) else 0) ≤
      ENNReal.ofReal (a3 * P ^ Cf * T ^ δ) := by
    have hcA0 : 0 ≤ cA := by linarith
    have hw : ∀ z, (∫⁻ x, ENNReal.ofReal (W8.wsum W kE x z) ^ (2 * aE) ∂W.law) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (P ^ |cw|) := by
      intro z
      have h5 := hcw n S W K F.U hK.le hE z
      rw [← hP] at h5
      refine (ENNReal.rpow_le_rpow h5 (by norm_num)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hP0.le _) (by norm_num),
        ← Real.rpow_mul hP0.le]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hP1 ?_)
      have := le_abs_self cw
      have := abs_nonneg cw
      linarith
    have hbx : ∀ z, D < latticeSize (z - z₀) → ∀ᵐ x ∂W.law,
        ENNReal.ofReal (∑ w ∈ latticeBox kE z, f x w) ≤
          ENNReal.ofReal (cA * t * (t / ((latticeSize (z - z₀) : ℝ) / 2)) ^ (8 * d + 1)) *
            ∑' w, ENNReal.ofReal (f x w) := by
      intro z hz
      obtain ⟨L, hL'⟩ : ∃ N : ℕ, N = latticeSize (z - z₀) := ⟨_, rfl⟩
      rw [← hL'] at hz ⊢
      obtain ⟨hrfc, hRs⟩ := far_lengths (L := L) (D := D) (kE := kE) (N0 := N0) (U := F.U)
        (r := r) (t := t) hT2 hCb hκ0.le hκT hU1 hr1 hle htT hK1 hN0 hD hz
      filter_upwards [hgood] with x hx
      have hm0 : ∀ y, 0 ≤ W.mass x y := fun y =>
        (contactArea_pos d n).le.trans (hx.2.area_le y)
      have hfarx := hAF n F.U W.rateBound t (W.field x) (W.weights x) (W.mass x) hx.1 hx.2 ht1
        av cv (Sp : Set (Fin d → ℤ)) Sp.finite_toSet (fun w hw => hac w hw) ((L : ℝ) / 2) hrfc
      have h := sum_box_far_le (A := W.field x) (m := W.mass x) (a := av) (c := cv)
        (H := W.weights x) (c₁ := c1) (κ₀ := W.rateBound) (U := F.U) (t := t) (kE := kE)
        (Rs := ⌈κ * √F.U * r⌉₊ + 2) (j := 8 * d + 1) (r := (L : ℝ) / 2) (Cf := cA) (Sp := Sp)
        hx.1 hm0 hU0.le ht0.le hac hfarx (z := z) (z₀ := z₀) hSpR (hL' ▸ hRs)
        (by rw [← hL'])
      rw [hf]
      exact h
    have hZ2' : lqNorm 2 (fun x => ∑' w, ENNReal.ofReal (f x w)) W.law ≤
        ENNReal.ofReal (P ^ cz * T ^ δL * Vl⁻¹) := hZ ▸ hZ2
    have hVli : 0 ≤ Vl⁻¹ := inv_nonneg.2 hVl0.le
    refine (far_sum_le (W := W) hM kE (aE := aE) hfm z₀ (D := D) (t := t) (T := T) (K1 := K1)
      (cA := cA) (Qw := P ^ |cw|) (Qz := P ^ cz * T ^ δL * Vl⁻¹) ht0 hT1 htT hK15 hDlow hcA0
      (Real.rpow_nonneg hP0.le _) (by positivity) hw hZ2' hbx).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [ha3, ← hLs, hCf]
    exact sqrt_far_numbers hP1 hT1 hVl1 (mul_nonneg hcA0 (by positivity)) hLs0 hδL0.le hδLδ hcz0
  -- the sum of the three regions
  have hsplit := tsum_three_le (fun z => (∫⁻ x, W8.weighted W kE aE (f x) x z ∂W.law) ^ (1 / 2 : ℝ))
    Nr (latticeBox D z₀) z₀ D (fun z hz => by
      refine W8.mem_latticeBox.2 fun i => ?_
      have h1 : (z i - z₀ i).natAbs ≤ D :=
        (Finset.le_sup (f := fun i => ((z - z₀) i).natAbs) (Finset.mem_univ i)).trans hz
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1)
  refine hsplit.trans ((add_le_add (add_le_add hnear hmid) hfar).trans ?_)
  have hsτ : 1 ≤ √τ := Real.one_le_sqrt.2 hτ1
  have hTδ : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ.le
  have h1 : 0 ≤ a1 * P ^ Cn * T ^ δ * √τ := by positivity
  have h2 : 0 ≤ a2 * P ^ cm := by positivity
  have h3 : 0 ≤ a3 * P ^ Cf * T ^ δ := by positivity
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3, lossFactor, ← hP,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg hT0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨Ct, hCt⟩ : ∃ x : ℝ, x = Cn + cm + Cf := ⟨_, rfl⟩
  have hPn : P ^ Cn ≤ P ^ Ct := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hPm : P ^ cm ≤ P ^ Ct := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hPf : P ^ Cf ≤ P ^ Ct := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hTτ : 1 ≤ T ^ δ * √τ := one_le_mul_of_one_le_of_one_le hTδ hsτ
  have hPt0 : 0 ≤ P ^ Ct := Real.rpow_nonneg hP0.le _
  have e1 : a1 * P ^ Cn * T ^ δ * √τ ≤ a1 * (P ^ Ct * (T ^ δ * √τ)) := by
    rw [show a1 * P ^ Cn * T ^ δ * √τ = a1 * (P ^ Cn * (T ^ δ * √τ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPn (zero_le_one.trans hTτ)) ha10
  have e2 : a2 * P ^ cm ≤ a2 * (P ^ Ct * (T ^ δ * √τ)) :=
    mul_le_mul_of_nonneg_left (hPm.trans (le_mul_of_one_le_right hPt0 hTτ)) ha20
  have e3 : a3 * P ^ Cf * T ^ δ ≤ a3 * (P ^ Ct * (T ^ δ * √τ)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hPf (le_mul_of_one_le_right
      (zero_le_one.trans hTδ) hsτ) (zero_le_one.trans hTδ) hPt0) ha30
  have e4 : a1 + a2 + a3 ≤ P ^ (⌈a1 + a2 + a3⌉₊ : ℝ) :=
    (Nat.le_ceil _).trans (hP ▸ W8.natCast_le_two_mul_pow hK.le _)
  refine (add_le_add (add_le_add e1 e2) e3).trans ?_
  rw [← add_mul, ← add_mul, ← hCt, Real.rpow_add hP0 Ct]
  refine (mul_le_mul_of_nonneg_right e4 (mul_nonneg hPt0 (zero_le_one.trans hTτ))).trans
    (le_of_eq (by ring))

end HDHC.H5
