module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.LocalMeasurement.Level
public import HDHC.Proofs.Three.InteriorProjection.Arithmetic
public import HDHC.Proofs.Three.UnitTestSize.Bounds
public import HDHC.Proofs.Three.UnitTestSize.Sample
public import HDHC.Defs.Three.FirstSize

/-!
# The mean energy of the adjoint solution of a unit test

Helpers for `InteriorProjection.Stmt`: the energy is at most six times the cost of the smooth load
corrected at the level of the sample, by `LowerLevelLoads`, so its mean is `≲_T 1 / (r^d det A)`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

theorem lintegral_energy_le {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β e : ℝ} {m₀ : ℕ}
    {c E M : ℝ} (hstd : IsStandard d 𝔟 E₀ β e m₀ c E M) (s : WalkConst) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S)
      (K : ℝ) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ) (side : Bool)
      (χ : Vec d → ℝ) (b : BlockVec d),
      IsUnitSetting 𝔟 s β e c E M K (m₀ + d + 2) V F m κ₀ t side χ b → ∀ x₀ : Vec d,
      let r := F.radius β e E K
      ∫⁻ x, energyTerm (F.sideEnv V m κ₀ side) F.U t
          (fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.1)
          (fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.2) x
          ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ C * F.timeBound K M ^ ε / (r ^ d * F.A.det)) := by
  have hd3 := hstd.three_le
  have hd : 1 ≤ d := by omega
  obtain ⟨G, profZ, r₀, hG0, hload⟩ := LowerLevelLoads.proof d 𝔟 E₀ β e m₀ hd3 hstd.compare
    hstd.threshold hstd.shape hstd.two_le hstd.compact c E hstd.one_le_class hstd.radius
  have hM1 := hstd.one_le_range
  set cZ : ℝ := max (profZ s 0 0 0 1 ε) 0 with hcZ
  set CPi : ℝ := CompactK10.costConst d (m₀ + d + 1) * ((d : ℝ) ^ (m₀ + d + 1)) ^ 2 with hCp
  have hCp0 : 0 ≤ CPi := by
    have h1 := CompactK10.overlapConst_nonneg hd
    have h2 := CompactK10.ballVol_nonneg d
    rw [hCp, CompactK10.costConst]
    positivity
  refine ⟨6 * CPi + 1 + cZ, fun n S _ _ V K F m κ₀ t side χ b hset x₀ => ?_⟩
  intro r
  have hK := hset.one_lt
  have hK1 : 1 ≤ K := hK.le
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K : (0 : ℝ) < 2 * K := by linarith
  have hn := hset.mesh
  have hF := hset.level.level
  have hV := hset.level.cellEnv
  have hEnv := hset.level.environment
  set T : ℝ := F.timeBound K M with hT
  set W := F.sideEnv V m κ₀ side with hWd
  have hW : W.IsEnvironment s K F.U := LongRecord.isEnvironment_sideEnv hEnv side
  have hlaw : W.law = V.law := by rw [hWd]; cases side <;> rfl
  have hmass : W.mass = m := by rw [hWd]; cases side <;> rfl
  have : IsProbabilityMeasure V.law := hlaw ▸ hW.isProbabilityMeasure
  have hU : 1 ≤ F.U := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hUT : F.U ≤ T := by
    have h1 : F.U ≤ 2 * K * F.U := le_mul_of_one_le_left hU0.le h2K1
    have h2 : (1 : ℝ) ≤ 2 * K * F.U := hU.trans h1
    refine h1.trans ?_
    rw [hT, Level.timeBound]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h2 hM1)
  have hT0 : 0 < T := by linarith
  have hr1 : 1 ≤ r := (LongRecord.one_le_visitVolume hd hstd.threshold hstd.shape
    hstd.one_le_class hstd.radius hn hK hV hF hset.le_time).1
  have hr0 : 0 < r := by linarith
  have hUr : F.U * r ^ 2 ≤ t := hset.le_time
  have htU : F.U ≤ t :=
    (le_mul_of_one_le_right hU0.le (one_le_pow₀ hr1)).trans hUr
  have ht1 : 1 ≤ t := hU.trans htU
  have ht0 : 0 < t := by linarith
  have hposA : F.A.PosDef := K11.posDef_A hF
  have hdetr : 0 < (r • F.A).det := (hposA.smul hr0).det_pos
  have hdet : (r • F.A).det = r ^ d * F.A.det := by rw [det_smul, Fintype.card_fin]
  have hV0 : 0 < r ^ d * F.A.det := hdet ▸ hdetr
  have hχ : IsKernel (m₀ + d + 2) χ := hset.kernel
  set bs : BlockVec d := sideLoad side b with hbs
  have hformq : ∀ u : ℝ, F.form (u • bs) ≤ u ^ 2 := form_sideLoad_le F side b hset.form_le
  set b' : Vec d → BlockVec d := CompactK10.testFun χ (r • F.A) x₀ |> fun f v => f v • bs
    with hb'
  have hload' : IsLoadField (m₀ + d + 1) b' := isLoadField_unitLoad hχ hdetr.ne' x₀ bs _
  obtain ⟨Y, hY, hZall⟩ := hload n S V K hn hK hV F hF
  obtain ⟨Z, hZ, -, hbound⟩ := hZall s 0 0 0 F m κ₀ t le_rfl le_rfl hset.level rfl
    (by rw [neg_zero, Real.rpow_zero, one_mul]; exact hUr) ht0
  set PI : (Fin d → ℤ) → ℝ≥0∞ := fun k =>
    patchIntegral F.form (r • F.A) (m₀ + d + 1) b' k with hPI
  have hPIsum : ∑' k, PI k ≤ ENNReal.ofReal (CPi / (r ^ d * F.A.det)) := by
    rw [← hdet]
    exact tsum_patchIntegral_unitLoad_le hd hχ (by omega) hdetr x₀ F.form bs hformq
  set Bbar : Sample d S → ℝ≥0∞ := fun x => 6 * ∑' k, PI k * Z k x with hBbar
  have hsample : ∀ᵐ x ∂V.law, energyTerm W F.U t
        (fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.1)
        (fun z => ((r ^ d * F.A.det)⁻¹ * χ ((r • F.A)⁻¹ *ᵥ (x₀ - intVec z))) • b.2) x ≤
      Bbar x := by
    have hgood : ∀ᵐ x ∂V.law, W8.GoodSample W s F.U x := hlaw ▸ W8.ae_goodSample hW
    filter_upwards [hgood, hbound, hY.isCorrection, hY.eq_zero] with x hx hbx hcor hzero
    exact energy_sample_le (s := s) (side := side) hd hχ ht1 hdetr hx x₀ b (hbx b' hload').1
      (fun k => hcor k b' hload') (fun k hk => hzero k b' hload' hk)
  have hZq : ∀ k, lqNorm 1 (Z k) V.law ≤ ENNReal.ofReal ((2 * K) ^ cZ * T ^ ε) := by
    intro k
    have h := hZ.tame k 1 ε le_rfl hε
    rw [mul_one, lossFactor] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      (Real.rpow_le_rpow hU0.le hUT hε.le) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg h2K.le _)))
  have hPI0 : 0 ≤ CPi / (r ^ d * F.A.det) := div_nonneg hCp0 hV0.le
  have hBq : lqNorm 1 Bbar V.law ≤ ENNReal.ofReal
      (6 * (CPi / (r ^ d * F.A.det)) * ((2 * K) ^ cZ * T ^ ε)) :=
    energy_moment le_rfl hPI0 hZ.measurable hZq hPIsum
  have h1 : ∀ f : Sample d S → ℝ≥0∞, lqNorm 1 f V.law = ∫⁻ x, f x ∂V.law := fun f => by
    simp [lqNorm]
  rw [h1] at hBq
  refine (lintegral_mono_ae hsample).trans (hBq.trans (ENNReal.ofReal_le_ofReal ?_))
  have h2 : 6 * CPi ≤ (2 * K) ^ (6 * CPi + 1) :=
    const_le_rpow (by linarith) (mul_nonneg (by norm_num) hCp0)
  have h3 : (2 * K) ^ (6 * CPi + 1 + cZ) = (2 * K) ^ (6 * CPi + 1) * (2 * K) ^ cZ :=
    Real.rpow_add h2K _ _
  have h4 : 6 * (CPi / (r ^ d * F.A.det)) * ((2 * K) ^ cZ * T ^ ε) =
      (6 * CPi) * ((2 * K) ^ cZ * T ^ ε) / (r ^ d * F.A.det) := by ring
  rw [h4, h3]
  refine div_le_div_of_nonneg_right ?_ hV0.le
  have h5 : 0 ≤ (2 * K) ^ cZ * T ^ ε :=
    mul_nonneg (Real.rpow_nonneg h2K.le _) (Real.rpow_nonneg hT0.le _)
  exact (mul_le_mul_of_nonneg_right h2 h5).trans_eq (by ring)

end HDHC.H7
