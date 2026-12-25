module

public import HDHC.Statements.Compact.RandomLoads
public import HDHC.Statements.Compact.LowerLevelLoads
public import HDHC.Proofs.Compact.RandomLoads.Patch
public import HDHC.Proofs.Compact.FlatPriceMoments.LevelBounds
public import HDHC.Proofs.Compact.FlatPriceMoments.Moments
public import HDHC.Proofs.Compact.Closing

/-!
# Random loads

Proof of `RandomLoads.Stmt`, with the hypotheses `LowerLevelLoads` (C3a) and `StartSolutions` (which
gives `|b|² ≤ (2K)^C Z 𝒢_Z(b)`).

The correction of a patch is kept where its variable `Z_k` is small, and dropped where it is large.
In the first case the patchwise bound of C3a applies; in the second the flat price is paid, on a set
whose probability is a high power of `T⁻¹`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open CompactK2 CompactK5

/-- **C3c**, random loads, from C3a and the existence of the stationary solutions. -/
theorem RandomLoads.proof_of (hll : LowerLevelLoads.Stmt) (hsol : StartSolutions.Stmt) :
    RandomLoads.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hThr hsh hm₀ hCB c E hc hE
  obtain ⟨G, prof, r₀, hG, hL⟩ := hll d 𝔟 E₀ β e m₀ hd h𝔟 hThr hsh hm₀ hCB c E hc hE
  refine ⟨G, hG, fun s N A a ζ M δ hA ha hζ hM hδ => ?_⟩
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨C₀, hC₀, htwo⟩ := hThr.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  obtain ⟨cm, hform⟩ := LocalMin.exists_level_form_bounds LevelEnvironment.proof hsol hd 𝔟 hc
  obtain ⟨Cf, af, hCf, haf, hflat⟩ := LocalMin.exists_flatPrice_bound hd1 hc
  have hE0 : 0 ≤ E := (hThr.nonneg e c).trans hE
  have hβ : 0 < β + 1 / 2 := by linarith [hsh.half_lt]
  -- the exponents
  obtain ⟨p', hpq⟩ : ∃ p', (1 + ζ).HolderConjugate p' :=
    ⟨_, Real.HolderConjugate.conjExponent (by linarith)⟩
  have hp'1 : 1 ≤ p' := hpq.symm.lt.le
  set σ : ℝ := (β + 1 / 2) * d with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg hβ.le (Nat.cast_nonneg _)
  set w : ℝ := 2 * p' * (M + 1 + σ) with hw
  obtain ⟨qZ, hqZ1, hwq⟩ : ∃ qZ : ℝ, 1 ≤ qZ ∧ w ≤ (δ / 2 - δ / 4) * qZ := by
    refine ⟨max 1 (4 * w / δ), le_max_left _ _, ?_⟩
    have h := (div_le_iff₀ hδ).1 (le_max_right 1 (4 * w / δ))
    nlinarith only [h]
  set C₁ : ℝ := max (prof s N A a qZ (δ / 4)) 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set M₁ : ℝ := max (𝔟.moment ((a + af) * (2 * p'))) 0 with hM₁
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  set Bo : ℝ := ((2 + √d) / patchMesh d + 1 + G) * d with hBo
  set Bc : ℝ := (5 + √d + (C₀ + E)) * d with hBc
  have hBo0 : 0 ≤ Bo := by
    have := patchMesh_pos hd1
    positivity
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨Bo + (C₁ + Cf + (max cm 0 + M + (Bc + M₁)) + 1), by positivity, ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ t T hm hW hchain htime ht0 hUT L h b D g hbm hD hbl hbD hg
    hg'
  have hV := hm.cellEnv
  have hF := hm.level
  have := hV.isProbabilityMeasure
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hWU : 1 ≤ W.U := hW.one_le
  have hWT : W.U ≤ T := (chain_le N F W hchain).trans hUT
  have hT : 1 ≤ T := hF.one_le.trans hUT
  have hT0 : (0 : ℝ) < T := by linarith
  -- the lower level
  have hrad : HasRadiusGE L 1 := by
    have h' := (hThr.one_level β e c E hsh hc hE n S V K hn hK hV W hW).2.1
    refine hasRadiusGE_mono h' zero_le_one ?_
    have h1 : (1 : ℝ) ≤ W.U ^ β := Real.one_le_rpow hWU (by linarith [hsh.half_lt])
    have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    nlinarith only [h1, h2]
  have hdet := det_ne_zero_of_hasRadiusGE hrad
  have hnorm : opNorm L ≤ (2 * K) ^ (C₀ + E) * T ^ (β + 1 / 2) :=
    ((htwo β E hsh hE n S V K hn hK hV W W hW rfl).2.2.2.2.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hWT hβ.le)
        (Real.rpow_nonneg h2K0.le _))
  obtain ⟨Y, hY, hYZ⟩ := hL n S V K hn hK hV W hW
  obtain ⟨Z, hZ, -, hbound⟩ :=
    hYZ s N A a F m κ₀ t hA (by linarith) hm hchain htime ht0
  have hΓ1 : (1 : ℝ) ≤ (2 * K) ^ G := Real.one_le_rpow h2K hG
  have hform' := (hform n S V K hn hK hV W hW).1
  obtain ⟨Kf, hKf⟩ := exists_finset_patches_compact hd1 hrad hD
  choose Tp hTp hTpc using fun k => exists_finset_patch_centres hrad hK1 hT
    (add_nonneg hC₀ hE0) hβ.le hnorm k
  choose I hI hIν using fun z => exists_overlap hd1 hrad hK1 hG z
  -- the good event and the correction
  obtain ⟨bad, hbad⟩ : ∃ bad : (Fin d → ℤ) → Set (Sample d S),
      bad = fun k => {x | lossFactor K T C₁ (δ / 2) < Z k x} := ⟨_, rfl⟩
  have hbadm : ∀ k, MeasurableSet (bad k) := fun k => by
    rw [hbad]
    exact measurableSet_lt measurable_const (hZ.measurable k)
  obtain ⟨y, j, hym, hjm, hae⟩ :=
    exists_random_correction hY hD hbl hbD hbm hbadm Kf
  refine ⟨y, j, hym, hjm, ?_, ?_⟩
  · filter_upwards [hae] with x ⟨yk, jk, h1, h2, h3, h4, _, _⟩
    rw [h1, h2]
    exact isCorrection_sum_patches Kf _ yk jk h3 h4
  -- the pointwise bound of the cost
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = Cf * (2 * K) ^ max cm 0 * T := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by
    rw [hc₀]
    exact mul_nonneg (mul_nonneg hCf (Real.rpow_nonneg h2K0.le _)) hT0.le
  have hflat' : ∀ v, 0 ≤ W.form v ∧ Cf * (vecNormSq v.1 + vecNormSq v.2) ≤ c₀ * W.form v := by
    intro v
    obtain ⟨h1, h2⟩ := hform' v
    refine ⟨h1, ?_⟩
    rw [hc₀, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hCf
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
      (mul_le_mul_of_nonneg_right hWT h1) (mul_nonneg (by linarith) h1)
      (Real.rpow_nonneg h2K0.le _)
  obtain ⟨Gk, hGk⟩ : ∃ Gk : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      Gk = fun k x => patchIntegral W.form L h (b x) k := ⟨_, rfl⟩
  obtain ⟨Nk, hNk⟩ : ∃ Nk : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      Nk = fun k x => ∑ z ∈ Tp k, ENNReal.ofReal (W.form (b x (intVec z))) := ⟨_, rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
      Hs = fun k x => ∑ z ∈ Tp k, ENNReal.ofReal (V.weight (x z) ^ (a + af)) := ⟨_, rfl⟩
  obtain ⟨maj, hmaj⟩ : ∃ maj : (Fin d → ℤ) → Sample d S → ℝ≥0∞, maj = fun k x =>
      lossFactor K T C₁ (δ / 2) * Gk k x +
        ENNReal.ofReal c₀ * (bad k).indicator (fun x => Hs k x * Nk k x) x := ⟨_, rfl⟩
  have hpt : ∀ᵐ x ∂V.law, massCost V F (m x) t a x (b x) (y x) (j x) ≤
      ENNReal.ofReal ((2 * K) ^ Bo) * ∑ k ∈ Kf, maj k x := by
    filter_upwards [hae, hbound, ae_isNetwork_isIrreducible hF, hV.one_le_weight,
      hm.environment.isSpeedMass, hflat n S V F hF] with x hx h3 h4 h5 h6 h7
    obtain ⟨yk, jk, h1, h2, hcor, -, hb1, hb2⟩ := hx
    have hfield : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z) := by
      intro z
      have hs : 0 < √F.U := Real.sqrt_pos.2 (zero_lt_one.trans_le hF.one_le)
      exact ⟨(h4 z).1.smul (inv_nonneg.2 hs.le), isIrreducible_smul (h4 z).2 (inv_ne_zero hs.ne')⟩
    have hm0 : ∀ y', 0 ≤ m x y' := fun y' => (contactArea_pos d n).le.trans (h6.area_le y')
    have hsum := massCost_patches_le hY hdet hΓ1 V F x hfield hm0 (a := a) ht0.le Kf (b x)
      (fun k hk => hKf k (hk.mono (Set.inter_subset_inter_right _ (hbD x)))) yk jk hcor
      (Real.rpow_nonneg h2K0.le Bo) I hI hIν
    rw [h1, h2]
    refine hsum.trans (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _)
    by_cases hxk : x ∈ bad k
    · rw [(hb1 k hxk).1, (hb1 k hxk).2, hmaj, hHs, hNk]
      refine le_trans ?_ le_add_self
      simp only [Set.indicator_of_mem hxk]
      refine massCost_flat_le h5 hCf hc₀0 (h7 · ·) (m x) (b x) (Y.bump k)
        (hY.nonneg_bump k) (hY.bump_le_one k) (Tp k) (fun z hz => ?_) hflat'
      by_contra hne
      exact hz ((hTp k z).2 (mem_of_bump_ne_zero hY hdet hΓ1 k z hne).1)
    · rw [(hb2 k hxk).1, (hb2 k hxk).2, hmaj, hGk]
      refine le_trans ?_ le_self_add
      rw [hbad] at hxk
      exact ((h3 (b x) (hbl x)).2 k).trans (mul_le_mul_left (not_lt.1 hxk) _)
  -- the means
  have hGm : ∀ k, Measurable (Gk k) := fun k => by
    rw [hGk]
    exact measurable_patchIntegral (fun x => (hbl x).contDiff) hbm (measurable_form W) L k
  have hNm : ∀ k, Measurable (Nk k) := fun k => by
    rw [hNk]
    exact Finset.measurable_sum _ fun z _ => ((measurable_form W).comp (hbm _)).ennreal_ofReal
  have hHt : ∀ z : Fin d → ℤ,
      Measurable fun x : Sample d S => ENNReal.ofReal (V.weight (x z) ^ (a + af)) := fun z =>
    ((hV.measurable_weight.comp (measurable_pi_apply z)).pow_const _).ennreal_ofReal
  have hHm : ∀ k, Measurable (Hs k) := fun k => by
    rw [hHs]
    exact Finset.measurable_sum _ fun z _ => hHt z
  have hmajm : ∀ k, Measurable (maj k) := fun k => by
    rw [hmaj]
    exact ((hGm k).const_mul _).add ((((hHm k).mul (hNm k)).indicator (hbadm k)).const_mul _)
  have hone : ∀ k, ∫⁻ x, maj k x ∂V.law ≤
      ENNReal.ofReal ((2 * K) ^ (C₁ + Cf + (max cm 0 + M + (Bc + M₁)) + 1) * T ^ δ) * g k := by
    intro k
    have hG1 : ∫⁻ x, Gk k x ∂V.law ≤ g k := by
      rw [hGk]
      exact hg k
    have hNn : lqNorm (1 + ζ) (Nk k) V.law ≤ ENNReal.ofReal ((2 * K * T) ^ M) * g k := by
      refine (lqNorm_mono_ae (by linarith : (0 : ℝ) ≤ 1 + ζ)
        (Filter.Eventually.of_forall fun x => ?_)).trans (hg' k)
      refine le_trans (le_of_eq ?_) le_add_self
      have hset : {z : Fin d → ℤ | intVec z ∈ patch L k} = (Tp k : Set (Fin d → ℤ)) := by
        ext z
        exact (hTp k z).symm
      rw [hNk]
      change _ = ∑' z : ({z : Fin d → ℤ | intVec z ∈ patch L k} : Set (Fin d → ℤ)),
        ENNReal.ofReal (W.form (b x (intVec z.1)))
      rw [hset]
      exact (Finset.tsum_subtype' (Tp k)
        fun z => ENNReal.ofReal (W.form (b x (intVec z)))).symm
    have hbadP : V.law (bad k) ≤ ENNReal.ofReal (T ^ (-w)) := by
      rw [hbad]
      refine measure_lt_le_of_lqNorm (hZ.measurable k) (by linarith : 0 < qZ) hK1 hT
        (le_max_left _ _) hwq ?_
      refine (hZ.tame k qZ (δ / 4) hqZ1 (by linarith)).trans ?_
      rw [mul_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [hF.one_le]) hUT (by linarith))
        (Real.rpow_nonneg h2K0.le _))
    have hHn : lqNorm (2 * p') (Hs k) V.law ≤
        ENNReal.ofReal ((2 * K) ^ (Bc + M₁) * T ^ σ) := by
      have h1 : lqNorm (2 * p')
          (fun x => ∑ z ∈ Tp k, ENNReal.ofReal (V.weight (x z) ^ (a + af))) V.law ≤
          ∑ z ∈ Tp k,
            lqNorm (2 * p') (fun x => ENNReal.ofReal (V.weight (x z) ^ (a + af))) V.law :=
        lqNorm_sum_le (Q := V.law) (by linarith : (1 : ℝ) ≤ 2 * p') (Tp k)
          fun z _ => (hHt z).aemeasurable
      rw [hHs]
      refine h1.trans ?_
      refine (Finset.sum_le_sum fun z _ => LocalMin.lqNorm_weight_le hV hK1
        (by linarith : (1 : ℝ) ≤ a + af) (by linarith : (1 : ℝ) ≤ 2 * p') z).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hM₁]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (hTpc k) (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
      rw [Real.rpow_add h2K0, ← hBc, ← hσ]
      ring
    rw [hmaj, hc₀]
    exact lintegral_patch_le hpq (hGm k) (hNm k) (hHm k) (hbadm k) hK1 hT hC₁0 hCf
      (le_max_right _ _) hM (add_nonneg hBc0 hM₁0) hσ0 hδ hG1 hNn hbadP hHn
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun k _ => hmajm k]
  refine (mul_le_mul_right (Finset.sum_le_sum fun k _ => hone k) _).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2K0.le _)]
  refine mul_le_mul' (le_of_eq ?_) (ENNReal.sum_le_tsum _)
  rw [lossFactor, ← mul_assoc, ← Real.rpow_add h2K0]

end HDHC
