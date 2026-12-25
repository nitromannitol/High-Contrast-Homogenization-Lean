module

public import HDHC.Proofs.Compact.FlatPriceMoments.LevelBounds
public import HDHC.Proofs.Compact.FlatPriceMoments.Moments
public import HDHC.Proofs.Compact.PreliminaryMoments.Patches
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Statements.Compact.LowerLevelLoads
public import HDHC.Statements.Compact.PreliminaryMoments

/-!
# All moments at a smaller radius, with a power

Target `PreliminaryMoments.Stmt`:

The level `Z = U^{1-ξ}` is reached by one reduction. The load `θ b` is corrected by the family
`𝖸` of `LowerLevelLoads` at the level `Z`, with the mass of the upper level and the time `U r²`.
Only the patches that meet the support of `θ` contribute; their total volume is at most `(2K)^C`
times that of `r A_U B`. The hypotheses are `LowerLevelLoads`, `LevelEnvironment` and
`StartSolutions`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open LocalMin in
theorem PreliminaryMoments.proof_of (hlow : LowerLevelLoads.Stmt) (hlev : LevelEnvironment.Stmt)
    (hsol : StartSolutions.Stmt) : PreliminaryMoments.Stmt := by
  intro d 𝔟 E₀ cN β e ξ m₀ hd hκ hE₀ hcN hshape hm₀ hξ hξ1 hC c E hc hE
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  set c' : ℝ := cN c 1 with hc'def
  have hcc' : c ≤ c' := by
    have h := hcN.mono c hc (Nat.zero_le 1)
    rwa [hcN.zero c hc] at h
  have hc' : 1 ≤ c' := hc.trans hcc'
  obtain ⟨G₂, prof, r₀, hG₂, hlow⟩ := hlow d 𝔟 E₀ β e m₀ hd hκ hE₀ hshape hm₀ hC c' E hc' hE
  obtain ⟨C₂, hC₂, htwo⟩ := hE₀.two_levels e c' 1 hshape.quarter_le hshape.le_half hc'
  obtain ⟨s, hmass⟩ := isMassLevel_of hlev d 𝔟 c' hd1 hc'
  obtain ⟨cm, hform⟩ := exists_level_form_bounds hlev hsol hd 𝔟 hc'
  refine ⟨G₂ + 2 * C₂ + 2, by positivity, fun q δ hq hδ => ?_⟩
  set P : ℝ := prof s 1 (2 * C₂) 0 q δ with hPdef
  set h : ℕ := m₀ + d + 1 with hh
  set Nt : ℝ := ∑ i ∈ Finset.range (h + 1), (d : ℝ) ^ i with hNt
  set bv : ℝ := (volume {w : Vec d | vecNormSq w < 1}).toReal with hbv
  have hbvt : volume {w : Vec d | vecNormSq w < 1} = ENNReal.ofReal bv :=
    (ENNReal.ofReal_toReal isBounded_unitBall.measure_lt_top.ne).symm
  have hϱ : 0 < patchMesh d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    unfold patchMesh
    positivity
  set A₀ : ℝ := 2 * Nt * (d : ℝ) ^ (2 * h) * 𝔟.compare * (2 / patchMesh d) ^ d * 4 ^ d * bv
    with hA₀
  have hNt0 : 0 ≤ Nt := Finset.sum_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg d) i
  have hbv0 : 0 ≤ bv := ENNReal.toReal_nonneg
  have hκ1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) hκ
  have hA₀0 : 0 ≤ A₀ := by
    have h1 : 0 ≤ 𝔟.compare := zero_le_one.trans hκ1
    have h2 : (0 : ℝ) ≤ (2 / patchMesh d) ^ d := pow_nonneg (div_nonneg zero_le_two hϱ.le) d
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two hNt0) (pow_nonneg (Nat.cast_nonneg d) _)) h1) h2)
      (pow_nonneg zero_le_four d)) hbv0
  set e₂ : ℝ := 2 * C₂ * ((d : ℝ) + (2 * h : ℕ)) with he₂
  have he₂0 : 0 ≤ e₂ := mul_nonneg (by positivity) (by positivity)
  refine ⟨A₀ + e₂ + max P 0, add_nonneg (add_nonneg hA₀0 he₂0) (le_max_right _ _), ?_⟩
  intro n S _ _ V K hn hK hV F hF x₀ θ b r hθ
  -- the two levels
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hq0 : 0 < q := by linarith
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  set Zs : ℕ → ℝ := fun j => if j = 0 then F.U else F.U ^ (1 - ξ) with hZs
  have hZle : F.U ^ (1 - ξ) ≤ F.U := by
    refine (Real.rpow_le_rpow_of_exponent_le hU (by linarith : 1 - ξ ≤ 1)).trans_eq ?_
    exact Real.rpow_one _
  have hZ1 : 1 ≤ F.U ^ (1 - ξ) := Real.one_le_rpow hU (by linarith)
  have hanti : Antitone Zs := by
    intro i j hij
    simp only [hZs]
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp [hi, hj]
    · by_cases hi : i = 0
      · simpa [hi, hj] using hZle
      · simp [hi, hj]
  have hZge : ∀ j, 1 ≤ Zs j := fun j => by
    simp only [hZs]
    split_ifs
    exacts [hU, hZ1]
  obtain ⟨Gs, hG0, hGl, hGr⟩ := hcN.chain c 1 hc n S V K hn hK hV F hF Zs rfl hanti hZge
  set W := Gs 1 with hWdef
  have hF' : IsLevel V c' F := hG0 ▸ (hGl 0 (Nat.zero_le _)).2
  have hW : IsLevel V c' W := (hGl 1 le_rfl).2
  have hWU : W.U = F.U ^ (1 - ξ) := (hGl 1 le_rfl).1
  have hred : IsReduction V 𝔟.compare W F := hG0 ▸ hGr 0 Nat.one_pos
  have hchain : IsChainBelow V 𝔟.compare c' 1 F W := ⟨W, hW, hred, rfl⟩
  have hUW : F.U / W.U = F.U ^ ξ := by
    have h1 : F.U ^ ξ = F.U ^ (1 : ℝ) / F.U ^ (1 - ξ) := by
      rw [← Real.rpow_sub hU0]
      congr 1
      ring
    rw [h1, Real.rpow_one, hWU]
  -- the two radii
  have hone := hE₀.one_level β e c' E hshape hc' hE n S V K hn hK hV
  have hrad : ∀ G : Level d n S, IsLevel V c' G →
      0 < G.radius β e E K ∧ G.A.det ≠ 0 := by
    intro G hG
    obtain ⟨h1, h2, -⟩ := hone G hG
    have hGU := hG.one_le
    have hpos : 0 < G.radius β e E K :=
      (Real.rpow_pos_of_pos (by linarith) β).trans_le h1
    have h10 : 1 ≤ 10 * (d : ℝ) * G.U ^ β := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      exact one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_rpow hGU (by linarith [hshape.half_lt]))
    have h3 : HasRadiusGE (G.L β e E K) 1 := fun w =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one h10 2)
        (vecNormSq_nonneg w)).trans (h2 w)
    have h4 := det_ne_zero_of_radius h3
    rw [Level.L, det_smul] at h4
    exact ⟨hpos, right_ne_zero_of_mul h4⟩
  obtain ⟨hSF, hAF⟩ := hrad F hF'
  obtain ⟨hSW, hAW⟩ := hrad W hW
  obtain ⟨-, hratio, hAA, -⟩ :=
    htwo β E hshape hE n S V K hn hK hV F W hF' hchain
  have hr : 0 < r := mul_pos hSF (Real.rpow_pos_of_pos hU0 _)
  set m : ℝ := (2 * K) ^ (2 * C₂) with hm
  have hm1 : 1 ≤ m := Real.one_le_rpow h2K (by positivity)
  have hSWr : W.radius β e E K ≤ (2 * K) ^ C₂ * r := by
    have h1 : (W.U / F.U) ^ β = F.U ^ (-(β * ξ)) := by
      have : W.U / F.U = F.U ^ (-ξ) := by
        rw [← inv_div, hUW, Real.rpow_neg hU0.le]
      rw [this, ← Real.rpow_mul hU0.le]
      congr 1
      ring
    rw [h1, div_le_iff₀ hSF] at hratio
    exact hratio.trans_eq (by simp only [r]; ring)
  set L : Mat d := W.L β e E K with hL
  set Mm : Mat d := (W.radius β e E K / r) • (F.A⁻¹ * W.A) with hMm
  have hLM : (r • F.A) * Mm = L := by
    rw [hMm, hL, Level.L, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_nonsing_inv_cancel_left _ _ hAF.isUnit, mul_div_cancel₀ _ hr.ne']
  have hMmop : opNorm Mm ≤ m := by
    have h1 : W.radius β e E K / r ≤ (2 * K) ^ C₂ := by
      rw [div_le_iff₀ hr]
      exact hSWr
    have h2 : 0 ≤ W.radius β e E K / r := (div_pos hSW hr).le
    rw [hMm, opNorm_smul_eq, abs_of_nonneg h2, hm, show 2 * C₂ = C₂ + C₂ by ring,
      Real.rpow_add h2K0]
    exact mul_le_mul h1 hAA (opNorm_nonneg' _) (Real.rpow_nonneg h2K0.le _)
  have hdetL : L.det ≠ 0 := by
    rw [hL, Level.L, det_smul]
    exact mul_ne_zero (pow_ne_zero _ hSW.ne') hAW
  have hdetrA : (r • F.A).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hr.ne') hAF
  -- the load
  set b' : Vec d → BlockVec d := fun y => θ y • b with hb'
  have hload : IsLoadField h b' :=
    ⟨(hθ.contDiff.of_le (by exact_mod_cast le_top)).smul contDiff_const,
      hθ.hasCompactSupport.smul_right⟩
  have hsupp : tsupport b' ⊆ ellipsoid x₀ (r • F.A) :=
    (tsupport_smul_subset_left θ fun _ => b).trans hθ.support
  -- the patches that meet the support
  set Γ₂ : ℝ := (2 * K) ^ G₂ with hΓ₂
  have hΓ₂1 : 1 ≤ Γ₂ := Real.one_le_rpow h2K hG₂
  have hMv : ∀ w : Vec d, √(vecNormSq (Mm *ᵥ w)) ≤ m * √(vecNormSq w) := fun w =>
    (sqrt_vecNormSq_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right hMmop (Real.sqrt_nonneg _))
  obtain ⟨Tf, hnotT, hcells, hcardVD⟩ :=
    exists_patches hd1 hLM hm1 hΓ₂1 hMv hdetL x₀ hsupp
  have hΓG : 4 * Γ₂ * m ≤ (2 * K) ^ (G₂ + 2 * C₂ + 2) := by
    have h2 : (2 * K) ^ (G₂ + 2 * C₂ + 2) = Γ₂ * m * (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
    have h3 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le
        (pow_le_pow_left₀ zero_le_two (le_mul_of_one_le_right zero_le_two hK1) 2)
    have h4 : 0 ≤ Γ₂ * m := mul_nonneg (zero_le_one.trans hΓ₂1) (zero_le_one.trans hm1)
    rw [h2, mul_assoc, mul_comm 4]
    exact mul_le_mul_of_nonneg_left h3 h4
  have hcells' : ∀ k ∈ Tf, patchCells L Γ₂ k ⊆
      cellsMeeting (ellipsoid x₀ (((2 * K) ^ (G₂ + 2 * C₂ + 2) * r) • F.A)) := by
    intro k hk z hz
    obtain ⟨y, hy, hz'⟩ := hcells k hk hz
    refine ⟨y, hy, ?_⟩
    rw [mul_smul]
    exact ellipsoid_smul_subset x₀ _ (mul_nonneg (mul_nonneg zero_le_four
      (zero_le_one.trans hΓ₂1)) (zero_le_one.trans hm1)) hΓG hz'
  -- the family at the lower level
  obtain ⟨Y, hY, hrest⟩ := hlow n S V K hn hK hV W hW
  obtain ⟨mass, κ₀, hmassF⟩ := hmass n S V K hn hK hV F hF'
  set t : ℝ := F.U * r ^ 2 with htdef
  have ht : 0 < t := mul_pos hU0 (pow_pos hr 2)
  have htime : (2 * K) ^ (-(2 * C₂)) * (F.U * W.radius β e E K ^ 2) ≤ t := by
    have h1 : W.radius β e E K ^ 2 ≤ m * r ^ 2 := by
      refine (pow_le_pow_left₀ hSW.le hSWr 2).trans_eq ?_
      rw [mul_pow, hm, ← Real.rpow_natCast ((2 * K) ^ C₂) 2, ← Real.rpow_mul h2K0.le, mul_comm C₂]
      norm_num
    rw [Real.rpow_neg h2K0.le, ← hm, inv_mul_le_iff₀ (zero_lt_one.trans_le hm1), htdef]
    exact (mul_le_mul_of_nonneg_left h1 hU0.le).trans_eq (by ring)
  obtain ⟨Z, htame, -, hbound⟩ :=
    hrest s 1 (2 * C₂) 0 F mass κ₀ t (by positivity) le_rfl hmassF hchain htime ht
  -- the bound for the patch integrals
  set B : ℝ := 𝔟.compare * F.U ^ ξ * F.form b with hB
  have hFb : 0 ≤ F.form b := ((hform n S V K hn hK hV F hF').1 b).1
  have hWb : 0 ≤ W.form b := ((hform n S V K hn hK hV W hW).1 b).1
  have hWB : W.form b ≤ B := by
    have := (hform n S V K hn hK hV F hF').2 W hW 𝔟.compare hκ1 hred b
    rwa [hUW] at this
  have hdm : 1 ≤ (d : ℝ) * m :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd1) hm1
  have hder : ∀ i ≤ h, ∀ (j : Fin i → Fin d) x, |coordDeriv L j θ x| ≤ ((d : ℝ) * m) ^ i := by
    intro i hi j x
    rw [← hLM]
    exact abs_coordDeriv_mul_le (r • F.A) Mm hθ.contDiff j x
      (fun a b => (abs_entry_le_opNorm Mm a b).trans hMmop) fun j' => hθ.deriv_le i hi j' x
  set VD : ℝ≥0∞ := ENNReal.ofReal |((2 : ℝ) • L).det| * volume {w : Vec d | vecNormSq w < 1}
    with hVD
  set PI : ℝ≥0∞ := ENNReal.ofReal (Nt * ((((d : ℝ) * m) ^ h) ^ 2 * B)) * VD with hPI
  have hpatch : ∀ k, patchIntegral W.form L h b' k ≤ PI := by
    intro k
    rw [patchIntegral, hPI, hVD, ← volume_patch L k]
    exact sum_lintegral_le W hθ.contDiff b (patch L k) hdm hWb hWB hder
  have hpatch0 : ∀ k ∉ Tf, patchIntegral W.form L h b' k = 0 := fun k hk =>
    patchIntegral_eq_zero W hdetL (hnotT k hk)
  -- the bound for almost every sample
  have hvol0 : volume (ellipsoid x₀ (r • F.A)) ≠ 0 := volume_ellipsoid_ne_zero x₀ hdetrA
  have hvolt : volume (ellipsoid x₀ (r • F.A)) ≠ ∞ := volume_ellipsoid_ne_top _ _
  have hae : ∀ᵐ x ∂V.law, localMin F x r x₀ θ b ((2 * K) ^ (G₂ + 2 * C₂ + 2)) ≤
      (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (2 * PI) * ∑ k ∈ Tf, Z k x := by
    filter_upwards [hY.isCorrection, hY.eq_zero, hbound, hmassF.environment.isSpeedMass]
      with x h1 h2 h3 h4
    have hmin := localMin_le_of_loadFamily (Y := Y) F (x := x) (r := r)
      (Γ := (2 * K) ^ (G₂ + 2 * C₂ + 2)) (x₀ := x₀) (θ := θ) (b := b) Tf
      hcells' h1 h2 hload hnotT
    have hcost := loadCost_le_two_massCost V F (m := mass x) h4.area_le ht x b'
      (Y.sumVolt b' x) (Y.sumCurrent b' x)
    have hsum := (h3 b' hload).1
    have h5 : ∑' k, Z k x * patchIntegral W.form L h b' k ≤ PI * ∑ k ∈ Tf, Z k x := by
      rw [tsum_eq_sum (s := Tf) fun k hk => by rw [hpatch0 k hk, mul_zero], Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_comm PI]
      exact mul_le_mul_right (hpatch k) _
    refine hmin.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_right (hcost.trans (mul_le_mul_right (hsum.trans h5) 2)) _
  -- the moments
  have hconst : (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (2 * PI) ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hvol0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isBounded_unitBall.measure_lt_top.ne
  have hlq : lqNorm q (fun x => ∑ k ∈ Tf, Z k x) V.law ≤
      Tf.card * lossFactor K F.U P δ := by
    refine (lqNorm_sum_le hq Tf fun k _ => htame.measurable k).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    have := htame.tame k q δ hq hδ
    rwa [mul_one] at this
  refine (lqNorm_mono_ae hq0.le hae).trans ?_
  rw [lqNorm_const_mul hq0 hconst]
  refine (mul_le_mul_right hlq _).trans ?_
  set R : ℝ := Nt * ((((d : ℝ) * m) ^ h) ^ 2 * B) with hR
  have hB0 : 0 ≤ B := hWb.trans hWB
  have hR0 : 0 ≤ R := mul_nonneg hNt0 (mul_nonneg (sq_nonneg _) hB0)
  set Q : ℝ := (2 / patchMesh d) ^ d * (4 * m) ^ d * bv with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg zero_le_two hϱ.le) d)
    (pow_nonneg (by linarith) d)) hbv0
  have hstep : (volume (ellipsoid x₀ (r • F.A)))⁻¹ * (2 * PI) *
      (Tf.card * lossFactor K F.U P δ) ≤
      ENNReal.ofReal (2 * R * Q) * lossFactor K F.U P δ := by
    set v := volume (ellipsoid x₀ (r • F.A)) with hv
    have e1 : v⁻¹ * (2 * PI) * (Tf.card * lossFactor K F.U P δ) =
        v⁻¹ * (2 * ENNReal.ofReal R * ((Tf.card : ℝ≥0∞) * VD)) * lossFactor K F.U P δ := by
      rw [hPI]
      ring
    have e2 : v⁻¹ * (2 * ENNReal.ofReal R * (ENNReal.ofReal Q * v)) =
        ENNReal.ofReal (2 * R * Q) := by
      rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two hR0), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat]
      calc v⁻¹ * (2 * ENNReal.ofReal R * (ENNReal.ofReal Q * v))
          = v⁻¹ * v * (2 * ENNReal.ofReal R * ENNReal.ofReal Q) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hvol0 hvolt, one_mul]
    rw [e1, ← e2]
    exact mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hcardVD _) _) _
  refine hstep.trans ?_
  -- the constants
  have hUδ : 0 ≤ F.U ^ δ := Real.rpow_nonneg hU0.le _
  have hUξ : 0 ≤ F.U ^ ξ := Real.rpow_nonneg hU0.le _
  have hpow : 2 * R * Q = A₀ * (2 * K) ^ e₂ * (F.U ^ ξ * F.form b) := by
    have h1 : (2 * K) ^ e₂ = m ^ (d + 2 * h) := by
      rw [hm, ← Real.rpow_natCast ((2 * K) ^ (2 * C₂)) (d + 2 * h), ← Real.rpow_mul h2K0.le, he₂]
      congr 1
      push_cast
      ring
    have h2 : (((d : ℝ) * m) ^ h) ^ 2 = (d : ℝ) ^ (2 * h) * m ^ (2 * h) := by
      rw [← pow_mul, mul_comm h 2, mul_pow]
    rw [h1, hR, hQ, hA₀, hB, h2, pow_add, mul_pow 4 m]
    ring
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hR0) hQ0),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hpow, Real.rpow_add h2K0, Real.rpow_add h2K0]
  have h1 : (2 * K) ^ P ≤ (2 * K) ^ max P 0 :=
    Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
  have h2 := CompactK2.le_two_mul_rpow hK1 hA₀0
  have h3 : 0 ≤ (2 * K) ^ e₂ := Real.rpow_nonneg h2K0.le _
  have h4 : 0 ≤ F.U ^ ξ * F.form b := mul_nonneg hUξ hFb
  have h5 : A₀ * (2 * K) ^ e₂ * (2 * K) ^ P ≤
      (2 * K) ^ A₀ * (2 * K) ^ e₂ * (2 * K) ^ max P 0 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h2 h3) h1 (Real.rpow_nonneg h2K0.le _)
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) h3)
  refine le_of_eq_of_le ?_ (le_of_le_of_eq (mul_le_mul_of_nonneg_right h5 (mul_nonneg hUδ h4)) ?_)
  · ring
  · ring

end HDHC
