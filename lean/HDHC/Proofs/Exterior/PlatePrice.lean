module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Exterior.PlatePrice.Correction
public import HDHC.Proofs.Exterior.PlatePrice.Norms
public import HDHC.Proofs.Exterior.PlatePrice.Patches
public import HDHC.Proofs.Exterior.ThinScales
public import HDHC.Proofs.Exterior.TrialParts

/-!
# The price of the plates

The level `Z = U^{9/10-5κ}` is a reduction of `U`; the load of the cutoff of the box is corrected at
this level, and the trial pair bounds the energy of the equilibrium function. For small `U` the
weights of the cells are enough.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

theorem lossFactor_mono {K T c c' δ : ℝ} (hK : 1 ≤ 2 * K) (hT : 0 ≤ T) (h : c ≤ c') :
    lossFactor K T c δ ≤ lossFactor K T c' δ :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK h)
    (Real.rpow_nonneg hT _))

/-- The bound of the energy of the equilibrium function by one random variable, whose norms are at
most `U^{9/20+6κ}` up to the loss factor. -/
theorem exists_energy_bound (hsc : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) :
    ∃ prof : ℝ → ℝ → ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → ∀ (y : Vec 4), (D.box 2 y).Finite →
      ((D.box 2 y).ncard : ℝ) ≤ 18 ^ 4 * D.F.U ^ (9 / 4 : ℝ) →
      ∃ Φ : Sample 4 S → ℝ≥0∞, (∀ r δ : ℝ, 1 ≤ r → 0 < δ → lqNorm r Φ D.V.law ≤
          lossFactor D.K D.F.U (prof r δ) δ *
            ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) ∧
        ∀ᵐ x ∂D.V.law, ∀ 𝔥, IsEquilibrium (D.env.field x) (D.box 1 y) (D.box 2 y) 𝔥 →
          (globalNet fun z => (D.env.field x z)ᵀ).energySum 𝔥 ≤ Φ x := by
  obtain ⟨cZ, C, hcZ, hC, hlev⟩ := exists_levelZ ChainExistence.proof LimitVoltage.proof
    LevelDecay.proof hsc q hq
  set c' : ℝ := max q.c cZ with hc'
  set E : ℝ := max 0 (q.E₀ (1 / 4) c') with hE
  have hE0 : 0 ≤ E := le_max_left _ _
  have hshape : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨Gc, pr, r₀, hGc, hl⟩ := LowerLevelLoads.proof 4 q.𝔟 q.E₀ Exterior.bet (1 / 4) q.m₀
    (by norm_num) hq.compare hq.threshold hshape hq.two_le hq.compact c' E
    (hq.one_le_c.trans (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨cu, hcu, htrial⟩ := energy_le_trial q.s.c
  obtain ⟨Cd, hCd, hdir⟩ := exists_boxCut_dir_bounds
  obtain ⟨Cp, hCp, hpatch⟩ := sum_patchIntegral_le_of_level (q.m₀ + 4 + 1)
  set C' : ℝ := max 1 q.s.c with hC'
  set C1 : ℝ := Gc + E + 2 * C + 3 with hC1
  set A : ℝ := 2 * E + 2 * C with hA
  set N1 : ℝ := (⌈16 * Cp⌉₊ : ℝ)
  set N2 : ℝ := (⌈4 * cu * (1153 * Cd ^ 2) * 18 ^ 4⌉₊ : ℝ)
  set N3 : ℝ := (⌈2 * C' * 18 ^ 4⌉₊ : ℝ)
  set he : ℝ → ℝ := fun r => max (q.s.cH (cu * r)) 0
  set hr' : ℝ → ℝ := fun r => max (q.s.cH (C' * r)) 0
  refine ⟨fun r δ => max (N3 + C1 / Exterior.kap * (9 / 4) + hr' r)
    (max (N1 + C + pr q.s 1 A 0 r δ) (N2 + 2 * C + he r) + 1), ?_⟩
  intro n S _ _ D hS y hfin hcard
  set U := D.F.U with hUdef
  have hU : 1 ≤ U := hS.level.massLevel.level.one_le
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hK := hS.one_lt
  have h2 : 2 ≤ 2 * D.K := by linarith
  have h1 : 1 ≤ 2 * D.K := by linarith
  have h0 : 0 < 2 * D.K := by linarith
  have hkap : 0 < Exterior.kap := by norm_num [Exterior.kap]
  have hprob := hS.level.massLevel.cellEnv.isProbabilityMeasure
  have hcard' : (hfin.toFinset.card : ℝ) ≤ 18 ^ 4 * U ^ (9 / 4 : ℝ) := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  by_cases hlarge : (2 * D.K) ^ C1 ≤ U ^ Exterior.kap
  swap
  · refine ⟨fun x => ENNReal.ofReal (2 * C') *
      ∑ z ∈ hfin.toFinset, ENNReal.ofReal (D.V.weight (x z)) ^ C', fun r δ hr hδ => ?_,
      energy_le_weights hS y hfin⟩
    exact (lqNorm_rough_le hS hfin.toFinset hcard' (le_max_left _ _) (not_le.1 hlarge).le hr
      hδ).trans (mul_le_mul_left (lossFactor_mono h1 hU0.le (le_max_left _ _)) _)
  -- the large levels
  obtain ⟨G, hGU, hGl, hred, hrad, ha0, hai, hKm⟩ := hlev n S D hS
  have he' := hS.orthonormal
  have hV := hS.level.massLevel.cellEnv
  have hGl' : IsLevel D.V c' G := CompactK1.isLevel_mono hV hGl hcZ (le_max_right _ _)
  have hF' : IsMassLevel q.𝔟 q.s D.K c' D.V D.F D.m D.κ₀ :=
    { hS.level.massLevel with
      level := CompactK1.isLevel_mono hV hS.level.massLevel.level hq.one_le_c (le_max_left _ _) }
  obtain ⟨Y, hY, hZ⟩ := hl n S D.V D.K hS.mesh hS.one_lt hV G hGl'
  set R : Fin 4 → ℝ := rad D with hRdef
  have hRU : ∀ i, U ^ (9 / 20 : ℝ) ≤ R i := fun i =>
    Real.rpow_le_rpow_of_exponent_le hU (by split_ifs <;> norm_num)
  obtain ⟨hR8, hr0, ρ, hρ0, hρ, hρR⟩ := patch_radii (D := D) hU h2 (G := G)
    (zero_lt_one.trans_le hGl'.one_le) (IsLevel.posDef_M hGl') hGU hC hGc hE0 (hrad E) ha0 hai
    hlarge
  have hR0 : ∀ i, 0 < R i := fun i => by linarith [show 8 ≤ R i from hR8 i]
  set r0 : ℝ := G.radius Exterior.bet (1 / 4) E D.K with hr0def
  have hr0le : r0 ≤ (2 * D.K) ^ (E + C) * U ^ (9 / 20 - 2 * Exterior.kap) := hrad E
  set L : Mat 4 := r0 • G.A with hLdef
  have hLpd : L.PosDef := (IsLevel.posDef_A hGl').smul hr0
  set Γ : ℝ := (2 * D.K) ^ Gc with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h1 hGc
  set b : Vec 4 → BlockVec 4 := boxLoad D.e R y G.Km with hb
  have hbf : IsLoadField (q.m₀ + 4 + 1) b := isLoadField_boxLoad hR0 he' _
  have htA : (2 * D.K) ^ (-A) * (U * r0 ^ 2) ≤ D.t := by
    have h3 : r0 ^ 2 ≤ (2 * D.K) ^ A * U ^ (9 / 10 - 4 * Exterior.kap) := by
      refine (pow_le_pow_left₀ hr0.le hr0le 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast hU0.le, hA]
      congr 2 <;> push_cast <;> ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hU0.le)
      (Real.rpow_nonneg h0.le _)).trans (le_trans ?_ hS.le_time)
    have e : (2 * D.K) ^ (-A) * (U * ((2 * D.K) ^ A * U ^ (9 / 10 - 4 * Exterior.kap))) =
        U ^ (1 + (9 / 10 - 4 * Exterior.kap)) := by
      rw [Real.rpow_neg h0.le, Real.rpow_add hU0, Real.rpow_one]
      field_simp
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.kap, Exterior.alp])
  obtain ⟨Z, hZt, -, hload⟩ := hZ q.s 1 A 0 D.F D.m D.κ₀ D.t (by positivity) le_rfl hF'
    ⟨G, hGl', hred, rfl⟩ htA (lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _) hS.le_time)
  -- the patches that meet the load
  have hsupp : tsupport b ⊆ {p | (∀ i, |vecDot (D.e i) (p - y)| ≤ 7 * R i) ∧
      ∃ i, 5 * R i ≤ |vecDot (D.e i) (p - y)|} :=
    tsupport_boxLoad_subset.trans (tsupport_vgrad_boxCut hR0)
  have hKfin : {k | (patch L k ∩ tsupport b).Nonempty}.Finite :=
    finite_patches_load he' hLpd fun p hp => (hsupp hp).1
  set Kp := hKfin.toFinset with hKp
  set P : (Fin 4 → ℤ) → ℝ≥0∞ := fun k => patchIntegral G.form L (q.m₀ + 4 + 1) b k with hPdef
  have hPzero : ∀ k ∉ Kp, Disjoint (patch L k) (tsupport b) := fun k hk => by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    simpa [hKp] using hk
  -- the sum of the patch integrals
  have hL1 : ∀ i j, |vecDot (D.e i) (L *ᵥ Pi.single j 1)| ≤ R i := by
    intro i j
    have h3 : vecNormSq (Pi.single j 1 : Vec 4) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    refine (hρ i _).trans ?_
    rw [h3, Real.sqrt_one, mul_one]
    exact ((le_mul_of_one_le_left (hρ0 i) (by linarith)).trans (hρR i)).trans
      (half_le_self (hR0 i).le)
  have hPsum : ∑ k ∈ Kp, P k ≤
      ENNReal.ofReal (Cp * (4 * (2 * D.K) ^ C * U ^ (6 * Exterior.kap + 9 / 20))) :=
    hpatch n S D G y L C hU h0 he' hLpd (IsLevel.posDef_M hGl').posSemidef
      (zero_lt_one.trans_le hGl'.one_le) hGU ha0 hai hL1 Kp
  -- the derivative bounds of the cutoff
  set Bd : ℝ := Cd / (U ^ (9 / 20 : ℝ)) ^ 2 with hBd
  set κ' : ℝ := (2 * D.K) ^ C * U ^ Exterior.kap with hκ'
  have hκ1 : 1 ≤ κ' :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h1 hC) (Real.one_le_rpow hU hkap.le)
  have hκ0 : 0 ≤ κ' := zero_le_one.trans hκ1
  have hBd0 : 0 ≤ Bd := div_nonneg hCd (sq_nonneg _)
  have hele : ∀ i j, |D.e i j| ≤ 1 := by
    intro i j
    have h3 : D.e i j * D.e i j ≤ 1 := by
      refine le_of_le_of_eq (Finset.single_le_sum (f := fun k => D.e i k * D.e i k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)) ?_
      simpa [vecDot] using he' i i
    exact abs_le_one_iff_mul_self_le_one.2 h3
  obtain ⟨hd2, hd3⟩ := hdir D.e R y (U ^ (9 / 20 : ℝ)) hele
    (Real.one_le_rpow hU (by norm_num)) hRU
  have hKij : ∀ i j, |G.Km i j| ≤ κ' := by
    intro i j
    have h3 : G.Km i j * G.Km i j ≤ κ' := by
      have h4 := hKm (Pi.single j 1)
      have h5 : vecNormSq (Pi.single j 1 : Vec 4) = 1 := by
        simp [vecNormSq, vecDot, Pi.single_apply]
      rw [h5, mul_one, mulVec_single_one] at h4
      exact le_trans (Finset.single_le_sum (f := fun k => G.Km k j * G.Km k j)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)) h4
    refine abs_le_of_sq_le_sq ?_ hκ0
    rw [sq]
    exact h3.trans (le_self_pow₀ hκ1 two_ne_zero)
  set δ' : ℝ := Bd ^ 2 + 8 * (12 * κ' * Bd) ^ 2 with hδ'
  have hδ0 : 0 ≤ δ' := by positivity
  have hcu0 : 0 ≤ 4 * cu * δ' := mul_nonneg (by linarith) hδ0
  refine ⟨fun x => 4 * ∑ k ∈ Kp, P k * Z k x + ENNReal.ofReal (4 * cu * δ') *
    ∑ z ∈ hfin.toFinset, ENNReal.ofReal (D.V.weight (x z)) ^ cu, fun r δ hr hδ => ?_, ?_⟩
  · exact (lqNorm_trial_le hS hfin.toFinset hcard' hZt Kp hC hCp hcu hPsum hr hδ).trans
      (mul_le_mul_left (lossFactor_mono h1 hU0.le (le_max_right _ _)) _)
  · filter_upwards [ae_regular hS, hload, hY.isCorrection, hY.eq_zero] with
      x ⟨_, hH, hFreg, hereg⟩ hlx hcor hz 𝔥 h𝔥
    set y0 := Y.sumVolt b x with hy0
    set h0' := Y.sumCurrent b x with hh0
    have hclose : ∀ k p z, p ∈ patch L k → z ∈ patchCells L Γ k →
        ∀ i, |vecDot (D.e i) (intVec z - p)| ≤ R i / 2 + 1 := fun k p z hp hzk i =>
      (abs_vecDot_cell_sub_le he' hρ0 hρ (zero_le_one.trans hΓ1) hp hzk i).trans
        (add_le_add (hρR i) le_rfl)
    obtain ⟨hz0, hg0, hnear, hout⟩ := trial_of_correction (D := D) he' (y := y) hR8 hsupp
      (volt := fun k => Y.volt k b x) (cur := fun k => Y.current k b x) (L := L) (Γ := Γ) Kp
      hPzero (fun k hk => hz k b hbf hk) (fun k => hcor k b hbf) hclose (y0 := y0)
      (fun _ => rfl) (h0 := h0') (fun _ _ => rfl)
    have htr := htrial n S D x (fun z => D.V.weight (x z)) hU hH hFreg hereg (boxCut D.e R y)
      (contDiff_boxCut _ _ _) Bd κ' hBd0 hκ0 hd2 hd3 G.Km hGl'.isMeanMatrix.skew hKij y0 h0' hz0
      hg0 y hfin hnear hout 𝔥 h𝔥
    refine htr.trans (add_le_add (mul_le_mul_right ?_ _) le_rfl)
    have hmc : ∑ z ∈ hfin.toFinset, loadPrice D.F x b y0 h0' z ≤
        massCost D.V D.F (D.m x) D.t 0 x b y0 h0' := by
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) (ENNReal.sum_le_tsum hfin.toFinset)
      rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact le_self_add
    refine hmc.trans ((hlx b hbf).1.trans (le_of_eq ?_))
    refine (tsum_eq_sum (s := Kp) fun k hk => ?_).trans
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    exact mul_eq_zero_of_right _
      (LocalMin.patchIntegral_eq_zero G hLpd.det_pos.ne' (hPzero k hk))

end HDHC.ExtE

namespace HDHC

/-- E34, from the choice of the scales of a thin setting. -/
theorem PlatePrice.proof_of (hsc : ThinScales.Stmt) : PlatePrice.Stmt := by
  intro q hq
  obtain ⟨pe, hpe⟩ := ExtE.exists_energy_bound hsc q hq
  obtain ⟨pm, hpm⟩ := ExtE.massSum_profile (q := q)
  refine ⟨fun r δ => max (pe r δ) (pm r δ), fun n S _ _ D hS y => ⟨fun 𝔥 h𝔥 r δ hr hδ => ?_,
    fun r δ hr hδ => ?_⟩⟩
  all_goals
    have hU : 1 ≤ D.F.U := hS.level.massLevel.level.one_le
    have h1 : 1 ≤ 2 * D.K := by linarith [hS.one_lt]
  · have hfin := ExtF.ThinData.finite_box D hS.orthonormal 2 y
    have hcard := ExtF.ThinData.ncard_box_le D hS.orthonormal hU (j := 2) (by norm_num) y
    norm_num only at hcard
    obtain ⟨Φ, hΦ, hae⟩ := hpe n S D hS y hfin (hcard.trans_eq (by norm_num))
    refine (lqNorm_mono_ae (zero_le_one.trans hr) ?_).trans ((hΦ r δ hr hδ).trans
      (mul_le_mul_left (ExtE.lossFactor_mono h1 (zero_le_one.trans hU) (le_max_left _ _)) _))
    filter_upwards [h𝔥, hae] with x hx hx'
    exact hx' _ hx
  · have hfin := ExtF.ThinData.finite_box D hS.orthonormal 8 y
    have hcard := ExtF.ThinData.ncard_box_le D hS.orthonormal hU (j := 8) (by norm_num) y
    norm_num only at hcard
    refine (hpm n S D hS y hfin (hcard.trans_eq (by norm_num)) r δ hr hδ).trans
      (mul_le_mul_left (ExtE.lossFactor_mono h1 (zero_le_one.trans hU) (le_max_right _ _)) _)

theorem PlatePrice.proof : PlatePrice.Stmt := PlatePrice.proof_of ThinScales.proof

end HDHC
