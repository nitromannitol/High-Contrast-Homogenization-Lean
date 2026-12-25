module

public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Compact.LowerLevelMeans.Measurability
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Statements.Compact.CellSamples
public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Statements.Compact.LowerLevelMeans

/-!
# `LowerLevelMeans.Stmt`: means of the two fields measured at a lower level

The other targets used as hypotheses: `LowerLevelLoads`, `CellSamples`, `LevelDecay` and
`FieldRegularity`.

C18.1 is the corrected test with `g = u_±`: the energy of one cell has the mean `𝒟(u_±) ≤ 1/2`
and the higher moment of `DEC`. No good event is needed. C18.3 adds the error of the cell samples.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

namespace CompactK12

variable {d n : ℕ}

theorem evariance_le_lintegral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    evariance X μ ≤ ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ := by
  rw [← hX.ofReal_variance_eq]
  refine (ENNReal.ofReal_le_ofReal
    (variance_le_expectation_sq hX.aestronglyMeasurable)).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal hX.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg (X x))

theorem vecNormSq_add_le_two (a b : Vec d) :
    vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

theorem vecNormSq_sub_le_two (a b : Vec d) :
    vecNormSq (a - b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i + b i)]

theorem continuous_vecNormSq : Continuous fun w : Vec d => vecNormSq w := by
  unfold vecNormSq vecDot
  fun_prop

theorem measurable_vecNormSq_mulVec {Ω : Type*} [MeasurableSpace Ω] (M : Mat d) {X : Ω → Vec d}
    (hX : Measurable X) : Measurable fun x => ENNReal.ofReal (vecNormSq (M *ᵥ X x)) :=
  ((continuous_vecNormSq.comp (LinearMap.continuous_of_finiteDimensional
    (Matrix.toLin' M))).measurable.comp hX).ennreal_ofReal

/-! ## The kernel mean of the two fields -/

theorem integrable_weightFn_smul {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) {L : Mat d}
    (hL : L.PosDef) (y : Vec d) {g : Vec d → Vec d} (hg : LocallyIntegrable g) :
    Integrable fun w => weightFn χ L y w • g w :=
  hg.integrable_smul_left_of_hasCompactSupport (contDiff_weightFn hχ.contDiff L y).continuous
    (hasCompactSupport_weightFn hχ.hasCompactSupport hL y)

theorem kernelMean_sub_mulVec_eq {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) {L : Mat d}
    (hL : L.PosDef) (y : Vec d) {f g : Vec d → Vec d} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g) (M : Mat d) :
    kernelMean χ L (fun w => f w - M *ᵥ g w) y =
      kernelMean χ L f y - M *ᵥ kernelMean χ L g y := by
  set Φ : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.toLin' M) with hΦ
  have h1 := integrable_weightFn_smul hχ hL y hf
  have h2 := integrable_weightFn_smul hχ hL y hg
  change ∫ w, weightFn χ L y w • (f w - Φ (g w)) =
    (∫ w, weightFn χ L y w • f w) - Φ (∫ w, weightFn χ L y w • g w)
  rw [← Φ.integral_comp_comm h2, ← integral_sub h1 (Φ.integrable_comp h2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_sub, map_smul]

end CompactK12

open CompactK12 in
theorem LowerLevelMeans.proof_of (hlow : LowerLevelLoads.Stmt) (hcell : CellSamples.Stmt)
    (hdec : LevelDecay.Stmt) (hreg : FieldRegularity.Stmt) : LowerLevelMeans.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE ρ hρ N M δ _ hδ
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, hdecay⟩ := hdec d 𝔟 c (1 / 4) 5 hd hc (by norm_num)
    (lt_min (by norm_num) (by linarith)) (by
      rw [div_lt_iff₀ (by linarith)]
      linarith)
  obtain ⟨Cb, hCb, hbounds⟩ := exists_level_bounds hdec d 𝔟 c hd hc
  obtain ⟨Ct, hCt, htest⟩ := exists_correctedTest hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E
    hc hE s N 0 δ (1 + δ₁) (|C₀| + 1) le_rfl hδ (by linarith) (by positivity)
  obtain ⟨Cc, hCc, hcells⟩ := hcell d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd hc (by norm_num) hδ₁
    ρ hρ δ hδ
  set C : ℝ := (8 * d + Ct) + ((6 + 2 * Cb) + Cc) + 2 with hCdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨C, by positivity, fun n S _ _ V K hn hK hV F W hF hW hchain b u₁ u₂ hb hu r χ y hr _
    hχ => ?_⟩
  intro R
  obtain ⟨m, κ₀, hmass, hD⟩ := hdecay n S V K hn hK hV F hF
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hW0 : 0 < W.U := lt_of_lt_of_le one_pos hW.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hprob := hV.isProbabilityMeasure
  obtain ⟨hS1, hr0, hL, -, hrad⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hV hW hr
  set L : Mat d := r • W.A with hLdef
  -- C18.1
  have hflux : ∀ (side : Bool) (i : Fin d) (κ : Bool),
      evariance (fluxSample (F.sideEnv V m κ₀ side) F.U (sampleWeight χ L y)
        (testLoad W side i κ) (sideVolt u₁ u₂ side)) V.law ≤ lossFactor K F.U Ct δ := by
    intro side i κ
    set Es := F.sideEnv V m κ₀ side with hEs
    set g := sideVolt u₁ u₂ side with hgdef
    have henv : Es.IsEnvironment s K F.U := isEnvironment_side hmass side
    have hlaw : Es.law = V.law := sideEnv_law side
    have hg : Es.IsSolution F.U (sideSlope F b side) g := isSolution_side hu side
    have hEmem : Es ∈ ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} :
        Set (WalkEnv d n S)) := by
      cases side
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨u', hu'⟩ := hD Es hEmem (sideSlope F b side)
    have hdiff := (StationaryCancellation.proof_of
      (StationaryParts.proof_of GlobalNetwork.proof) d s hd1 n S Es K F.U hK.le hU1 henv).2 _ _ _
      hg hu'.isSolution
    have hcellE : ∀ᵐ x ∂Es.law, cellE (Es.field x) 0 (g x) = cellE (Es.field x) 0 (u' x) := by
      filter_upwards [hdiff, henv.isNetworkField] with x hx hn
      exact cellE_eq_of_diff (hn.regular 0).isNetwork hx
    have hD' : Es.meanEnergy g = Es.meanEnergy u' :=
      lintegral_congr_ae (hcellE.mono fun x hx => by simp only [hx])
    have hDle : Es.meanEnergy g ≤ ENNReal.ofReal (1 / 2) := by
      have h := meanEnergy_side_add (m := m) (κ₀ := κ₀) hF hu hb
      rw [← h, hEs, hgdef]
      cases side
      · exact le_self_add
      · exact le_add_self
    set X : (Fin d → ℤ) → Sample d S → ℝ≥0∞ :=
      fun z x => ENNReal.ofReal (2 * cellE (Es.field x) z (g x)) with hX
    have hXm : ∀ z, Measurable (X z) := fun z =>
      ((W9.measurable_cellE henv hg.measurable_volt z).const_mul 2).ennreal_ofReal
    have hX0 : ∀ z (F' : ℝ → ℝ≥0∞), Measurable F' →
        ∫⁻ x, F' (cellE (Es.field x) z (g x)) ∂Es.law =
          ∫⁻ x, F' (cellE (Es.field x) 0 (g x)) ∂Es.law := fun z F' hF' =>
      W9.lintegral_cellE_comp henv hg.measurable_volt hg.volt_diff z hF'
    have hXe : ∀ z, ∫⁻ x, X z x ∂V.law ≤ 1 := by
      intro z
      rw [← hlaw]
      have h := hX0 z (fun a => ENNReal.ofReal (2 * a))
        (measurable_id.const_mul 2).ennreal_ofReal
      refine h.trans_le ?_
      have e : ∫⁻ x, ENNReal.ofReal (2 * cellE (Es.field x) 0 (g x)) ∂Es.law =
          ENNReal.ofReal 2 * Es.meanEnergy g := by
        rw [WalkEnv.meanEnergy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x => ENNReal.ofReal_mul zero_le_two
      rw [e]
      refine (mul_le_mul_right hDle _).trans_eq ?_
      rw [← ENNReal.ofReal_mul zero_le_two]
      norm_num
    have hp1 : (1 : ℝ) ≤ 1 + δ₁ := by linarith
    have hp0 : (0 : ℝ) < 1 + δ₁ := by linarith
    have h2KU : (2 : ℝ) ≤ 2 * K * F.U := by
      have := mul_le_mul h2K2 hU1 zero_le_one h2K0.le
      linarith
    have h2KU0 : (0 : ℝ) < 2 * K * F.U := by linarith
    -- the higher moment of one cell
    have hhigh : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (g x)) ^ (1 + δ₁) ∂Es.law ≤
        ENNReal.ofReal ((2 * K * F.U) ^ |C₀|) := by
      have e : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (g x)) ^ (1 + δ₁) ∂Es.law =
          ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ (1 + δ₁) ∂Es.law :=
        lintegral_congr_ae (hcellE.mono fun x hx => by simp only [hx])
      rw [e]
      set D := Es.meanEnergy u' with hDdef
      have hD1 : D ≤ 1 := by
        rw [← hD']
        refine hDle.trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      have hDt : D ≠ ∞ := (hD1.trans_lt ENNReal.one_lt_top).ne
      have hm' : Measurable fun x => ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) :=
        (W9.measurable_cellE henv hu'.isSolution.measurable_volt 0).ennreal_ofReal
      by_cases hD0 : D = 0
      · have h0 : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ∂Es.law = 0 := hD0
        rw [lintegral_eq_zero_iff hm'] at h0
        have h1 : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ (1 + δ₁) ∂Es.law = 0 := by
          refine lintegral_eq_zero_of_ae_eq_zero (h0.mono fun x hx => ?_)
          change ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) = 0 at hx
          change ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ (1 + δ₁) = 0
          rw [hx]
          exact ENNReal.zero_rpow_of_pos hp0
        rw [h1]
        exact zero_le
      have h1 := hu'.higher hD0
      have e2 : ∀ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ (1 + δ₁) =
          D ^ (1 + δ₁) *
            (ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) / D) ^ (1 + δ₁) := by
        intro x
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_div_cancel hD0 hDt]
      rw [lintegral_congr e2, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hDt)]
      refine (mul_le_mul' (ENNReal.rpow_le_one hD1 hp0.le) h1).trans ?_
      rw [one_mul]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _))
    have hXp : ∀ z, (∫⁻ x, X z x ^ (1 + δ₁) ∂V.law) ^ (1 / (1 + δ₁)) ≤
        ENNReal.ofReal ((2 * K * F.U) ^ (|C₀| + 1)) * 1 := by
      intro z
      rw [mul_one, ← hlaw]
      have h := hX0 z (fun a => ENNReal.ofReal (2 * a) ^ (1 + δ₁))
        ((measurable_id.const_mul 2).ennreal_ofReal.pow_const _)
      rw [show ∫⁻ x, X z x ^ (1 + δ₁) ∂Es.law = _ from h]
      have e : ∀ x, ENNReal.ofReal (2 * cellE (Es.field x) 0 (g x)) ^ (1 + δ₁) =
          ENNReal.ofReal 2 ^ (1 + δ₁) *
            ENNReal.ofReal (cellE (Es.field x) 0 (g x)) ^ (1 + δ₁) := fun x => by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_congr e, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      have h3 : (∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (g x)) ^ (1 + δ₁) ∂Es.law) ^
          (1 / (1 + δ₁)) ≤ ENNReal.ofReal ((2 * K * F.U) ^ |C₀|) := by
        refine (ENNReal.rpow_le_rpow hhigh (one_div_nonneg.2 hp0.le)).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2KU0 _), ← Real.rpow_mul h2KU0.le]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [div_le_one hp0]
        exact hp1
      refine (mul_le_mul_right h3 _).trans ?_
      rw [← ENNReal.ofReal_mul zero_le_two, Real.rpow_add h2KU0, Real.rpow_one, mul_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left h2KU (Real.rpow_nonneg h2KU0.le _)
    have heq : ∀ᵐ x ∂V.law, ∀ y' : Contact d n,
        glueSum (fun z => Es.field x z *ᵥ cellVolt (g x) z) y' =
          (F.U * W.radius β e E K ^ 2)⁻¹ * m x y' * (fun _ _ => (0 : ℝ)) x y' := by
      have h := hg.isCurrentField
      rw [hlaw] at h
      filter_upwards [h] with x hx y'
      have h1 := hx.2 y'
      have e : glueSum (Es.physCurrent F.U g x) y' =
          √F.U * glueSum (fun z => Es.field x z *ᵥ cellVolt (g x) z) y' := by
        unfold glueSum
        rw [← tsum_mul_left]
        refine tsum_congr fun z => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_ite, mul_zero]
        rfl
      rw [e] at h1
      rw [mul_zero]
      exact (mul_eq_zero.1 h1).resolve_left (Real.sqrt_pos.2 hU0).ne'
    have hXle : ∀ᵐ x ∂V.law, ∀ z, ENNReal.ofReal (2 * cellE (Es.field x) z (g x) +
        (F.U * W.radius β e E K ^ 2)⁻¹ *
          faceSum z fun y' => m x y' * (fun _ _ => (0 : ℝ)) x y' ^ 2) ≤ X z x :=
      Filter.Eventually.of_forall fun x z => by
        simp [hX, faceSum]
    have hS0 : 0 < W.radius β e E K := by linarith
    have ht : 0 < F.U * W.radius β e E K ^ 2 := mul_pos hU0 (pow_pos hS0 2)
    have h := htest n S V K hn hK F W hW m κ₀ _ hmass hchain
      (by rw [neg_zero, Real.rpow_zero, one_mul]) ht r χ y hr hχ (fwdLoad W i κ)
      (form_fwdLoad hW i κ).le side g (fun _ _ => 0) X 1 heq hXm hXle hXe hXp
    rw [mul_one] at h
    obtain ⟨Z, hZ⟩ := exists_finset_sampleWeight hχ.support L y
    have hmem := memLp_fluxSample henv hU0 hg hZ (testLoad W side i κ)
    rw [hlaw] at hmem
    exact (evariance_le_lintegral_sq hmem).trans h
  have hR : R ≤ lossFactor K F.U (8 * d + Ct) δ := by
    refine (sampleVariance_le_of_bound hd1 hK.le hmass hW hu r χ y hχ.support
      (fun _ => lossFactor K F.U Ct δ) hflux).trans ?_
    rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ofReal_mul_lossFactor hK ?_
    have h8 : (1 : ℝ) ≤ 8 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    exact (le_of_eq (by ring)).trans (self_le_two_mul_rpow hK h8)
  refine ⟨hR.trans (lossFactor_mono hK hU0.le (by rw [hCdef]; linarith)), ?_⟩
  -- C18.3
  obtain ⟨hb1, hb2, -, hb4, -⟩ := hbounds n S V K hn hK hV W hW
  have hA := posDef_levelA hW
  have hinv : ∀ v : Vec d, vecNormSq (W.A⁻¹ *ᵥ v) ≤ (2 * K) ^ Cb * vecNormSq v := by
    intro v
    have h := hb1 (W.A⁻¹ *ᵥ v)
    rwa [mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec] at h
  set T₀ : ℝ := (2 * K) ^ k * F.U ^ (5 : ℝ) with hT₀
  have hT1 : 1 ≤ T₀ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hk)
    (Real.one_le_rpow hU1 (by norm_num))
  have hT2 : T₀ ≤ (2 * K * F.U) ^ (k + 5) := by
    rw [Real.mul_rpow h2K0.le hU0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg h2K0.le _)
  set l : ℝ := max 1 (r * (2 * K) ^ (-Cb / 2)) with hl
  have hl1 : 1 ≤ l := le_max_left _ _
  have hradl : HasRadiusGE L l := by
    intro w
    rcases max_choice 1 (r * (2 * K) ^ (-Cb / 2)) with h | h
    · rw [hl, h]
      exact hrad w
    rw [hl, h, mul_pow, ← Real.rpow_mul_natCast h2K0.le]
    have e1 : -Cb / 2 * ((2 : ℕ) : ℝ) = -Cb := by
      push_cast
      ring
    have e2 : vecNormSq (L *ᵥ w) = r ^ 2 * vecNormSq (W.A *ᵥ w) := by
      rw [hLdef, smul_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Real.rpow_neg h2K0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2K0 _)]
    exact hb1 w
  have hχ2 : IsKernel 2 χ := ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.support,
    fun k' hk' => hχ.deriv_le k' (hk'.trans (by omega))⟩
  have hsamples := hcells n S V K hn hK F m κ₀ T₀ hmass hT1 hT2 hD b u₁ u₂ hb hu L l χ y hL
    hl1 hradl hχ2
  set ψ : (Fin d → ℤ) → ℝ := fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z)) with hψ
  set G : Sample d S → Vec d := fun x =>
    ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1) with hG
  set J : Sample d S → Vec d := fun x =>
    ∑' z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2) with hJ
  set kF : Sample d S → Vec d := fun x => kernelMean χ L (minGrad b u₁ u₂ x) y with hkF
  set kJ : Sample d S → Vec d := fun x => kernelMean χ L (minFlux F ρ b u₁ u₂ x) y with hkJ
  change meanNormSq V (fun x => kF x - G x) + meanNormSq V (fun x => kJ x - J x) ≤ _ at hsamples
  have hsub : ∀ x, kernelMean χ L
      (fun y' => minFlux F ρ b u₁ u₂ x y' - W.Km *ᵥ minGrad b u₁ u₂ x y') y =
      kJ x - W.Km *ᵥ kF x := by
    intro x
    obtain ⟨hreg1, hreg2⟩ := hreg d n ρ hd1 hρ
    refine kernelMean_sub_mulVec_eq hχ hL y ?_ (hreg1 b.1 (u₁ x + u₂ x)).2 W.Km
    exact ((hreg2 b.2 (pairCurrent F (u₁ x) (u₂ x) x)).1.continuous).locallyIntegrable
  simp only [hsub]
  -- the sample parts are measurable
  obtain ⟨Z, hZ⟩ := exists_finset_sampleWeight hχ.support L y
  have hu1 := isSolution_side (m := m) (κ₀ := κ₀) hu false
  have hu2 := isSolution_side (m := m) (κ₀ := κ₀) hu true
  have hpair : ∀ z a, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := by
    intro z a
    have hc : ∀ x, pairCurrent F (u₁ x) (u₂ x) x z a =
        (F.sideEnv V m κ₀ false).physCurrent F.U u₁ x z a -
          (F.sideEnv V m κ₀ true).physCurrent F.U u₂ x z a := by
      intro x
      simp only [pairCurrent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
      rfl
    simp only [hc]
    exact (hu1.measurable_current z a).sub (hu2.measurable_current z a)
  have hvolt : ∀ c', Measurable fun x => (u₁ x + u₂ x) c' := fun c' =>
    (hu1.measurable_volt c').add (hu2.measurable_volt c')
  have hGm : Measurable G := by
    have e : G = fun x => ∑ z ∈ Z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1) := by
      funext x
      exact tsum_eq_sum fun z hz => by
        rw [show ψ z = 0 from hZ z hz, zero_smul]
    rw [e]
    refine Finset.measurable_sum _ fun z _ => Measurable.of_eval fun i => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine ((Finset.measurable_sum _ fun a _ => ?_).sub_const _).const_mul _
    exact (hvolt (glue z a)).const_mul _
  have hJm : Measurable J := by
    have e : J = fun x =>
        ∑ z ∈ Z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2) := by
      funext x
      exact tsum_eq_sum fun z hz => by
        rw [show ψ z = 0 from hZ z hz, zero_smul]
    rw [e]
    refine Finset.measurable_sum _ fun z _ => Measurable.of_eval fun i => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine ((Finset.measurable_sum _ fun a _ => ?_).sub_const _).const_mul _
    exact (hpair z a).const_mul _
  have hkFm : Measurable kF :=
    measurable_kernelMean_gradField χ hχ.contDiff.continuous L y b.1 hvolt
  have hkJm : Measurable kJ :=
    measurable_kernelMean_fluxField hreg hd1 hρ χ hχ.contDiff.continuous L y b.2 hpair
  have hJKm : Measurable fun x => J x - W.Km *ᵥ G x :=
    hJm.sub ((LinearMap.continuous_of_finiteDimensional
      (Matrix.toLin' W.Km)).measurable.comp hGm)
  have hRdef : R = ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ G x) +
      ENNReal.ofReal (W.U / F.U) * meanNormSq V (fun x => W.A⁻¹ *ᵥ (J x - W.Km *ᵥ G x)) := rfl
  set IG := meanNormSq V (fun x => kF x - G x) with hIG
  set IJ := meanNormSq V (fun x => kJ x - J x) with hIJ
  set P : ℝ := (2 * K) ^ Cb with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos h2K0 _
  have h1 : meanNormSq V (fun x => W.A *ᵥ kF x) ≤
      2 * meanNormSq V (fun x => W.A *ᵥ G x) + ENNReal.ofReal (2 * P * W.U) * IG := by
    unfold meanNormSq at hIG ⊢
    rw [hIG, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((measurable_vecNormSq_mulVec W.A hGm).const_mul 2)]
    refine lintegral_mono fun x => ?_
    dsimp only
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (vecNormSq_nonneg _))
        (mul_nonneg (by positivity) (vecNormSq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : W.A *ᵥ kF x = W.A *ᵥ G x + W.A *ᵥ (kF x - G x) := by
      rw [← mulVec_add, add_sub_cancel]
    rw [e]
    refine (vecNormSq_add_le_two _ _).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_left (hb2 _) zero_le_two).trans_eq (by ring)
  have h2 : meanNormSq V (fun x => W.A⁻¹ *ᵥ (kJ x - W.Km *ᵥ kF x)) ≤
      2 * meanNormSq V (fun x => W.A⁻¹ *ᵥ (J x - W.Km *ᵥ G x)) +
        ENNReal.ofReal (4 * P) * (IG + IJ) := by
    have hfm : Measurable fun x => ENNReal.ofReal (vecNormSq (kF x - G x)) :=
      (continuous_vecNormSq.measurable.comp (hkFm.sub hGm)).ennreal_ofReal
    unfold meanNormSq at hIG hIJ ⊢
    rw [hIG, hIJ, ← lintegral_add_left hfm, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left ((measurable_vecNormSq_mulVec W.A⁻¹ hJKm).const_mul 2)]
    refine lintegral_mono fun x => ?_
    dsimp only
    rw [← ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (vecNormSq_nonneg _))
        (mul_nonneg (by positivity) (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : W.A⁻¹ *ᵥ (kJ x - W.Km *ᵥ kF x) = W.A⁻¹ *ᵥ (J x - W.Km *ᵥ G x) +
        (W.A⁻¹ *ᵥ (kJ x - J x) - W.A⁻¹ *ᵥ (W.Km *ᵥ (kF x - G x))) := by
      simp only [mulVec_sub]
      abel
    rw [e]
    refine (vecNormSq_add_le_two _ _).trans (add_le_add_right ?_ _)
    have h3 := hinv (kJ x - J x)
    have h4 := hb4 (kF x - G x)
    have h5 := vecNormSq_sub_le_two (W.A⁻¹ *ᵥ (kJ x - J x))
      (W.A⁻¹ *ᵥ (W.Km *ᵥ (kF x - G x)))
    refine (mul_le_mul_of_nonneg_left h5 zero_le_two).trans ?_
    linear_combination 4 * h3 + 4 * h4
  have hUi : 0 ≤ F.U⁻¹ := (inv_pos.2 hU0).le
  have hWU : 0 ≤ W.U / F.U := (div_pos hW0 hU0).le
  have h3 : ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ kF x) +
      ENNReal.ofReal (W.U / F.U) * meanNormSq V (fun x => W.A⁻¹ *ᵥ (kJ x - W.Km *ᵥ kF x)) ≤
      2 * R + ENNReal.ofReal (6 * P * (W.U / F.U)) * (IG + IJ) := by
    refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans ?_
    have e1 : ENNReal.ofReal F.U⁻¹ * (ENNReal.ofReal (2 * P * W.U) * IG) ≤
        ENNReal.ofReal (2 * P * (W.U / F.U)) * (IG + IJ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hUi]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_self_add
      ring
    have e2 : ENNReal.ofReal (W.U / F.U) * (ENNReal.ofReal (4 * P) * (IG + IJ)) =
        ENNReal.ofReal (4 * P * (W.U / F.U)) * (IG + IJ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hWU, mul_comm (W.U / F.U)]
    have e3 : ENNReal.ofReal (6 * P * (W.U / F.U)) =
        ENNReal.ofReal (2 * P * (W.U / F.U)) + ENNReal.ofReal (4 * P * (W.U / F.U)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hWU)
        (mul_nonneg (by positivity) hWU)]
      congr 1
      ring
    rw [hRdef, e3, add_mul, mul_add, mul_add (ENNReal.ofReal (W.U / F.U)), e2,
      mul_add 2, mul_left_comm (ENNReal.ofReal F.U⁻¹), mul_left_comm (ENNReal.ofReal (W.U / F.U))]
    rw [add_add_add_comm]
    exact add_le_add le_rfl (add_le_add e1 le_rfl)
  refine h3.trans (add_le_add (mul_le_mul_left ?_ _) ?_)
  · rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by rw [hCdef]; linarith)
  -- the error of the samples
  refine (mul_le_mul_right hsamples _).trans ?_
  have hl0 : 0 < l := by linarith
  have hfac : 6 * P * (W.U / F.U) * (F.U / l ^ 2) ≤ (2 * K) ^ (6 + 2 * Cb) * (W.U / r ^ 2) := by
    have e : 6 * P * (W.U / F.U) * (F.U / l ^ 2) = 6 * P * W.U / l ^ 2 := by
      field_simp
    have hlr : r ^ 2 ≤ P * l ^ 2 := by
      have h1' : r * (2 * K) ^ (-Cb / 2) ≤ l := le_max_right _ _
      have h2' := pow_le_pow_left₀ (mul_nonneg hr0.le (Real.rpow_nonneg h2K0.le _)) h1' 2
      rw [mul_pow, ← Real.rpow_mul_natCast h2K0.le] at h2'
      have e1 : -Cb / 2 * ((2 : ℕ) : ℝ) = -Cb := by
        push_cast
        ring
      rw [e1, Real.rpow_neg h2K0.le, ← hP, ← div_eq_mul_inv, div_le_iff₀ hP0] at h2'
      linarith
    have h6 : (6 : ℝ) ≤ (2 * K) ^ (6 : ℝ) := self_le_two_mul_rpow hK (by norm_num)
    have e2 : (2 * K) ^ (6 + 2 * Cb) = (2 * K) ^ (6 : ℝ) * (P * P) := by
      rw [Real.rpow_add h2K0, show (2 : ℝ) * Cb = Cb + Cb from two_mul _, Real.rpow_add h2K0]
    rw [e, e2, div_le_iff₀ (pow_pos hl0 2)]
    have h7 : W.U ≤ P * l ^ 2 * (W.U / r ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 2), mul_comm (P * l ^ 2)]
      exact mul_le_mul_of_nonneg_left hlr hW0.le
    calc 6 * P * W.U ≤ (2 * K) ^ (6 : ℝ) * P * (P * l ^ 2 * (W.U / r ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h6 hP0.le) h7 hW0.le
            (mul_nonneg (Real.rpow_nonneg h2K0.le _) hP0.le)
      _ = (2 * K) ^ (6 : ℝ) * (P * P) * (W.U / r ^ 2) * l ^ 2 := by ring
  have h8 : ENNReal.ofReal (6 * P * (W.U / F.U)) *
      (lossFactor K F.U Cc δ * ENNReal.ofReal (F.U / l ^ 2)) ≤
      lossFactor K F.U (6 + 2 * Cb + Cc) δ * ENNReal.ofReal (W.U / r ^ 2) := by
    have h9 : ENNReal.ofReal (6 * P * (W.U / F.U)) * ENNReal.ofReal (F.U / l ^ 2) ≤
        ENNReal.ofReal ((2 * K) ^ (6 + 2 * Cb)) * ENNReal.ofReal (W.U / r ^ 2) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hWU),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h2K0.le _)]
      exact ENNReal.ofReal_le_ofReal hfac
    rw [mul_left_comm]
    refine (mul_le_mul_right h9 _).trans ?_
    rw [← mul_assoc, mul_comm (lossFactor K F.U Cc δ)]
    exact mul_le_mul_left (ofReal_mul_lossFactor hK le_rfl) _
  exact h8.trans (mul_le_mul_left
    (lossFactor_mono hK hU0.le (by rw [hCdef]; linarith)) _)

end HDHC
