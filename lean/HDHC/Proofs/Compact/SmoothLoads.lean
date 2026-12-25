module

public import HDHC.Statements.Compact.SmoothLoads
public import HDHC.Proofs.Compact.SmoothLoads.Modes

/-!
# One random bound for all smooth loads

Target `SmoothLoads.Stmt`, node C2. The corrections of the modes are the local minimizers
(`LocalMinimizer.Stmt`, a hypothesis), and the moments of their costs come from `CompactBound`,
applied to the mode divided by `C (1 + |n|)^{m₀}`.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC

open LoadK6 in
theorem SmoothLoads.proof_of (hmin : LocalMinimizer.Stmt) : SmoothLoads.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd3 _ hth hsh _ hcb c E hc hE
  have hd : 1 ≤ d := by omega
  obtain ⟨Gcb, hGcb, hC⟩ := hcb c E hc hE
  obtain ⟨c₀, hc₀⟩ := exists_series_bounds d m₀ hd
  obtain ⟨C₁, hC₁, hcut⟩ := exists_modeCutoff d m₀ hd
  set G := max Gcb 1 with hGdef
  have hG1 : 1 ≤ G := le_max_right _ _
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  set A₀ : ℝ := 4 * d * C₁ ^ 2 with hA₀
  have hA₀1 : 1 ≤ A₀ := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁
    exact one_le_mul_of_one_le_of_one_le (by linarith) h2
  choose CC _ hCC using fun p : {p : ℝ × ℝ // 1 ≤ p.1 ∧ 0 < p.2} => hC p.1.1 p.1.2 p.2.1 p.2.2
  set profM : ℝ → ℝ → ℝ := fun q δ =>
    if h : 1 ≤ q ∧ 0 < δ then CC ⟨(q, δ), h⟩ + Real.logb 2 A₀ else 0 with hprofM
  refine ⟨G, fun q δ => max (profM q δ) 0 + G * d + c₀, hG0,
    fun n S _ _ V K hn hK hV F hF => ?_⟩
  intro L h
  have := hV.isProbabilityMeasure
  have hU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hR : HasRadiusGE L 1 := hasRadiusGE_one hd hF.one_le (by linarith [hsh.half_lt])
    (hth.one_level β e c E hsh hc hE n S V K hn hK hV F hF).2.1
  set r := F.radius β e E K with hr
  have hr0 : 0 < r := level_radius_pos hd (by linarith) hU hR
  have hL : L.PosDef := (level_posDef_A hF).smul hr0
  set Γ := (2 * K) ^ G with hΓdef
  have h2K : 2 < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hΓ2 : 2 ≤ Γ := by
    refine h2K.le.trans ?_
    conv_lhs => rw [← Real.rpow_one (2 * K)]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 hG1
  have hΓ : 1 ≤ Γ := one_le_two.trans hΓ2
  have hh : d + 1 ≤ h := by omega
  set s : ℝ := (F.U * r ^ 2)⁻¹ with hsdef
  have hs : 0 < s := inv_pos.2 (mul_pos hU (pow_pos hr0 2))
  obtain ⟨en, βc, hβ, hβf, hen1, y, j, hym, hjm, hcorr', hbd, hloc', hmin'⟩ :=
    exists_level_modes hmin hd hF hr0 L rfl hL hΓ
  set 𝒬 : Sample d S → (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n) := fun x z =>
    priceQ F.U (F.field x z) fun _ => s * contactArea d n with h𝒬def
  have hfm : ∀ z a b, Measurable fun x : Sample d S => F.field x z a b := fun z a b =>
    ((hF.measurable_net a b).comp (measurable_pi_apply z)).const_mul _
  have h𝒬 : ∀ z X, Measurable fun x => 𝒬 x z X := fun z X =>
    measurable_priceQ (hfm z) (fun _ => measurable_const) X
  have h𝒬0 : ∀ x z, ∀ X ∈ zeroPairs d n, 0 ≤ 𝒬 x z X := fun x z X hX =>
    priceQ_nonneg (fun _ => mul_nonneg hs.le (contactArea_pos d n).le) hX
  have hgood := ae_isGoodCell hF
  have hmom : ∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∀ k m, lqNorm q (fun x =>
        (volume (ellipsoid (0 : Vec d) L))⁻¹ *
          modeCost (𝒬 x) L k en (fun ν => y k ν x) (fun ν => j k ν x) m) V.law ≤
      lossFactor K F.U (profM q δ) δ * ENNReal.ofReal (freqSize m ^ (2 * m₀)) := by
    intro q δ hq hδ k m
    have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
    set c' : ℝ := C₁ * freqSize m ^ m₀ with hc'
    have hc'0 : 0 < c' :=
      mul_pos (lt_of_lt_of_le one_pos hC₁) (pow_pos (freqSize_pos m) _)
    set X : Bool × Fin (2 * d) → Sample d S → ℝ≥0∞ := fun p x =>
      (volume (ellipsoid (0 : Vec d) L))⁻¹ *
        formCost (𝒬 x) (modeLoad L k en (m, p.1, p.2)) (y k (m, p.1, p.2) x)
          (j k (m, p.1, p.2) x) with hX
    have hXm : ∀ p, Measurable (X p) := fun p =>
      (measurable_formCost h𝒬 _ (hym k _) (hjm k _)).const_mul _
    have hsum : (fun x => (volume (ellipsoid (0 : Vec d) L))⁻¹ *
        modeCost (𝒬 x) L k en (fun ν => y k ν x) (fun ν => j k ν x) m) =
        fun x => ∑ p, X p x := by
      funext x
      rw [Fintype.sum_prod_type, modeCost, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hone : ∀ p, lqNorm q (X p) V.law ≤
        lossFactor K F.U (CC ⟨(q, δ), hq, hδ⟩) δ * ENNReal.ofReal (c' ^ 2) := by
      intro p
      set θ : Vec d → ℝ := fun v => patchMode loadPlateau L k m p.1 v / c' with hθ
      have hθcut : IsCutoff L (patchCenter L k) m₀ θ := hcut L hL k m p.1
      have hle : ∀ᵐ x ∂V.law, X p x ≤
          localMin F x r (patchCenter L k) θ (c' • en p.2) ((2 * K) ^ Gcb) := by
        filter_upwards [hgood] with x hx
        exact hmin' k m p x hx θ c' (fun v => div_mul_cancel₀ _ hc'0.ne') _
          (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      refine (CompactK2.lqNorm_mono_ae hq0.le hle).trans ?_
      refine (hCC ⟨(q, δ), hq, hδ⟩ n S V K hn hK hV F hF (patchCenter L k) (c' • en p.2) θ
        hθcut).trans (le_of_eq ?_)
      rw [level_form_smul, hen1, mul_one]
    rw [hsum]
    refine (CompactK2.lqNorm_sum_le hq _ fun p _ => (hXm p).aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun p _ => hone p).trans ?_
    have hcard : ((Finset.univ : Finset (Bool × Fin (2 * d))).card : ℝ≥0∞) =
        ENNReal.ofReal (4 * d) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        ← ENNReal.ofReal_natCast]
      congr 1
      push_cast
      ring
    have hsq : c' ^ 2 = C₁ ^ 2 * freqSize m ^ (2 * m₀) := by
      rw [hc', mul_pow, ← pow_mul, mul_comm m₀]
    have hprof : profM q δ = CC ⟨(q, δ), hq, hδ⟩ + Real.logb 2 A₀ := dite_eq_left ⟨hq, hδ⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hsq, ENNReal.ofReal_mul (sq_nonneg C₁), hprof]
    have hmain : ENNReal.ofReal A₀ * lossFactor K F.U (CC ⟨(q, δ), hq, hδ⟩) δ ≤
        lossFactor K F.U (CC ⟨(q, δ), hq, hδ⟩ + Real.logb 2 A₀) δ := by
      refine CompactK2.ofReal_mul_lossFactor_le (by linarith) hU.le ?_
      have h1 : (0 : ℝ) ≤ Real.logb 2 A₀ := Real.logb_nonneg one_lt_two hA₀1
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow zero_le_two h2K.le h1)
      exact (Real.rpow_logb two_pos (by norm_num) (lt_of_lt_of_le one_pos hA₀1)).symm
    refine le_trans (le_of_eq ?_) (mul_le_mul' hmain le_rfl)
    rw [hA₀, ENNReal.ofReal_mul (p := 4 * (d : ℝ)) (by positivity)]
    ring
  obtain ⟨Z, hZt, hZb, hZl⟩ := hc₀ G profM n S V.law K F.U L F.form en βc hG0 hK hF.one_le hL
    hR hβ hβf y j hym hjm hcorr' hbd 𝒬 h𝒬 h𝒬0 hmom
  refine ⟨seriesFamily L βc y j, Z,
    isLoadFamily_series hbd hd hL hh V.law F.net hym hjm hcorr' hloc', hZt, ?_, ?_⟩
  · intro k x x' hxx
    have hsub : cellsMeeting (patch L k) ⊆ patchCells L Γ k := by
      intro z ⟨v, hv, hz⟩
      exact ⟨v, hv, ellipsoid_smul_subset _ _ zero_le_two hΓ2 hz⟩
    refine hZl k x x' (fun ν => hloc' k ν x x' fun z hz => by rw [hxx z hz]) fun z hz => ?_
    have h1 : x z = x' z := hxx z (hz.elim id fun h => hsub h)
    change priceQ F.U ((√F.U)⁻¹ • F.net (x z)) _ = priceQ F.U ((√F.U)⁻¹ • F.net (x' z)) _
    rw [h1]
  · obtain ⟨Kp, _, hpatch⟩ := exists_patches_bound (d := d) hd
    filter_upwards [hZb, hgood] with x hx hg
    intro b hb
    set Y := seriesFamily L βc y j with hY
    have hcY : ∀ k, IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x) :=
      isCorrection_series hbd hd hh hcorr' hb x
    have hsumc : ∀ z, IsZeroTotal (Y.sumCurrent b x z) := by
      intro z
      obtain ⟨Fz, _, hFz⟩ := hpatch L hL hR Γ hΓ z
      exact isZeroTotal_sumCurrent Y b x hcY z Fz hFz
    obtain ⟨h1, h2⟩ := hx b hb
    constructor
    · rw [loadCost_eq_formCost F x hs.le hg b _ _ hsumc]
      exact h1
    · intro k
      rw [loadCost_eq_formCost F x hs.le hg _ _ _ (hcY k).isCurrentField.1]
      exact h2 k

end HDHC
