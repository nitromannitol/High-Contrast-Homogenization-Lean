module

public import HDHC.Statements.Compact.LowerLevelLoads
public import HDHC.Proofs.Compact.LowerLevelLoads.FormBound
public import HDHC.Proofs.Compact.LowerLevelLoads.Mode
public import HDHC.Proofs.Compact.LowerLevelLoads.Moments
public import HDHC.Proofs.Walk.LossMoments

/-!
# Loads corrected at a lower level

Target `LowerLevelLoads.Stmt`, node C3a. The family is that of the lower level `W`. For an upper
level `F` the price is compared along the chain, the mass term is bounded by (5.7) on the box around
each cell, the maximum of the weights has moments by (6.16), and the price at the level `W` of a
mode is bounded by `CompactBound` at that level.

The hypotheses are `LocalMinimizer.Stmt`, `LevelEnvironment.Stmt` and `StartSolutions.Stmt`; the
last two give the bound of the Euclidean length of a load by the form of `W`.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC

open LoadK6 in
theorem LowerLevelLoads.proof_of (hmin : LocalMinimizer.Stmt) (hlev : LevelEnvironment.Stmt)
    (hsol : StartSolutions.Stmt) : LowerLevelLoads.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd3 hcmp hth hsh _ hcb c E hc hE
  have hd : 1 ≤ d := by omega
  obtain ⟨Gcb, hGcb, hC⟩ := hcb c E hc hE
  obtain ⟨c₀, hc₀⟩ := exists_series_bounds d m₀ hd
  obtain ⟨C₁, hC₁, hcut⟩ := exists_modeCutoff d m₀ hd
  obtain ⟨kpm, hPM⟩ := exists_pairMassBound d hd
  obtain ⟨κmc, hκmc, hform⟩ := exists_level_normSq_le hlev hsol d 𝔟 c hd3 hc
  obtain ⟨Cch, hCch, hch⟩ := hth.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  choose cpm hcpm1 hcpm using hPM
  choose cup hcup1 hcup using fun s : WalkConst => exists_flatBound d s.c hd
  choose CC _ hCC using fun p : {p : ℝ × ℝ // 1 ≤ p.1 ∧ 0 < p.2} => hC p.1.1 p.1.2 p.2.1 p.2.2
  set G := max Gcb 1 with hGdef
  have hG1 : 1 ≤ G := le_max_right _ _
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hE0 : 0 ≤ E := (hth.nonneg e c).trans hE
  set nbox : ℝ := (2 * kpm + 1 : ℝ) ^ d with hnbox
  have hnbox0 : 0 ≤ nbox := pow_nonneg (by positivity) _
  set bb : ℝ := max 1 (max (nbox * (1 + √d) ^ d * 2 ^ d + d * G + d * (Cch + E))
    (d * (β + 1 / 2))) with hbb
  have hbb1 : 1 ≤ bb := le_max_left _ _
  have hβ0 : 0 ≤ β + 1 / 2 := by linarith [hsh.half_lt]
  choose cL _ hcL using fun p : {p : WalkConst × ℝ × ℝ × ℝ //
      0 ≤ p.2.1 ∧ 1 ≤ p.2.2.1 ∧ 0 < p.2.2.2} =>
    LossMoments.proof d p.1.1 (p.1.2.1 + cpm p.1.1 + cup p.1.1 + 1) bb 2 p.1.2.2.1 p.1.2.2.2 hd
      (by linarith [p.2.1, hcpm1 p.1.1, hcup1 p.1.1]) hbb1 one_lt_two p.2.2.1 p.2.2.2
  set M0 : WalkConst → ℕ → ℝ := fun s N =>
    4 * d * C₁ ^ 2 * (𝔟.compare ^ N + nbox * cpm s * (2 * 𝔟.compare ^ N + 1 + 4 * cup s)) *
      (1 + nbox * (1 + √d) ^ d) with hM0def
  set profM : WalkConst → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun s N A a q δ =>
    if h : 0 ≤ a ∧ 1 ≤ q ∧ 0 < δ then
      cL ⟨(s, a, 2 * q, δ / 2), h.1, by dsimp only; linarith [h.2.1], half_pos h.2.2⟩ +
        max (CC ⟨(2 * q, δ / 2), by dsimp only; linarith [h.2.1], half_pos h.2.2⟩) 0 +
        A + κmc + d * G + Real.logb 2 (M0 s N)
    else 0 with hprofM
  refine ⟨G, fun s N A a q δ => max (profM s N A a q δ) 0 + G * d + c₀, fun s => s.k, hG0,
    fun n S _ _ V K hn hK hV W hW => ?_⟩
  intro L h
  have := hV.isProbabilityMeasure
  have hWU : 0 < W.U := lt_of_lt_of_le one_pos hW.one_le
  have hrad := hth.one_level β e c E hsh hc hE n S V K hn hK hV W hW
  have hR : HasRadiusGE L 1 :=
    hasRadiusGE_one hd hW.one_le (by linarith [hsh.half_lt]) hrad.2.1
  set R := W.radius β e E K with hRdef
  have hR0 : 0 < R := level_radius_pos hd (by linarith) hWU hR
  have hR1 : 1 ≤ R :=
    (Real.one_le_rpow hW.one_le (by linarith [hsh.half_lt])).trans hrad.1
  have hWR : W.U ≤ R ^ 2 := by
    have h1 : W.U ^ (1 / 2 : ℝ) ≤ R :=
      (Real.rpow_le_rpow_of_exponent_le hW.one_le hsh.half_lt.le).trans hrad.1
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hWU.le _) h1 2
    rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hWU.le] at h2
  have hL : L.PosDef := (level_posDef_A hW).smul hR0
  set Γ := (2 * K) ^ G with hΓdef
  have h2K : 2 < 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hΓ2 : 2 ≤ Γ := by
    refine h2K.le.trans ?_
    conv_lhs => rw [← Real.rpow_one (2 * K)]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 hG1
  have hΓ : 1 ≤ Γ := one_le_two.trans hΓ2
  have hΓ0 : 0 < Γ := lt_of_lt_of_le one_pos hΓ
  have hh : d + 1 ≤ h := by omega
  obtain ⟨en, βc, hβ, hβf, hen1, y, j, hym, hjm, hcorr', hbd, hloc', hmin'⟩ :=
    exists_level_modes hmin hd hW hR0 L rfl hL hΓ
  refine ⟨seriesFamily L βc y j, isLoadFamily_series hbd hd hL hh V.law W.net hym hjm hcorr' hloc',
    fun s N A a F m κ₀ t hA ha hml hchain ht ht0 => ?_⟩
  have hF := hml.level
  have hEnv := hml.environment
  have hFU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hcmp1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) hcmp
  obtain ⟨hUU, hcomp⟩ := chain_unitPrice_le (zero_le_one.trans hcmp1) N F hF hchain
  -- the good samples
  have hnet : ∀ᵐ x ∂V.law, IsNetworkField F.U s.c κ₀ (F.field x) (fun z => V.weight (x z)) :=
    hEnv.isNetworkField
  have hspeed : ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
    hEnv.isSpeedMass
  have hadm : ∀ᵐ x ∂V.law, ∃ D : MassData d n s.N,
      D.IsAdmissible F.U s.c (F.field x) (fun z => V.weight (x z)) ∧ m x = D.mass :=
    hml.admissible
  have hm0 : ∀ᵐ x ∂V.law, ∀ y', 0 ≤ m x y' := by
    filter_upwards [hspeed] with x hx y'
    exact (contactArea_pos d n).le.trans (hx.area_le y')
  have hgoodF : ∀ᵐ x ∂V.law, ∀ z, IsGoodCell (F.field x z) := by
    filter_upwards [hnet] with x hx z
    exact ⟨(hx.regular z).isNetwork, (hx.regular z).isIrreducible⟩
  have hgoodW := ae_isGoodCell hW
  set 𝒬 : Sample d S → (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n) := fun x =>
    massQ V F (m x) t a x with h𝒬def
  have hfm : ∀ z c₁ c₂, Measurable fun x : Sample d S => F.field x z c₁ c₂ := fun z c₁ c₂ =>
    ((hF.measurable_net c₁ c₂).comp (measurable_pi_apply z)).const_mul _
  have hwm : ∀ z, Measurable fun x : Sample d S => V.weight (x z) := fun z =>
    hV.measurable_weight.comp (measurable_pi_apply (X := fun _ : Fin d → ℤ => S) z)
  have h𝒬 : ∀ z X, Measurable fun x => 𝒬 x z X := by
    intro z X
    change Measurable fun x : Sample d S => |V.weight (x z)| ^ a *
      priceQ F.U (F.field x z) (fun c => if c.positive then t⁻¹ * max (m x (glue z c)) 0 else 0) X
    refine (Measurable.pow_const (continuous_abs.measurable.comp (hwm z)) a).mul
      (measurable_priceQ (hfm z) (fun c => ?_) X)
    by_cases hp : c.positive = true
    · simp only [ite_eq_left hp]
      exact ((hEnv.measurable_mass _).max measurable_const).const_mul _
    · simp only [ite_eq_right hp]
      exact measurable_const
  have h𝒬0 : ∀ x z, ∀ X ∈ zeroPairs d n, 0 ≤ 𝒬 x z X := fun x z X hX =>
    massQ_nonneg V F (m x) ht0 a x z hX
  have hmom : ∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∀ k m', lqNorm q (fun x =>
        (volume (ellipsoid (0 : Vec d) L))⁻¹ *
          modeCost (𝒬 x) L k en (fun ν => y k ν x) (fun ν => j k ν x) m') V.law ≤
      lossFactor K F.U (profM s N A a q δ) δ * ENNReal.ofReal (freqSize m' ^ (2 * m₀)) := by
    intro q δ hq hδ k m'
    have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
    have h2q : 1 ≤ 2 * q := by linarith
    set B := volume (ellipsoid (0 : Vec d) L) with hB
    have hdet : L.det ≠ 0 := hL.det_pos.ne'
    have hB0 : B ≠ 0 := by
      rw [hB, volume_ellipsoid]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 hdet)).ne' volume_unit_ellipsoid_ne_zero
    have hBt : B ≠ ⊤ := by
      rw [hB, volume_ellipsoid]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_unit_ellipsoid_ne_top
    set Zs : Finset (Fin d → ℤ) := (finite_patchCells L Γ k).toFinset with hZs
    have hZc : (Zs : Set (Fin d → ℤ)) = patchCells L Γ k := (finite_patchCells L Γ k).coe_toFinset
    set Ab := Zs.biUnion (latticeBox kpm) with hAb
    set KA : ℝ := nbox * (Γ + √d) ^ d with hKA
    have hKA0 : 0 ≤ KA :=
      mul_nonneg hnbox0 (pow_nonneg (add_nonneg hΓ0.le (Real.sqrt_nonneg _)) _)
    have hZm : ∀ z ∈ Zs, z ∈ cellsMeeting (ellipsoid (patchCenter L k) (Γ • L)) := fun z hz =>
      (finite_patchCells L Γ k).mem_toFinset.1 hz
    have hcardB : (Ab.card : ℝ≥0∞) ≤ ENNReal.ofReal KA * B :=
      card_box_cells_le hR hΓ0 (patchCenter L k) kpm Zs hZm
    have hcard : (Ab.card : ℝ) ≤ (2 * K * F.U) ^ bb := by
      have hop : opNorm L ≤ (2 * K) ^ (Cch + E) * F.U ^ (β + 1 / 2) :=
        (hch β E hsh hE n S V K hn hK hV W W hW rfl).2.2.2.2.2.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hWU.le hUU hβ0)
            (Real.rpow_nonneg h2K0.le _))
      exact card_box_cells_le_rpow hR hK.le hF.one_le hG0 (patchCenter L k) kpm Zs hZm hop
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
    -- the maximum of the weights
    set pw : ℝ := a + cpm s + cup s + 1 with hpw
    set Yf : Sample d S → ℝ≥0∞ := fun x => Ab.sup fun z => ENNReal.ofReal (V.weight (x z)) ^ pw
      with hYf
    have hYfm : Measurable Yf := by
      have e : Yf = Ab.sup fun z x => ENNReal.ofReal (V.weight (x z)) ^ pw := by
        funext x
        rw [Finset.sup_apply]
      rw [e]
      exact Finset.sup_induction (p := fun f : Sample d S → ℝ≥0∞ => Measurable f)
        measurable_const (fun f hf g hg => Measurable.sup hf hg)
        fun z _ => (hwm z).ennreal_ofReal.pow_const _
    set cl := cL ⟨(s, a, 2 * q, δ / 2), ha, h2q, half_pos hδ⟩ with hcl
    have hYfb : lqNorm (2 * q) Yf V.law ≤ lossFactor K F.U cl (δ / 2) :=
      (hcL ⟨(s, a, 2 * q, δ / 2), ha, h2q, half_pos hδ⟩ n S (F.walkEnv V m κ₀) K F.U hK.le
        hF.one_le hEnv F.U Ab hF.one_le hcard).1
    -- one mode
    set cc := CC ⟨(2 * q, δ / 2), h2q, half_pos hδ⟩ with hcc
    set c' : ℝ := C₁ * freqSize m' ^ m₀ with hc'
    have hc'0 : 0 < c' :=
      mul_pos (lt_of_lt_of_le one_pos hC₁) (pow_pos (freqSize_pos m') _)
    set Λ : ℝ := 𝔟.compare ^ N with hΛ
    have hΛ0 : 0 ≤ Λ := pow_nonneg (zero_le_one.trans hcmp1) _
    set Const : ℝ := Λ + nbox * cpm s * (2 * K) ^ A *
      (2 * Λ + 1 + 4 * cup s * (2 * K) ^ κmc) with hConst
    have hcpm0 : 0 ≤ cpm s := zero_le_one.trans (hcpm1 s)
    have hcup0 : 0 ≤ cup s := zero_le_one.trans (hcup1 s)
    have hτ0 : 0 ≤ (2 * K) ^ A := Real.rpow_nonneg h2K0.le _
    have hκ₂0 : 0 ≤ (2 * K) ^ κmc := Real.rpow_nonneg h2K0.le _
    have hConst0 : 0 ≤ Const := by
      rw [hConst]
      positivity
    have htτ : t⁻¹ ≤ (2 * K) ^ A / (F.U * R ^ 2) := by
      have h1 : 0 < F.U * R ^ 2 := mul_pos hFU (pow_pos hR0 2)
      have h2 : 0 < (2 * K) ^ (-A) * (F.U * R ^ 2) := mul_pos (Real.rpow_pos_of_pos h2K0 _) h1
      refine (inv_anti₀ h2 ht).trans_eq ?_
      rw [mul_inv, Real.rpow_neg h2K0.le, inv_inv, ← div_eq_mul_inv]
    have hen : ∀ l, vecNormSq (en l).1 + vecNormSq (en l).2 ≤ (2 * K) ^ κmc * W.U := by
      intro l
      have h5 := hform n S V K hn hK hV W hW (en l)
      rwa [hen1, mul_one] at h5
    set X' : Bool × Fin (2 * d) → Sample d S → ℝ≥0∞ := fun p x =>
      B⁻¹ * formCost (𝒬 x) (modeLoad L k en (m', p.1, p.2)) (y k (m', p.1, p.2) x)
        (j k (m', p.1, p.2) x) with hX'
    set XW : Bool × Fin (2 * d) → Sample d S → ℝ≥0∞ := fun p x =>
      B⁻¹ * formCost (fun z => priceQ W.U (W.field x z) fun _ =>
          (W.U * R ^ 2)⁻¹ * contactArea d n)
        (modeLoad L k en (m', p.1, p.2)) (y k (m', p.1, p.2) x) (j k (m', p.1, p.2) x) with hXW
    have hX'm : ∀ p, Measurable (X' p) := fun p =>
      (measurable_formCost h𝒬 _ (hym k _) (hjm k _)).const_mul _
    have hWfm : ∀ z c₁ c₂, Measurable fun x : Sample d S => W.field x z c₁ c₂ := fun z c₁ c₂ =>
      ((hW.measurable_net c₁ c₂).comp (measurable_pi_apply z)).const_mul _
    have hXWm : ∀ p, Measurable (XW p) := fun p =>
      (measurable_formCost (fun z X => measurable_priceQ (hWfm z) (fun _ => measurable_const) X)
        _ (hym k _) (hjm k _)).const_mul _
    have hcardle : B⁻¹ * (Ab.card : ℝ≥0∞) ≤ ENNReal.ofReal KA := by
      refine (mul_le_mul' le_rfl hcardB).trans_eq ?_
      rw [mul_left_comm, ENNReal.inv_mul_cancel hB0 hBt, mul_one]
    have hpoint : ∀ p, ∀ᵐ x ∂V.law,
        X' p x ≤ ENNReal.ofReal Const * (Yf x * (XW p x + ENNReal.ofReal KA)) := by
      intro p
      filter_upwards [hnet, hm0, hadm, hgoodF, hgoodW, hcomp, hV.one_le_weight]
        with x hnx hmx had hgF hgW hcx hwx
      have hmain := formCost_mode_le V F W (hcpm1 s) (hcpm s) (hcup1 s) (hcup s) hmx hnx had
        ht0 ha hτ0 hΛ0 hκ₂0 hR1 hWU hUU hWR htτ hgF hgW hwx hcx hL hΓ k en hen (m', p.1, p.2)
        Zs hZc (hcorr' k (m', p.1, p.2) x) (Y := Yf x)
        (fun z hz => Finset.le_sup (f := fun z => ENNReal.ofReal (V.weight (x z)) ^ pw) hz)
      rw [← hAb, ← hnbox, ← hConst] at hmain
      refine (mul_le_mul' le_rfl hmain).trans ?_
      have e : ∀ u v w z : ℝ≥0∞, B⁻¹ * (u * (v * (w + z))) = u * (v * (B⁻¹ * w + B⁻¹ * z)) := by
        intros
        ring
      rw [e]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl hcardle))
    have hWb : ∀ p, lqNorm (2 * q) (XW p) V.law ≤
        ENNReal.ofReal ((2 * K) ^ cc * W.U ^ (δ / 2) * c' ^ 2) := by
      intro p
      set θ : Vec d → ℝ := fun v => patchMode loadPlateau L k m' p.1 v / c' with hθ
      have hθcut : IsCutoff L (patchCenter L k) m₀ θ := hcut L hL k m' p.1
      have hle : ∀ᵐ x ∂V.law, XW p x ≤
          localMin W x R (patchCenter L k) θ (c' • en p.2) ((2 * K) ^ Gcb) := by
        filter_upwards [hgoodW] with x hx
        exact hmin' k m' p x hx θ c' (fun v => div_mul_cancel₀ _ hc'0.ne') _
          (Real.rpow_nonneg h2K0.le _)
          (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      refine (CompactK2.lqNorm_mono_ae (by linarith) hle).trans ?_
      refine (hCC ⟨(2 * q, δ / 2), h2q, half_pos hδ⟩ n S V K hn hK hV W hW (patchCenter L k)
        (c' • en p.2) θ hθcut).trans (le_of_eq ?_)
      rw [level_form_smul, hen1, mul_one]
      exact (ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg hWU.le _))).symm
    have hone : ∀ p, lqNorm q (X' p) V.law ≤
        ENNReal.ofReal (Const * ((2 * K) ^ cl * F.U ^ (δ / 2)) *
          ((2 * K) ^ cc * W.U ^ (δ / 2) * c' ^ 2 + KA)) := fun p =>
      lqNorm_le_of_product hq hYfm (hXWm p) hConst0
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU.le _))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hWU.le _))
          (sq_nonneg _)) hKA0 (hpoint p) hYfb (hWb p)
    -- the sum over the modes
    have hsum : (fun x => B⁻¹ * modeCost (𝒬 x) L k en (fun ν => y k ν x) (fun ν => j k ν x) m') =
        fun x => ∑ p, X' p x := by
      funext x
      rw [Fintype.sum_prod_type, modeCost, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hsum]
    refine (CompactK2.lqNorm_sum_le hq _ fun p _ => (hX'm p).aemeasurable).trans ?_
    refine (Finset.sum_le_sum fun p _ => hone p).trans ?_
    have hcardm : ((Finset.univ : Finset (Bool × Fin (2 * d))).card : ℝ≥0∞) =
        ENNReal.ofReal (4 * d) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        ← ENNReal.ofReal_natCast]
      congr 1
      push_cast
      ring
    have hprof : profM s N A a q δ =
        cl + max cc 0 + A + κmc + d * G + Real.logb 2 (M0 s N) := dite_eq_left ⟨ha, hq, hδ⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcardm, hprof]
    unfold lossFactor
    have h4d : (0 : ℝ) ≤ 4 * d := by positivity
    have hf1 : 1 ≤ freqSize m' ^ m₀ := one_le_pow₀ (one_le_freqSize m')
    have hfe : freqSize m' ^ (2 * m₀) = (freqSize m' ^ m₀) ^ 2 := by
      rw [← pow_mul, mul_comm]
    have hM01 : 1 ≤ M0 s N := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h2 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁
      have h3 : 1 ≤ 𝔟.compare ^ N := one_le_pow₀ hcmp1
      refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith) h2) ?_) ?_
      · refine h3.trans (le_add_of_nonneg_right ?_)
        exact mul_nonneg (mul_nonneg hnbox0 hcpm0) (by positivity)
      · exact le_add_of_nonneg_right (mul_nonneg hnbox0 (pow_nonneg (by positivity) _))
    have hbound : 4 * d * C₁ ^ 2 * Const * (1 + KA) ≤
        M0 s N * (2 * K) ^ (A + κmc + d * G) :=
      const_mul_card_le hK.le hG0 hA hκmc hΛ0 hnbox0 hcpm0 hcup0 h4d hΓdef hKA0 hKA
    rw [hfe, ← ENNReal.ofReal_mul h4d, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hFU.le _))]
    exact ENNReal.ofReal_le_ofReal (collect_constants hK.le hF.one_le hWU.le hUU hδ hf1 hC₁ hKA0
      hConst0 h4d hM01 hbound)
  obtain ⟨Z, hZt, hZb, hZl⟩ := hc₀ G (profM s N A a) n S V.law K F.U L W.form en βc hG0 hK
    hF.one_le hL hR hβ hβf y j hym hjm hcorr' hbd 𝒬 h𝒬 h𝒬0 hmom
  refine ⟨Z, hZt, fun k x x' hxx => ?_, ?_⟩
  · have hsub : cellsMeeting (patch L k) ⊆ patchCells L Γ k := by
      intro z ⟨v, hv, hz⟩
      exact ⟨v, hv, ellipsoid_smul_subset _ _ zero_le_two hΓ2 hz⟩
    have hself : ∀ z' ∈ patchCells L Γ k, x z' = x' z' := fun z' hz' =>
      hxx z' hz' z' (by
        simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
        exact ⟨fun i => by omega, fun i => by omega⟩)
    refine hZl k x x' (fun ν => hloc' k ν x x' fun z hz => by rw [hself z hz]) fun z hz => ?_
    have hz' : z ∈ patchCells L Γ k := hz.elim id fun h => hsub h
    have h1 := hself z hz'
    have h2 : F.field x z = F.field x' z := by
      change (√F.U)⁻¹ • F.net (x z) = (√F.U)⁻¹ • F.net (x' z)
      rw [h1]
    have h3 : (fun c : Terminal d n => if c.positive then t⁻¹ * max (m x (glue z c)) 0 else 0) =
        fun c => if c.positive then t⁻¹ * max (m x' (glue z c)) 0 else 0 := by
      funext c
      by_cases hp : c.positive = true
      · have h4 : (glue z c).1 = z := by simp [glue, hp]
        have h5 : m x (glue z c) = m x' (glue z c) :=
          hEnv.mass_local x x' _ fun w hw => hxx z hz' w (h4 ▸ hw)
        rw [ite_eq_left hp, ite_eq_left hp, h5]
      · rw [ite_eq_right hp, ite_eq_right hp]
    change massQ V F (m x) t a x z = massQ V F (m x') t a x' z
    unfold massQ
    rw [h1, h2, h3]
  · obtain ⟨Kp, _, hpatch⟩ := exists_patches_bound (d := d) hd
    filter_upwards [hZb, hgoodF, hm0, hV.one_le_weight] with x hx hgF hmx hwx
    intro b hb
    set Y := seriesFamily L βc y j with hY
    have hcY : ∀ k, IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x) :=
      isCorrection_series hbd hd hh hcorr' hb x
    have hsumc : ∀ z, IsZeroTotal (Y.sumCurrent b x z) := by
      intro z
      obtain ⟨Fz, _, hFz⟩ := hpatch L hL hR Γ hΓ z
      exact isZeroTotal_sumCurrent Y b x hcY z Fz hFz
    have hw0 : ∀ z, 0 ≤ V.weight (x z) := fun z => zero_le_one.trans (hwx z)
    obtain ⟨h1, h2⟩ := hx b hb
    constructor
    · rw [massCost_eq_formCost V F hmx ht0 a hgF hw0 b _ _ hsumc]
      exact h1
    · intro k
      rw [massCost_eq_formCost V F hmx ht0 a hgF hw0 _ _ _ (hcY k).isCurrentField.1]
      exact h2 k

end HDHC
