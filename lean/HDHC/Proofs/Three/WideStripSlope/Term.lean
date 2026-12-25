module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.FaceSlope
public import HDHC.Proofs.Compact.TrialCost
public import HDHC.Proofs.Three.WideStripSlope.None
public import HDHC.Proofs.Three.WideStripSlope.StripLoads
public import HDHC.Proofs.Three.WideStripSlope.TermCost
public import HDHC.Proofs.Three.WideStripSlope.TermData

/-!
# The terms `(I - P_{L'}) P_L` of the first slope

Helper of `WideStripSlope.Stmt`. `PotentialPrice.Stmt` bounds the load of the term,
`RandomLoads.Stmt` realizes it by a correction in the cube and `FaceValues.Stmt` compares the faces
with the centers.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (exists_cellPrice exists_cellData nearCells)
open HDHC.X7.Slope (stripConst one_le_stripConst)

namespace HDHC.H8

open TrialLoad

variable {d n : ℕ}

theorem add_two_lt_rpow {K G : ℝ} (hK : 1 < K) (hG : 0 ≤ G) :
    (2 * K) ^ G + 2 < (2 * K) ^ (G + 2) := by
  have h2K0 : 0 < 2 * K := by linarith
  have h1 : 1 ≤ (2 * K) ^ G := Real.one_le_rpow (by linarith) hG
  have h4 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith only [hK]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h2K0.le G)
  rw [Real.rpow_add h2K0]
  linarith only [h1, h5]

theorem exists_term_cost (d : ℕ) (β : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (hβ : IsShape β (1 / 2))
    (hm₀ : 2 ≤ m₀) : ∃ C₂₀ : ℝ, 0 ≤ C₂₀ ∧
    ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ →
    CompactBound d 𝔟 E₀ β (1 / 2) m₀ → ∀ (N : ℕ) (c E : ℝ), 1 ≤ N → 1 ≤ c → E₀ (1 / 2) c ≤ E →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → 2 * C₂₀ / N ≤ δ / 4 →
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cw : ℝ) (M : ℕ → ℝ), C₁ ≤ Cw → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ G : ℕ → Level d n S, IsLevelList 𝔟 V c N F G →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ),
      IsWideStrip z₀ L (F.rampWidth β Cw K) M ξ → ∀ (i : Fin N) (ς : Bool),
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L
          (fun x z a => termVolt (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x) (some (i, ς)) z a +
            cellVolt (y x) z a)
          (fun x z a => termCurr (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x) (some (i, ς)) z a +
            h x z a)
          (lossFactor K F.U C δ *
            ENNReal.ofReal (F.rampWidth β Cw K * (L : ℝ) ^ (d - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₂₀, hC₂₀, hdata⟩ := term_data d β m₀ hd hβ hm₀
  refine ⟨C₂₀, hC₂₀, ?_⟩
  intro 𝔟 E₀ h𝔟 hE₀ hCB N c E hN hc hE ρ χ hρ hχ δ hδ hNC
  obtain ⟨A, hA, hlev⟩ := exists_level_data d 𝔟 E₀ β hd hE₀ hβ c E hc hE
  obtain ⟨CD, Cm, p, hCD, hCm, hp, hdata⟩ :=
    hdata 𝔟 E₀ h𝔟 hE₀ hCB N c E hN hc hE ρ χ hρ hχ δ hδ hNC A hA
  obtain ⟨s, C₀, δ₁, MT, cw, hδ₁, -, hmass⟩ := exists_mass_decay d 𝔟 c hd hc
  obtain ⟨c₁, _, -, -, hcell⟩ := exists_cellData 𝔟 hd hc
  obtain ⟨k, hk, hprice⟩ := exists_cellPrice (d := d) hd1 c₁
  obtain ⟨CP, hCP, hPP⟩ := term_price d 𝔟 E₀ β c E (m₀ + d + 1) hd hE₀ hβ hc hE (by omega)
  obtain ⟨Gs, hGs, hSL⟩ := stripLoads RandomLoads.proof d 𝔟 E₀ β (1 / 2) m₀ hd h𝔟 hE₀ hβ hm₀
    hCB c E hc hE
  obtain ⟨Cf, hCf, hFE⟩ := isSmall_faceError FaceValues.proof d hd1
  have hE0 : 0 ≤ |E| := abs_nonneg E
  refine ⟨A + Gs + 4 * |E| + 5, by positivity, ?_⟩
  intro Cw M hCw
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℝ, Θ = stripConst d (m₀ + d + 1) M := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := hΘdef ▸ le_trans zero_le_one (one_le_stripConst hd1 _ _)
  obtain ⟨C₁f, hC₁f⟩ : ∃ C₁f : ℝ, C₁f = CP + 2 * Θ + CD + 2 * |E| := ⟨_, rfl⟩
  have hC₁f0 : 0 ≤ C₁f := hC₁f ▸ by positivity
  obtain ⟨Mm, hMm⟩ : ∃ Mm : ℝ, Mm = CP + 2 * Θ + 1 + Cm := ⟨_, rfl⟩
  have hMm0 : 0 ≤ Mm := hMm ▸ by positivity
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = CP + 2 * Θ + CD + 4 * |E| + 2 + Cm + 3 := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := hCs ▸ by positivity
  choose CSL hCSL hSL using fun j : ℕ =>
    hSL s j (p - 1) Mm C₁f δ (by linarith) hMm0 hC₁f0 hδ
  obtain ⟨CW, hCW, hins⟩ := TrialLoad.weight_insert d hd1 s k p (Cs + Cf) δ hp
    (add_nonneg hCs0 hCf) hδ
  obtain ⟨CSLs, hCSLs⟩ : ∃ CSLs : ℝ, CSLs = ∑ j ∈ Finset.range (N + 1), CSL j := ⟨_, rfl⟩
  have hCSLs0 : 0 ≤ CSLs := hCSLs ▸ Finset.sum_nonneg fun j _ => hCSL j
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = k * (1 + 1) * (16 * d) := ⟨_, rfl⟩
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hT1 : 1 ≤ T := hT ▸
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk (by norm_num))
      (by linarith)
  refine ⟨CSLs + CW + T + 4, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF G hG b u₁ u₂ hb hu z₀ L ξ hξ i ς
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = F.rampWidth β Cw K := ⟨_, rfl⟩
  have hwdef' : w = (2 * K) ^ Cw * F.U ^ (β + 1 / 2) := by
    rw [hwdef, Level.rampWidth]
  have hw0 : 0 < w := hwdef' ▸ mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hU0 _)
  rw [← hwdef] at hξ ⊢
  obtain ⟨m, κ₀, T₀, hml, hT01, hT0M, hdecay⟩ := hmass n S V K hn hK hV F hF
  have := hml.cellEnv.isProbabilityMeasure
  obtain ⟨hreg, -⟩ := hcell n S V K hn hK hV F hF
  have hGl : ∀ j ≤ N, IsLevelData β E K A F.U (G j) := fun j hj =>
    hlev n S V K hn hK hV F (G j) hF (hG.level j hj) (U_le_of_list hG hj)
  have hiN : (i : ℕ) ≤ N := i.2.le
  have hWlev : IsLevel V c (G i) := hG.level i hiN
  have hWd : IsLevelData β E K A F.U (G i) := hGl i hiN
  have hWU : (G i).U ≤ F.U := U_le_of_list hG hiN
  have hW1 := hWlev.one_le
  have hW0 : 0 < (G i).U := by linarith
  have hsize : TermSizes β E Cw K F.U (G i).U ((G i).radius β (1 / 2) E K) (opNorm (G i).M) w :=
    { one_lt_K := hK
      half_le := hβ.half_lt.le
      one_le_Z := hW1
      Z_le := hWU
      one_le_S := hWd.one_le_radius
      m_pos := hWd.norm_pos
      radius_sq := hWd.radius_sq
      norm_le := hWd.norm_le
      width_sq := hwdef ▸ rampWidth_sq F h2K0 hU0
      width_pos := hw0
      E_le := by linarith }
  obtain ⟨t, X, φ, σ, ht2, hφm, hσm, hφs, hσs, hfv, hgc, hX0, hXle, hsec, hhigh⟩ :=
    hdata n S V K hn hK hV F hF G hG hGl b u₁ u₂ hb hu ξ i ς
  obtain ⟨hform1, hform2, hs1, hs2⟩ := hPP n S V K hn hK hV (G i) hWlev A F.U Cw w _ hWd hsize
    (by linarith) hwdef' rfl z₀ L M ξ hξ φ σ hφm hσm hφs hσs CD Cm δ p X hCD hCm hp.le hX0 hXle
    hsec hhigh
  -- the load
  obtain ⟨bl, hbl⟩ : ∃ bl : Sample d S → Vec d → BlockVec d,
      bl = fun x y => termLoad (φ x) ξ (σ x) (G i).Km y := ⟨_, rfl⟩
  simp only [← hΘdef] at hform1 hform2 hs1 hs2
  have hblm : ∀ y, Measurable fun x => bl x y := by
    intro y
    rw [hbl]
    refine Measurable.prodMk ((hφm y).smul_const _) (((hφm y).smul_const _).add ?_)
    refine Measurable.of_eval fun i' => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun j _ => (hσm y i' j).mul_const _
  have hbls : ∀ x, ContDiff ℝ ∞ (bl x) := by
    intro x
    rw [hbl]
    exact contDiff_load (G i).Km (hφs x) (hσs x) hξ.contDiff
  have hbl0 : ∀ x, ∀ y ∉ stripSet z₀ L w, bl x y = 0 := by
    intro x y hy
    have h0 := vecGrad_eq_zero_of_notMem hξ hy
    rw [hbl]
    simp only [termLoad, h0, mulVec_zero, smul_zero, add_zero]
    rfl
  have hbls' : ∀ x, tsupport (bl x) ⊆ stripSet z₀ L w := by
    intro x
    refine closure_minimal (fun y hy => ?_) isCompact_stripSet.isClosed
    by_contra h0
    exact hy (hbl0 x y h0)
  have hF1 : ∀ y, ∀ i' ≤ m₀ + d + 1, ∀ J : Fin i' → Fin d,
      ∫⁻ x, ENNReal.ofReal ((G i).form (coordDeriv ((G i).L β (1 / 2) E K) J (bl x) y)) ∂V.law ≤
        lossFactor K F.U C₁f (δ / 2) := by
    rw [hC₁f, hbl]
    exact hform1
  have hF2 : ∀ y, ∀ i' ≤ m₀ + d + 1, ∀ J : Fin i' → Fin d,
      lqNorm (1 + (p - 1)) (fun x => ENNReal.ofReal
        ((G i).form (coordDeriv ((G i).L β (1 / 2) E K) J (bl x) y))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ Mm) := by
    rw [add_sub_cancel, hMm, hbl]
    exact hform2
  have hch := isChainBelow_of_list hG hiN
  have hAw : A ≤ Cw := by linarith
  have hGw : Gs + 2 + A ≤ Cw := by linarith
  have hopL : opNorm ((G i).L β (1 / 2) E K) ≤ (2 * K) ^ A * F.U ^ (β + 1 / 2) := by
    refine TrialLoad.opNorm_le_of_eLen (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg hU0.le _)) fun v => ?_
    refine (hWd.length v).trans (mul_le_mul_of_nonneg_right ?_ (CompactK2.eLen_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hW0.le hWU (by linarith [hβ.half_lt])) (Real.rpow_nonneg h2K0.le _)
  have hLw : opNorm ((G i).L β (1 / 2) E K) ≤ w := by
    refine hopL.trans ?_
    rw [hwdef']
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K hAw)
      (Real.rpow_nonneg hU0.le _)
  have hGLw : ((2 * K) ^ Gs + 2) * opNorm ((G i).L β (1 / 2) E K) < w := by
    have h2 : (2 * K) ^ Gs + 2 < (2 * K) ^ (Gs + 2) := add_two_lt_rpow hK hGs
    have h3 : 0 < (2 * K) ^ A * F.U ^ (β + 1 / 2) :=
      mul_pos (Real.rpow_pos_of_pos h2K0 _) (Real.rpow_pos_of_pos hU0 _)
    refine (mul_le_mul_of_nonneg_left hopL (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_right h2 h3).trans_le ?_)
    rw [hwdef', ← mul_assoc, ← Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K hGw)
      (Real.rpow_nonneg hU0.le _)
  obtain ⟨y, j, hy, hj, hcor, hcost⟩ := hSL (N - i) n S V K hn hK F (G i) m κ₀ hml hWlev hch z₀
    L w hw0.le hLw hGLw bl hblm hbls hbls' hF1 hF2
  -- the faces
  have hfs : ∀ x, ContDiff ℝ ∞ fun y => (bl x y).2 := fun x => (hbls x).snd
  have hfm : ∀ y, Measurable fun x => (bl x y).2 := fun y => measurable_snd.comp (hblm y)
  have hS1 : ∀ (y : Vec d) (i' : Fin d), lqNorm 1 (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (fun y => (bl x y).2) y (Pi.single i' 1)))) V.law ≤
        lossFactor K F.U Cs (δ / 2) := by
    intro y i'
    rw [hbl]
    refine (hs1 y i').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
      (Real.rpow_nonneg hU0.le _)
  have hS2 : ∀ (y : Vec d) (i' : Fin d), lqNorm p (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (fun y => (bl x y).2) y (Pi.single i' 1)))) V.law ≤
        ENNReal.ofReal ((2 * K * F.U) ^ Cs) := by
    intro y i'
    rw [hbl]
    refine (hs2 y i').trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  have hFEz := hFE n S V K F.U Cs (δ / 2) p hK hU hp.le (fun x y => (bl x y).2) hfs hfm hS1 hS2
  have hBf : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ k) *
      ENNReal.ofReal (currentNormSq (faceDiff n (fun y => (bl x y).2) z)) ∂V.law ≤
        lossFactor K F.U CW δ := fun z =>
    hins 𝔟 c n S V K F m κ₀ hK hml z _ (hFEz z).measurable (hFEz z).mean (hFEz z).moment
  -- the cost
  have hpr : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) ∧ ∀ (ℓ r : Terminal d n → ℝ) (b' : ℝ),
      0 ≤ b' → HasLipBound ℓ b' → centeredPrice F.U (F.field x z) ℓ r ≤
        k * V.weight (x z) ^ k * (b' ^ 2 + currentNormSq r) := by
    filter_upwards [hreg] with x hx z
    obtain ⟨hH, hAx⟩ := hx z
    exact ⟨hH, fun ℓ r b' hb' hl =>
      hprice n F.U (V.weight (x z)) hU hH (F.field x z) hAx ℓ r b' hb' hl⟩
  refine ⟨fun x => t • y x, fun x => t • j x, ⟨fun y' => (hy y').const_smul t,
    fun z a => (hj z a).const_smul t, ?_⟩, ?_⟩
  · filter_upwards [hcor] with x hx using hx.smul t
  have h := cost_of_load (z₀ := z₀) (L := L) (w := w) (k := k) hd1 hF hml.cellEnv.measurable_weight
    (hasNetworks_of_level 𝔟 hd hc hn hK hV hF) hw0.le (by linarith) hpr hblm hbl0 hy hj hcor hcost
    (fun z => (hFEz z).measurable) hBf ht2
    (f := fun x z => termVolt (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x) (some (i, ς)) z)
    (g := fun x z => termCurr (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x) (some (i, ς)) z)
    (fun x z => by rw [hbl]; exact hfv x z) (fun x z => by rw [hbl]; exact hgc x z)
  refine h.mono ?_
  obtain ⟨Rw, hRw⟩ : ∃ Rw : ℝ≥0∞, Rw = ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) := ⟨_, rfl⟩
  rw [← hRw]
  have hCSLi : CSL (N - i) ≤ CSLs :=
    hCSLs ▸ Finset.single_le_sum (f := CSL) (fun j _ => hCSL j) (Finset.mem_range.2 (by omega))
  have h1 : lossFactor K F.U (CSL (N - i)) δ * Rw ≤
      lossFactor K F.U (CSLs + CW + T) δ * Rw :=
    mul_le_mul_left (lossFactor_mono hK hU0.le (by linarith)) _
  have h2 : ((nearCells z₀ L (6 * w + 1)).card : ℝ≥0∞) *
      (ENNReal.ofReal k * lossFactor K F.U CW δ) ≤
        lossFactor K F.U (CSLs + CW + T) δ * Rw := by
    have hw1 : 1 ≤ w := by
      have h1 : 1 ≤ w ^ 2 := hU.trans hsize.U_le_width
      nlinarith only [h1, hw0]
    have h := sum_near_le (d := d) hd1 z₀ L (w := w) (K := K) (U := F.U) (k := k) (κ := 1)
      (T := T) (C := CW) (δ := δ) hw1 hK hU (by linarith) zero_le_one hT hT1
    rw [mul_one, ← hRw] at h
    exact h.trans (mul_le_mul_left (lossFactor_mono hK hU0.le (by linarith)) _)
  refine (add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2)).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h4 := const_mul_lossFactor_le (C := CSLs + CW + T) (δ := δ) hK hU0.le
    (κ := 4) (by norm_num)
  have e4 : (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [e4]
  exact h4

end HDHC.H8
