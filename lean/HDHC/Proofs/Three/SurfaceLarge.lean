module

public import HDHC.Proofs.Three.SurfacePrices
public import HDHC.Statements.Three.LargeLevelsThree

/-!
# Assembly of the surface estimate for the large levels in three dimensions

Case 2. The argument is that of `largeLevels_of` with the widths `w_U = (2K)^{C_w} U^{1+ε/3}`, one
list of levels, and the bands from the length `S_V` on.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- **AC16 for the large levels**, from E27, E30a, E31, the three prices of the strips and bands for
`e = 1/2`, and named statements of the other parts. -/
theorem LargeLevelsThree_of (hchain : ChainExistence.Stmt) (hlev : LevelEnvironment.Stmt)
    (hsol : StartSolutions.Stmt) (hmean : MeanPrice.Stmt) (hid : CubeIdentity.Stmt)
    (hcomp : MeanComparison.Stmt) (hloc : LocalPrices.Stmt) (htail : StartTail.Stmt)
    (hramp : RampExistence.Stmt) (hdiff : TrialDifference.Stmt) (hmeas : TrialMeasurable.Stmt)
    (hlocal : WideStripLocal.Stmt) (hslope : WideStripSlope.Stmt) (hflat : StripFlat.Stmt)
    (hret : ReturnedMean.Stmt) (hband : WideBandPrice.Stmt) (hlast : BandTail.Stmt) :
    LargeLevelsThree.Stmt := by
  intro ε 𝔟 E₀ m₀ c hε hε1 hκ hE₀ hm₀ hC hc
  obtain ⟨ρ, hρ⟩ := exists_isBump 3
  -- the constants
  obtain ⟨cN, hcN⟩ := hchain 3 𝔟 le_rfl hκ
  obtain ⟨N, hN, hstrip⟩ := wideStrip_costs hlev hsol hcomp hlocal hslope hε hε1 hκ hE₀ hm₀ hC hρ hρ
  set c' := cN c N with hc'def
  have hc' : 1 ≤ c' := by
    have := hcN.mono c hc (Nat.zero_le N)
    rw [hcN.zero c hc] at this
    linarith
  set E := E₀ (1 / 2) c' with hEdef
  obtain ⟨C₁, hC₁, hstrip⟩ := hstrip c' E hc' le_rfl
  obtain ⟨r₀, hr₀, hdiff⟩ := hdiff 3 (by norm_num)
  obtain ⟨Mr, hrampM⟩ := hramp 3 (by norm_num)
  set Cw := C₁ + r₀ with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, hstrip⟩ := hstrip Cw (fun k => 2 * |Mr k| + 1) (by linarith)
  obtain ⟨A₃, a₃, q, hA₃, ha₃, hq0, hq1, hbands⟩ := wideBand_costs hlev hsol hcomp htail hramp hband
    hlast hε hε1 hκ hE₀ hm₀ hC hρ hρ hc' (E := E) le_rfl
  obtain ⟨Cf, hCf, hflat⟩ := hflat 3 𝔟 c' le_rfl hc' ρ (fun k => 2 * |Mr k| + 1) hρ
  obtain ⟨s, c₀, hs⟩ := exists_levelConst hlev hsol (le_refl 3) 𝔟 hc'
  set A := max A₁ A₃ with hAdef
  have hA : 0 ≤ A := hA₁.trans (le_max_left _ _)
  set a₀ := (Cf + Cw + (1 + A) * 2) / 2 with ha₀
  set D : ℝ := 2 + 2 * (1 - (2 : ℝ) ^ (-(ε / 4)))⁻¹ + (1 - q)⁻¹ with hD
  have hqs1 : (2 : ℝ) ^ (-(ε / 4)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ (1 - (2 : ℝ) ^ (-(ε / 4)))⁻¹ := inv_nonneg.2 (by linarith)
    have h2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  set am := max a₀ (max a₁ a₃) with ham
  have ham0 : 0 ≤ am := ha₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨A, 2 * (am + D), hA, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF hch hbig z₀ L hL b
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU := hF.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  -- the levels
  obtain ⟨k, G, hGk, hG, hG2, hG0⟩ := exists_trialLevels hA hK.le hF hch hbig
  have hGlev : ∀ i, IsLevel V c' (G i) ∧ HasChildren 𝔟 (LevelClass.all 3) c' V K (G i) := fun i =>
    hcN.level_children hc hN hn hK hV (hG i).1
  have hF' : IsLevel V c' F := hGk ▸ (hGlev k).1
  have hFch : HasChildren 𝔟 (LevelClass.all 3) c' V K F := hGk ▸ (hGlev k).2
  have hGA : ∀ A', A' ≤ A → ∀ i, (2 * K) ^ A' ≤ (G i).U := fun A' h i =>
    (Real.rpow_le_rpow_of_exponent_le h2K h).trans (hG i).2.2.2.1
  have hpairs : ∀ i, ∃ u₁ u₂, IsMinimizer V (G i) b u₁ u₂ ∧
      ∀ᵐ x ∂V.law, IsCurrentField (pairCurrent (G i) (u₁ x) (u₂ x) x) := fun i => by
    obtain ⟨m, κ₀, h1, h2⟩ := hs n S V K hn hK hV _ (hGlev i).1
    obtain ⟨u₁, u₂, hu⟩ := exists_isMinimizer h2 b
    exact ⟨u₁, u₂, hu, hu.isCurrentField_of_meanPrice (by norm_num) hmean hK.le (hGlev i).1 h1 h2⟩
  choose u₁ u₂ hu hcur using hpairs
  choose H hH using fun i => exists_isLevelList hcN hc hN hn hK hV (hG i).1
  -- the ramps
  set w : ℕ → ℝ := fun i => (G i).rampWidth (1 / 2 + ε / 3) Cw K with hw
  have hGU : ∀ i, 1 ≤ (G i).U := fun i => (hG i).1.one_le
  have hη' : 0 ≤ 1 / 2 + ε / 3 + 1 / 2 := by linarith
  have hw1 : ∀ i, (2 * K) ^ Cw ≤ w i := fun i =>
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hGU i) hη')
  have hw0 : ∀ i, 1 ≤ w i := fun i => (Real.one_le_rpow h2K hCw0).trans (hw1 i)
  have hwr : ∀ i, r₀ ≤ w i := fun i => by
    refine ((le_two_mul_rpow_of_nonneg hK.le hr₀).trans ?_).trans (hw1 i)
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have hwmono : ∀ i, w i ≤ w (i + 1) := fun i => by
    have h1 := (hG i).2.2.2.2.1
    have h2 := hGU i
    simp only [hw, Level.rampWidth]
    gcongr
  have hw2 : ∀ i, w (i + 1) ≤ 3 * w i := fun i => by
    have h1 := (hG i).2.2.2.2.2
    have h2 := hGU i
    have h3 := hGU (i + 1)
    have h4 : (G (i + 1)).U ^ (1 / 2 + ε / 3 + 1 / 2) ≤
        3 * (G i).U ^ (1 / 2 + ε / 3 + 1 / 2) :=
      (Real.rpow_le_rpow (by linarith) h1 hη').trans
        (two_mul_rpow_le (by linarith) (by linarith))
    simp only [hw, Level.rampWidth]
    calc (2 * K) ^ Cw * (G (i + 1)).U ^ (1 / 2 + ε / 3 + 1 / 2) ≤
          (2 * K) ^ Cw * (3 * (G i).U ^ (1 / 2 + ε / 3 + 1 / 2)) := by gcongr
      _ = _ := by ring
  choose r hr using fun i => hrampM z₀ L (w i) (by linarith [hw0 i])
  -- the cutoffs
  obtain ⟨hstripξ, hθsmooth, hθzero, hθsum⟩ := wideCutoffs_facts hr hw0 hwmono hw2 k
  set θ := cutoffs r k with hθ
  set ξ : Fin (k + 1) → Vec 3 → ℝ := fun i y => θ i y - if i = Fin.last k then 1 else 0 with hξ
  have hcpt : ∀ (f : Vec 3 → ℝ) (w' : ℝ), (∀ y ∉ innerBox z₀ L w', f y = 0) →
      HasCompactSupport f := fun f w' h => HasCompactSupport.intro isCompact_innerBox h
  -- the bands
  have huF : IsMinimizer V F b (u₁ k) (u₂ k) := hGk ▸ hu k
  have hlastF : H k N = F := (hH k).last.trans hGk
  obtain ⟨J, rb, K', yb, gb, hbd, hlastc⟩ := hbands n S V K hn hK hV F hF' hFch
    ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)).trans hbig) b (u₁ k) (u₂ k) huF
    z₀ L hL
  set l₀ := F.radius (1 / 2 + ε / 3) (1 / 2) E K with hl₀
  have hsh := isShape_surface hε hε1
  have hrpos : ∀ F' : Level 3 n S, IsLevel V c' F' →
      0 < F'.radius (1 / 2 + ε / 3) (1 / 2) E K := fun F' h =>
    (Real.rpow_pos_of_pos (by linarith [h.one_le]) _).trans_le
      (hE₀.one_level _ _ c' E hsh hc' le_rfl n S V K hn hK hV F' h).1
  have hl₀0 : 0 < l₀ := hrpos F hF'
  set B₀ := F.U ^ (1 + ε) * F.form b * (L : ℝ) ^ 2 with hB₀
  have hf := Level.form_nonneg hF b
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hUB : F.U * F.form b * (L : ℝ) ^ 2 ≤ B₀ := by
    have : F.U ≤ F.U ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one F.U]
      exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
    simp only [hB₀]
    gcongr
  -- the strips
  choose y₁ y₂ g₁ g₂ hy₁ hy₂ hc₂ hc₃ using fun i : Fin (k + 1) =>
    hstrip n S V K hn hK hV F (G i) hF' (hGlev i).1 (hG i).2.2.1 (hGlev i).2
      (hGA A₁ (le_max_left _ _) i) (H i) (hH i) b (u₁ i) (u₂ i) (hu i) z₀ L (ξ i) hL
      (hstripξ i)
  -- the data of E27
  let X : Sample 3 S → ∀ _ : Fin (k + 1), CutData 3 n N := fun x i =>
    listCut (G i) (1 / 2 + ε / 3) (1 / 2) E K N (H i) ρ ρ (θ i) b (u₁ i) (u₂ i) x
  have hposDef : ∀ (i : Fin (k + 1)) (j : Fin (N + 1)),
      ((H i j).L (1 / 2 + ε / 3) (1 / 2) E K).PosDef := fun i j => by
    have h := (hH i).level j (by omega)
    exact h.posDef_A.smul (hrpos _ h)
  have hadmX : ∀ᵐ x ∂V.law, ∀ i, (X x i).IsAdmissible := by
    filter_upwards [ae_all_iff.2 fun i : Fin (k + 1) => hcur i] with x hx i
    exact ⟨hρ, hρ, hθsmooth i, hcpt _ _ (hθzero i), hx i, hposDef i,
      fun j _ => ((hH i).level _ (by omega)).isMeanMatrix.skew⟩
  have hE27 := hadmX.mono fun x hx =>
    hdiff n k (fun _ => N) (X x) ρ b.1 b.2 z₀ L hL (fun i => ⟨hx i, rfl, rfl, rfl⟩)
      fun i y hy => hθzero i y fun h => hy (innerBox_anti (hwr i) h)
  have hcurF : ∀ᵐ x ∂V.law, IsCurrentField (pairCurrent F (u₁ k x) (u₂ k x) x) := hGk ▸ hcur k
  have hE30 := hcurF.mono fun x hx =>
    hret 3 n ρ ρ b.1 b.2 (u₁ k x + u₂ k x) (pairCurrent F (u₁ k x) (u₂ k x) x) F.A l₀
      K' (by norm_num) hρ hρ hx hF.posDef_A hl₀0 fun j => (hbd j).2.2.1
  have hum : ∀ i, (∀ y, Measurable fun x => u₁ i x y) ∧ ∀ y, Measurable fun x => u₂ i x y :=
    fun i => ⟨(hu i).forward.1, (hu i).adjoint.1⟩
  have hXm : ∀ i : Fin (k + 1), (∀ y, Measurable fun x => (X x i).voltage (X x i).meanPot y) ∧
      ∀ z a, Measurable fun x => (X x i).current z a := fun i =>
    (hmeas 3 n N S (G i) ρ ρ (θ i) b (u₁ i) (u₂ i) (by norm_num) hρ hρ (hθsmooth i)
      (hcpt _ _ (hθzero i)) (hG i).1.measurable_net (hum i).1 (hum i).2).1 _ _ (hposDef i)
  have hbandcorr : ∀ j, IsCubeCorrection (n := n) V z₀ L
      (fun x => bandVolt (rb j) (minBandPot ρ F.A (2 ^ j * l₀) b (u₁ k) (u₂ k) x))
      (fun x => bandCurrent (rb j)
        (minBandTensor F ρ ρ F.A (2 ^ j * l₀) (K' j) b (u₁ k) (u₂ k) x)) := by
    intro j
    obtain ⟨h1, ⟨w', hw', h2⟩, -⟩ := hbd j
    have hm := (hmeas 3 n 0 S F ρ ρ (rb j) b (u₁ k) (u₂ k) (by norm_num) hρ hρ h1 (hcpt _ _ h2)
      hF.measurable_net (hum k).1 (hum k).2).2 F.A (K' j) (2 ^ j * l₀) hF.posDef_A
      (by positivity)
    refine ⟨hm.1, hm.2, ?_⟩
    filter_upwards [hE30] with x hx
    exact hx.2.1 j z₀ L w' (rb j) hw' h1 h2
  -- the prices
  obtain ⟨m', κ₀, hEnv, hSol⟩ := hs n S V K hn hK hV F hF'
  have hflat' := hflat n S V K hn hK hV F hF' b z₀ L (w 0) (fun y => 1 - r 0 y) hL (hw0 0)
    ((hr 0).isStrip_one_sub (by linarith [hw0 0]))
  have hwG : w 0 ≤ (2 * K) ^ Cw * (2 * K) ^ ((1 + A) * 2) := by
    have h0 : 0 ≤ (G 0).U := by linarith [hGU 0]
    have h2 : (G 0).U ≤ (2 * K) ^ (1 + A) := by
      refine hG0.trans ?_
      rw [Real.rpow_add h2K0, Real.rpow_one]
      gcongr
      linarith
    have h3 : (G 0).U ^ (1 / 2 + ε / 3 + 1 / 2) ≤ (2 * K) ^ ((1 + A) * 2) := by
      calc _ ≤ (G 0).U ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hGU 0) (by linarith)
        _ ≤ ((2 * K) ^ (1 + A)) ^ (2 : ℝ) := Real.rpow_le_rpow h0 h2 (by norm_num)
        _ = _ := (Real.rpow_mul h2K0.le _ _).symm
    simp only [hw, Level.rampWidth]
    gcongr
  have hc₀ := hflat'.mono (B' := ENNReal.ofReal (((2 * K) ^ a₀) ^ 2 * B₀)) (by
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((2 * K) ^ a₀) ^ 2 = (2 * K) ^ Cf * ((2 * K) ^ Cw * (2 * K) ^ ((1 + A) * 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      congr 1
      rw [ha₀]
      push_cast
      ring
    rw [e]
    calc (2 * K) ^ Cf * (w 0 * F.U * F.form b * (L : ℝ) ^ (3 - 1)) =
          (2 * K) ^ Cf * w 0 * (F.U * F.form b * (L : ℝ) ^ 2) := by ring
      _ ≤ (2 * K) ^ Cf * ((2 * K) ^ Cw * (2 * K) ^ ((1 + A) * 2)) * B₀ := by gcongr)
  have hT := sum_roots_le (a₀ := a₀) (a₃ := a₃) (η := 8 * ε) hK.le ha₁ (by positivity) hq0 hq1
    (J := J) hGU hG2
  rw [show 8 * ε / 32 = ε / 4 by ring] at hT
  change _ ≤ (2 * K) ^ (am + D) at hT
  have hfinal := cubePrice_le_of_parts hloc hmean hid hK.le hF' hEnv hSol huF hL
    (f₀ := fun x z a => flatVolt b.1 z a + ∑ i, cellVolt ((X x i).voltage (X x i).meanPot) z a)
    (h₀ := fun x z a => flatCurrent b.2 a + ∑ i, (X x i).current z a)
    (p := fun x z a => (X x (Fin.last k)).meanPot (intVec z + a.point))
    (p' := fun x z a => faceFlux (X x (Fin.last k)).meanFlux z a)
    (σ := fun i x => ((X x i).withCutoff (ξ i)).stripVolt)
    (σ' := fun i x => ((X x i).withCutoff (ξ i)).stripCurrent)
    (w := fun (j : Fin J) x =>
      bandVolt (rb j) (minBandPot ρ F.A (2 ^ (j : ℕ) * l₀) b (u₁ k) (u₂ k) x))
    (w' := fun (j : Fin J) x => bandCurrent (rb j)
      (minBandTensor F ρ ρ F.A (2 ^ (j : ℕ) * l₀) (K' j) b (u₁ k) (u₂ k) x))
    (w₃ := fun j : Fin J => yb j) (g₃ := fun j : Fin J => gb j)
    (μ := fun (j : Fin J) x z a => cellVolt (bandVolt (fun y' => rb j y' - 1)
      (minBandPot ρ F.A (2 ^ (j : ℕ) * l₀) b (u₁ k) (u₂ k) x)) z a)
    (μ' := fun (j : Fin J) x z a => bandCurrent (fun y' => rb j y' - 1)
      (minBandTensor F ρ ρ F.A (2 ^ (j : ℕ) * l₀) (K' j) b (u₁ k) (u₂ k) x) z a)
    ?_ ?_ ?_ ?_ ?_ ?_ hy₁ hy₂ (fun j => (hbd j).2.2.2.1) (fun j => hbandcorr j) hB₀0
    (by positivity) one_pos
    (fun i => mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith [hGU i]) _))
    (fun i => mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith [hGU i]) _))
    (fun j => by positivity) hT hc₀ hlastc hc₂ hc₃ (fun j => (hbd j).2.2.2.2)
  · refine hfinal.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hsq : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
    have e1 : ((2 * K) ^ (am + D)) ^ 2 = (2 * K) ^ (2 * (am + D)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
      congr 1
      push_cast
      ring
    have e2 : √F.U * F.form b = meanForm F.T F.Km b.1 b.2 := by
      rw [Level.form]
      field_simp
    rw [e1, hB₀, ← e2]
    field_simp
  · intro z a
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => (hXm i).1 (glue z a))
  · intro z a
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => (hXm i).2 z a)
  · filter_upwards [hE27] with x hx using hx.1
  · filter_upwards [hE27] with x hx z a
    have h1 := hx.2.1 z a
    simp only [hθsum, X, listCut, minCut] at h1 ⊢
    exact h1
  · filter_upwards [hE27] with x hx z a
    have h1 := hx.2.2.1 z a
    simp only [hθsum, X, listCut, minCut, hGk, Fin.val_last] at h1 ⊢
    exact h1
  · filter_upwards [hE30] with x hx z a
    have h1 := hx.2.2 rb (fun j => (hbd j).1) J z a
    rw [Finset.sum_range, Finset.sum_range, Finset.sum_range, Finset.sum_range] at h1
    have e1 : (X x (Fin.last k)).meanPot = kernelMean ρ ((2 ^ 0 * l₀) • F.A)
        (potential b.1 (u₁ k x + u₂ k x)) := by
      change kernelMean ρ ((H k N).L (1 / 2 + ε / 3) (1 / 2) E K) _ = _
      rw [hlastF, pow_zero, one_mul]
      rfl
    have e2 : (X x (Fin.last k)).meanFlux = kernelMean ρ ((2 ^ 0 * l₀) • F.A)
        (minFlux F ρ b (u₁ k) (u₂ k) x) := by
      change kernelMean ρ ((H k N).L (1 / 2 + ε / 3) (1 / 2) E K)
        (minFlux (G k) ρ b (u₁ k) (u₂ k) x) = _
      rw [hlastF, hGk, pow_zero, one_mul]
      rfl
    rw [e1, e2]
    exact h1

end HDHC
