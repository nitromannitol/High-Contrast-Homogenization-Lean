module

public import HDHC.Proofs.Exterior.TrialPrices
public import HDHC.Statements.Exterior.ReturnedMean
public import HDHC.Statements.Exterior.StripFlat
public import HDHC.Statements.Exterior.TrialDifference
public import HDHC.Statements.Exterior.TrialMeasurable

/-!
# Assembly of Proposition 2.3 for the large levels

The trial of E27 with the strips of E28, E29 at the powers of two and the returned bands of E30a,
E30b, E31.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

theorem IsMinimizer.isCurrentField_of_meanPrice {d n : ℕ} (hd : 1 ≤ d) {S : Type}
    [MeasurableSpace S]
    [StandardBorelSpace S] {V : CellEnv d S} (hmean : MeanPrice.Stmt) {s : WalkConst} {K c c₀ : ℝ}
    (hK : 1 ≤ K) {F : Level d n S} (hF : IsLevel V c F) {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ}
    (hE : (F.walkEnv V m κ₀).IsEnvironment s K F.U)
    (hsol : (F.walkEnv V m κ₀).HasSolutions K F.U c₀) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂) :
    ∀ᵐ x ∂V.law, IsCurrentField (pairCurrent F (u₁ x) (u₂ x) x) := by
  have h := ((hmean d s c₀ hd n S (F.walkEnv V m κ₀) K F.U hK hF.one_le hE hsol).2 F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b.1 b.2 u₁ u₂ hu.forward
    hu.adjoint).1.isCurrentField
  filter_upwards [h] with x hx
  have h2 : ((F.walkEnv V m κ₀).physCurrent F.U u₁ -
      (F.walkEnv V m κ₀).transpose.physCurrent F.U u₂) x = pairCurrent F (u₁ x) (u₂ x) x :=
    funext fun z => (smul_sub _ _ _).symm
  rwa [h2] at hx

theorem geom_sum_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, q ^ i ≤ (1 - q)⁻¹ :=
  (Summable.sum_le_tsum _ (fun i _ => pow_nonneg h0 i)
    (summable_geometric_of_lt_one h0 h1)).trans_eq (tsum_geometric_of_lt_one h0 h1)

theorem stripMean_last {d n : ℕ} {S : Type*} (E K : ℝ) (N₁ : ℕ) (G : ℕ → Level d n S) (i₀ : ℕ) :
    stripMean E K N₁ G (Fin.last (N₁ + i₀)) =
      (2 ^ 0 * (2 ^ i₀ * (G N₁).radius Exterior.bet (1 / 4) E K)) • (G N₁).A := by
  rcases Nat.eq_zero_or_pos i₀ with rfl | h
  · simp [stripMean, Level.L]
  · rw [stripMean, ite_eq_right (by simp; omega)]
    simp

/-- The cutoffs `θ_i = r_i - r_{i+1}`, `i < k`, and `θ_k = r_k`, X5. -/
def cutoffs {d : ℕ} (r : ℕ → Vec d → ℝ) (k : ℕ) (i : Fin (k + 1)) (y : Vec d) : ℝ :=
  if (i : ℕ) = k then r i y else r i y - r (i + 1) y

theorem cutoffs_facts {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ} {w : ℕ → ℝ} {Mr : ℕ → ℝ}
    {r : ℕ → Vec d → ℝ} (hr : ∀ i, IsRamp z₀ L (w i) Mr (r i)) (hw0 : ∀ i, 1 ≤ w i)
    (hwmono : ∀ i, w i ≤ w (i + 1)) (hw2 : ∀ i, w (i + 1) ≤ 2 * w i) (k : ℕ) :
    (∀ i : Fin (k + 1), IsStrip z₀ L (w i) (fun k => 2 * |Mr k| + 1)
      (fun y => cutoffs r k i y - if i = Fin.last k then 1 else 0)) ∧
    (∀ i, ContDiff ℝ ∞ (cutoffs r k i)) ∧
    (∀ i : Fin (k + 1), ∀ y ∉ innerBox z₀ L (w i), cutoffs r k i y = 0) ∧
    ∀ y, ∑ i, cutoffs r k i y = r 0 y := by
  -- the cutoffs
  set θ := cutoffs r k with hθ'
  have hθ : θ = fun (i : Fin (k + 1)) y => if (i : ℕ) = k then r i y else r i y - r (i + 1) y := rfl
  set ξ : Fin (k + 1) → Vec d → ℝ := fun i y => θ i y - if i = Fin.last k then 1 else 0 with hξ
  have hik : ∀ i : Fin (k + 1), (i : ℕ) = k ↔ i = Fin.last k := fun i => by
    rw [Fin.ext_iff, Fin.val_last]
  have hstripξ : ∀ i : Fin (k + 1), IsStrip z₀ L (w i) (fun k => 2 * |Mr k| + 1) (ξ i) := by
    intro i
    by_cases h : (i : ℕ) = k
    · have e : ξ i = fun y => r i y - 1 := by
        funext y
        simp only [hξ, hθ, (hik i).1 h, ite_true, Fin.val_last]
      rw [e]
      exact (hr i).isStrip_sub_one (by linarith [hw0 i])
    · have e : ξ i = fun y => r i y - r (i + 1) y := by
        funext y
        simp only [hξ, hθ, h, mt (hik i).2 h, ite_false, sub_zero]
      rw [e]
      exact (hr i).isStrip_sub (hr (i + 1)) (by linarith [hw0 i]) (hwmono i) (hw2 i)
  have hθsmooth : ∀ i, ContDiff ℝ ∞ (θ i) := fun i => by
    by_cases h : (i : ℕ) = k
    · simp only [hθ, h, ite_true]
      exact (hr _).contDiff
    · simp only [hθ, h, ite_false]
      exact (hr _).contDiff.sub (hr _).contDiff
  have hθzero : ∀ i : Fin (k + 1), ∀ y ∉ innerBox z₀ L (w i), θ i y = 0 := fun i y hy => by
    simp only [hθ]
    rw [(hr i).eq_zero y hy, (hr (i + 1)).eq_zero y fun h => hy (innerBox_anti (hwmono i) h)]
    simp
  refine ⟨hstripξ, hθsmooth, hθzero, fun y => ?_⟩
  rw [Fin.sum_univ_castSucc]
  have e1 : θ (Fin.last k) y = r k y := by simp [hθ]
  have e2 : ∀ i : Fin k, θ i.castSucc y = r i y - r (i + 1) y := fun i => by
    simp [hθ, i.isLt.ne]
  rw [e1, Finset.sum_congr rfl fun i _ => e2 i,
    Fin.sum_univ_eq_sum_range (fun i => r i y - r (i + 1) y), Finset.sum_range_sub']
  ring

/-- The sum of the roots of the costs. -/
theorem sum_roots_le {K a₀ a₁ a₃ η q : ℝ} (hK : 1 ≤ K) (ha₁ : 0 ≤ a₁) (hη : 0 < η) (hq0 : 0 < q)
    (hq1 : q < 1) {k J : ℕ} {u : ℕ → ℝ} (hu1 : ∀ i, 1 ≤ u i) (hu : ∀ i ≤ k, (2 : ℝ) ^ i ≤ u i) :
    let am := max a₀ (max a₁ a₃)
    let D := 2 + 2 * (1 - (2 : ℝ) ^ (-(η / 32)))⁻¹ + (1 - q)⁻¹
    (2 * K) ^ a₀ + 1 + ∑ i : Fin (k + 1), (2 * K) ^ a₁ * u i ^ (-(η / 32)) +
      ∑ i : Fin (k + 1), (2 * K) ^ a₁ * u i ^ (-(η / 32)) +
      ∑ j : Fin J, (2 * K) ^ a₃ * q ^ (j : ℕ) ≤ (2 * K) ^ (am + D) := by
  intro am D
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set qs : ℝ := 2 ^ (-(η / 32)) with hqs
  have hqs0 : 0 < qs := by positivity
  have hqs1 : qs < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hD : D = 2 + 2 * (1 - qs)⁻¹ + (1 - q)⁻¹ := rfl
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ (1 - qs)⁻¹ := inv_nonneg.2 (by linarith)
    have h2 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  have ham0 : 0 ≤ am := ha₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKa : ∀ a', a' ≤ am → (2 * K) ^ a' ≤ (2 * K) ^ am := fun a' h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  have hsum₂ : ∑ i : Fin (k + 1), (2 * K) ^ a₁ * u i ^ (-(η / 32)) ≤
      (2 * K) ^ am * (1 - qs)⁻¹ := by
    have h1 : ∀ i : Fin (k + 1), (2 * K) ^ a₁ * u i ^ (-(η / 32)) ≤
        (2 * K) ^ am * qs ^ (i : ℕ) := fun i => by
      have e : qs ^ (i : ℕ) = ((2 : ℝ) ^ (i : ℕ)) ^ (-(η / 32)) := by
        rw [hqs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      have h2 : u i ^ (-(η / 32)) ≤ qs ^ (i : ℕ) := by
        rw [e]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (hu i (by omega)) (by linarith)
      have h3 := hKa a₁ ((le_max_left _ _).trans (le_max_right _ _))
      have h4 : 0 ≤ u i ^ (-(η / 32)) :=
        Real.rpow_nonneg (by linarith [hu1 i]) _
      gcongr
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => qs ^ i)]
    gcongr
    exact geom_sum_le hqs0.le hqs1 _
  have hsum₄ : ∑ j : Fin J, (2 * K) ^ a₃ * q ^ (j : ℕ) ≤ (2 * K) ^ am * (1 - q)⁻¹ := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => q ^ i)]
    have h3 := hKa a₃ ((le_max_right _ _).trans (le_max_right _ _))
    have h4 := geom_sum_le hq0.le hq1 J
    have h5 : 0 ≤ ∑ i ∈ Finset.range J, q ^ i := Finset.sum_nonneg fun i _ => by positivity
    gcongr
  have h1 := hKa a₀ (le_max_left _ _)
  have h2 : 1 ≤ (2 * K) ^ am := Real.one_le_rpow h2K ham0
  calc _ ≤ (2 * K) ^ am + (2 * K) ^ am + (2 * K) ^ am * (1 - qs)⁻¹ +
          (2 * K) ^ am * (1 - qs)⁻¹ + (2 * K) ^ am * (1 - q)⁻¹ := by gcongr
      _ = (2 * K) ^ am * D := by rw [hD]; ring
      _ ≤ (2 * K) ^ am * (2 * K) ^ D := by
          gcongr
          exact le_two_mul_rpow_of_nonneg hK hD0
      _ = _ := (Real.rpow_add h2K0 _ _).symm

/-- **E32b for the large levels**, from E27-E31 and named statements of the other parts. -/
theorem largeLevels_of (hchain : ChainExistence.Stmt) (hlev : LevelEnvironment.Stmt)
    (hsol : StartSolutions.Stmt) (hmean : MeanPrice.Stmt) (hid : CubeIdentity.Stmt)
    (hcomp : MeanComparison.Stmt) (hloc : LocalPrices.Stmt) (htail : TailFour.Stmt)
    (hramp : RampExistence.Stmt) (hdiff : TrialDifference.Stmt) (hmeas : TrialMeasurable.Stmt)
    (hlocal : StripLocal.Stmt) (hslope : StripSlope.Stmt) (hflat : StripFlat.Stmt)
    (hret : ReturnedMean.Stmt) (hband : BandPrice.Stmt) (hlast : BandTail.Stmt) :
    LargeLevels.Stmt := by
  intro d 𝔟 E₀ m₀ m 𝒩 c hd hκ hE₀ hm₀ hC h𝒩 hc
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_isBump d
  -- the constants
  obtain ⟨cN, hcN⟩ := hchain d 𝔟 (by omega) hκ
  obtain ⟨N₁, hN₁, hstrip⟩ := strip_costs hlev hsol hcomp hlocal hslope hd hκ hE₀ hm₀ hC h𝒩 hρ hρ
  set c' := cN c (N₁ + 1) with hc'def
  have hc' : 1 ≤ c' := by
    have := hcN.mono c hc (Nat.zero_le (N₁ + 1))
    rw [hcN.zero c hc] at this
    linarith
  set E := E₀ (1 / 4) c' with hEdef
  obtain ⟨C₁, hC₁, hstrip⟩ := hstrip c' E hc' le_rfl
  obtain ⟨r₀, hr₀, hdiff⟩ := hdiff d (by omega)
  obtain ⟨Mr, hrampM⟩ := hramp d (by omega)
  set Cw := C₁ + r₀ with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  obtain ⟨A₁, a₁, hA₁, ha₁, hstrip⟩ := hstrip Cw (fun k => 2 * |Mr k| + 1) (by linarith)
  obtain ⟨A₂, hA₂, hchains⟩ := exists_isStripChain hE₀ hcN hc hN₁ (E := E) le_rfl
  obtain ⟨A₃, a₃, q, hA₃, ha₃, hq0, hq1, hbands⟩ := band_costs hlev hsol hcomp htail hramp hband
    hlast hd hκ hE₀ hm₀ hC hρ hρ hc' (E := E) le_rfl N₁
  obtain ⟨Cf, hCf, hflat⟩ := hflat d 𝔟 c' (by omega) hc' ρ (fun k => 2 * |Mr k| + 1) hρ
  obtain ⟨s, c₀, hs⟩ := exists_levelConst hlev hsol (by omega : 3 ≤ d) 𝔟 hc'
  set A := max A₁ (max A₂ A₃) with hAdef
  have hA : 0 ≤ A := hA₁.trans (le_max_left _ _)
  have hη : 0 < Exterior.eta ∧ Exterior.eta < 1 := by norm_num [Exterior.eta]
  set qs : ℝ := 2 ^ (-(Exterior.eta / 32)) with hqs
  have hqs0 : 0 < qs := by positivity
  have hqs1 : qs < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set a₀ := (Cf + Cw + (1 + A)) / 2 with ha₀
  set D : ℝ := 2 + 2 * (1 - qs)⁻¹ + (1 - q)⁻¹ with hD
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ (1 - qs)⁻¹ := inv_nonneg.2 (by linarith)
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
  have hGlev : ∀ i, IsLevel V c' (G i) ∧ HasChildren 𝔟 (LevelClass.all d) c' V K (G i) := fun i =>
    hcN.level_children hc (by omega) hn hK hV (hG i).1
  have hF' : IsLevel V c' F := hGk ▸ (hGlev k).1
  have hFch : HasChildren 𝔟 (LevelClass.all d) c' V K F := hGk ▸ (hGlev k).2
  have hGA : ∀ A', A' ≤ A → ∀ i, (2 * K) ^ A' ≤ (G i).U := fun A' h i =>
    (Real.rpow_le_rpow_of_exponent_le h2K h).trans (hG i).2.2.2.1
  have hpairs : ∀ i, ∃ u₁ u₂, IsMinimizer V (G i) b u₁ u₂ ∧
      ∀ᵐ x ∂V.law, IsCurrentField (pairCurrent (G i) (u₁ x) (u₂ x) x) := fun i => by
    obtain ⟨m, κ₀, h1, h2⟩ := hs n S V K hn hK hV _ (hGlev i).1
    obtain ⟨u₁, u₂, hu⟩ := exists_isMinimizer h2 b
    exact ⟨u₁, u₂, hu, hu.isCurrentField_of_meanPrice (by omega) hmean hK.le (hGlev i).1 h1 h2⟩
  choose u₁ u₂ hu hcur using hpairs
  choose H i₀ hH using fun i => hchains n S V K hn hK hV (G i) (hG i).1
    (hGA A₂ ((le_max_left _ _).trans (le_max_right _ _)) i)
  -- the ramps
  set w : ℕ → ℝ := fun i => (2 * K) ^ Cw * (G i).U ^ (1 - Exterior.eta / 8) with hw
  have hGU : ∀ i, 1 ≤ (G i).U := fun i => (hG i).1.one_le
  have hη' : 0 ≤ 1 - Exterior.eta / 8 := by linarith
  have hw1 : ∀ i, (2 * K) ^ Cw ≤ w i := fun i =>
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hGU i) hη')
  have hw0 : ∀ i, 1 ≤ w i := fun i => (Real.one_le_rpow h2K hCw0).trans (hw1 i)
  have hwr : ∀ i, r₀ ≤ w i := fun i => by
    refine ((le_two_mul_rpow_of_nonneg hK.le hr₀).trans ?_).trans (hw1 i)
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have hwmono : ∀ i, w i ≤ w (i + 1) := fun i => by
    have h1 := (hG i).2.2.2.2.1
    have h2 := hGU i
    simp only [hw]
    gcongr
  have hw2 : ∀ i, w (i + 1) ≤ 2 * w i := fun i => by
    have h1 := (hG i).2.2.2.2.2
    have h2 := hGU i
    have h3 := hGU (i + 1)
    have h4 : (G (i + 1)).U ^ (1 - Exterior.eta / 8) ≤ 2 * (G i).U ^ (1 - Exterior.eta / 8) := by
      calc (G (i + 1)).U ^ (1 - Exterior.eta / 8) ≤ (2 * (G i).U) ^ (1 - Exterior.eta / 8) := by
            gcongr
        _ = 2 ^ (1 - Exterior.eta / 8) * (G i).U ^ (1 - Exterior.eta / 8) :=
            Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 ^ (1 : ℝ) * (G i).U ^ (1 - Exterior.eta / 8) := by
            gcongr
            · norm_num
            · linarith
        _ = _ := by rw [Real.rpow_one]
    simp only [hw]
    calc (2 * K) ^ Cw * (G (i + 1)).U ^ (1 - Exterior.eta / 8) ≤
          (2 * K) ^ Cw * (2 * (G i).U ^ (1 - Exterior.eta / 8)) := by gcongr
      _ = _ := by ring
  choose r hr using fun i => hrampM z₀ L (w i) (by linarith [hw0 i])
  -- the cutoffs
  obtain ⟨hstripξ, hθsmooth, hθzero, hθsum⟩ := cutoffs_facts hr hw0 hwmono hw2 k
  set θ := cutoffs r k with hθ
  set ξ : Fin (k + 1) → Vec d → ℝ := fun i y => θ i y - if i = Fin.last k then 1 else 0 with hξ
  have hcpt : ∀ (f : Vec d → ℝ) (w' : ℝ), (∀ y ∉ innerBox z₀ L w', f y = 0) →
      HasCompactSupport f := fun f w' h => HasCompactSupport.intro isCompact_innerBox h
  -- the bands
  have huF : IsMinimizer V F b (u₁ k) (u₂ k) := hGk ▸ hu k
  have hHF : IsStripChain 𝔟 V c' E K N₁ F (H k) (i₀ k) := by
    have := hH k
    rwa [hGk] at this
  obtain ⟨J, rb, K', yb, gb, hbd, hlastc⟩ := hbands n S V K hn hK hV F hF' hFch
    ((Real.rpow_le_rpow_of_exponent_le h2K ((le_max_right _ _).trans (le_max_right _ _))).trans
      hbig) (H k) (i₀ k) hHF b (u₁ k) (u₂ k) huF z₀ L hL
  set l₀ := 2 ^ i₀ k * (H k N₁).radius Exterior.bet (1 / 4) E K with hl₀
  have hW := hHF.level N₁ le_rfl
  have hl₀0 : 0 < l₀ := by
    have := (hE₀.radius_facts hc' le_rfl (by omega) hn hK hV hW).1
    positivity
  set B₀ := F.U * F.form b * (L : ℝ) ^ (d - 1) with hB₀
  have hf := Level.form_nonneg hF b
  have hB₀0 : 0 ≤ B₀ := by positivity
  -- the strips
  choose y₁ y₂ g₁ g₂ hy₁ hy₂ hc₂ hc₃ using fun i : Fin (k + 1) =>
    hstrip n S V K hn hK hV F (G i) hF' (hGlev i).1 (hG i).2.2.1 (hGlev i).2 (hG i).2.1
      (hGA A₁ (le_max_left _ _) i) (H i) (i₀ i) (hH i) b (u₁ i) (u₂ i) (hu i) z₀ L (ξ i) hL
      (hstripξ i)
  -- the data of E27
  let X : Sample d S → ∀ i : Fin (k + 1), CutData d n (N₁ + i₀ i) := fun x i =>
    stripCut (G i) ρ ρ (θ i) b (u₁ i) (u₂ i) E K N₁ (H i) (i₀ i) x
  have hposDef : ∀ (i : Fin (k + 1)) (j : Fin (N₁ + i₀ i + 1)),
      (stripMean E K N₁ (H i) j).PosDef := by
    intro i j
    have hS : ∀ j' ≤ N₁, 0 < (H i j').radius Exterior.bet (1 / 4) E K := fun j' hj' => by
      linarith [(hE₀.radius_facts hc' le_rfl (by omega) hn hK hV ((hH i).level j' hj')).1]
    unfold stripMean
    split_ifs with h
    · exact ((hH i).level _ h).posDef_A.smul (hS _ h)
    · have := hS N₁ le_rfl
      exact ((hH i).level N₁ le_rfl).posDef_A.smul (by positivity)
  have hadmX : ∀ᵐ x ∂V.law, ∀ i, (X x i).IsAdmissible := by
    filter_upwards [ae_all_iff.2 fun i : Fin (k + 1) => hcur i] with x hx i
    exact ⟨hρ, hρ, hθsmooth i, hcpt _ _ (hθzero i), hx i, hposDef i,
      fun j _ => ((hH i).level _ (min_le_right _ _)).isMeanMatrix.skew⟩
  have hE27 := hadmX.mono fun x hx =>
    hdiff n k (fun i => N₁ + i₀ i) (X x) ρ b.1 b.2 z₀ L hL (fun i => ⟨hx i, rfl, rfl, rfl⟩)
      fun i y hy => hθzero i y fun h => hy (innerBox_anti (hwr i) h)
  have hcurF : ∀ᵐ x ∂V.law, IsCurrentField (pairCurrent F (u₁ k x) (u₂ k x) x) := hGk ▸ hcur k
  have hE30 := hcurF.mono fun x hx =>
    hret d n ρ ρ b.1 b.2 (u₁ k x + u₂ k x) (pairCurrent F (u₁ k x) (u₂ k x) x) (H k N₁).A l₀
      K' (by omega) hρ hρ hx hW.posDef_A hl₀0 fun j => (hbd j).2.2.1
  have hum : ∀ i, (∀ y, Measurable fun x => u₁ i x y) ∧ ∀ y, Measurable fun x => u₂ i x y :=
    fun i => ⟨(hu i).forward.1, (hu i).adjoint.1⟩
  have hXm : ∀ i : Fin (k + 1), (∀ y, Measurable fun x => (X x i).voltage (X x i).meanPot y) ∧
      ∀ z a, Measurable fun x => (X x i).current z a := fun i =>
    (hmeas d n (N₁ + i₀ i) S (G i) ρ ρ (θ i) b (u₁ i) (u₂ i) (by omega) hρ hρ (hθsmooth i)
      (hcpt _ _ (hθzero i)) (hG i).1.measurable_net (hum i).1 (hum i).2).1 _ _ (hposDef i)
  have hbandcorr : ∀ j, IsCubeCorrection (n := n) V z₀ L
      (fun x => bandVolt (rb j) (minBandPot ρ (H k N₁).A (2 ^ j * l₀) b (u₁ k) (u₂ k) x))
      (fun x => bandCurrent (rb j)
        (minBandTensor F ρ ρ (H k N₁).A (2 ^ j * l₀) (K' j) b (u₁ k) (u₂ k) x)) := by
    intro j
    obtain ⟨h1, ⟨w', hw', h2⟩, -⟩ := hbd j
    have hm := (hmeas d n 0 S F ρ ρ (rb j) b (u₁ k) (u₂ k) (by omega) hρ hρ h1 (hcpt _ _ h2)
      hF.measurable_net (hum k).1 (hum k).2).2 (H k N₁).A (K' j) (2 ^ j * l₀) hW.posDef_A
      (by positivity)
    refine ⟨hm.1, hm.2, ?_⟩
    filter_upwards [hE30] with x hx
    exact hx.2.1 j z₀ L w' (rb j) hw' h1 h2
  -- the prices
  obtain ⟨m', κ₀, hEnv, hSol⟩ := hs n S V K hn hK hV F hF'
  have hflat' := hflat n S V K hn hK hV F hF' b z₀ L (w 0) (fun y => 1 - r 0 y) hL (hw0 0)
    ((hr 0).isStrip_one_sub (by linarith [hw0 0]))
  have hwG : w 0 ≤ (2 * K) ^ Cw * (2 * K) ^ (1 + A) := by
    have h1 : (G 0).U ^ (1 - Exterior.eta / 8) ≤ (G 0).U := by
      calc (G 0).U ^ (1 - Exterior.eta / 8) ≤ (G 0).U ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (hGU 0) (by linarith)
        _ = _ := Real.rpow_one _
    have h2 : 2 * (2 * K) ^ A ≤ (2 * K) ^ (1 + A) := by
      rw [Real.rpow_add h2K0, Real.rpow_one]
      gcongr
      linarith
    simp only [hw]
    gcongr
    exact h1.trans (hG0.trans h2)
  have hc₀ := hflat'.mono (B' := ENNReal.ofReal (((2 * K) ^ a₀) ^ 2 * B₀)) (by
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((2 * K) ^ a₀) ^ 2 = (2 * K) ^ Cf * ((2 * K) ^ Cw * (2 * K) ^ (1 + A)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      congr 1
      rw [ha₀]
      push_cast
      ring
    rw [e]
    calc (2 * K) ^ Cf * (w 0 * F.U * F.form b * (L : ℝ) ^ (d - 1)) =
          (2 * K) ^ Cf * w 0 * B₀ := by ring
      _ ≤ (2 * K) ^ Cf * ((2 * K) ^ Cw * (2 * K) ^ (1 + A)) * B₀ := by gcongr)
  have hT := sum_roots_le (a₀ := a₀) (a₃ := a₃) hK.le ha₁ hη.1 hq0 hq1 (J := J) hGU hG2
  have hfinal := cubePrice_le_of_parts hloc hmean hid hK.le hF' hEnv hSol huF hL
    (f₀ := fun x z a => flatVolt b.1 z a + ∑ i, cellVolt ((X x i).voltage (X x i).meanPot) z a)
    (h₀ := fun x z a => flatCurrent b.2 a + ∑ i, (X x i).current z a)
    (p := fun x z a => (X x (Fin.last k)).meanPot (intVec z + a.point))
    (p' := fun x z a => faceFlux (X x (Fin.last k)).meanFlux z a)
    (σ := fun i x => ((X x i).withCutoff (ξ i)).stripVolt)
    (σ' := fun i x => ((X x i).withCutoff (ξ i)).stripCurrent)
    (w := fun (j : Fin J) x =>
      bandVolt (rb j) (minBandPot ρ (H k N₁).A (2 ^ (j : ℕ) * l₀) b (u₁ k) (u₂ k) x))
    (w' := fun (j : Fin J) x => bandCurrent (rb j)
      (minBandTensor F ρ ρ (H k N₁).A (2 ^ (j : ℕ) * l₀) (K' j) b (u₁ k) (u₂ k) x))
    (w₃ := fun j : Fin J => yb j) (g₃ := fun j : Fin J => gb j)
    (μ := fun (j : Fin J) x z a => cellVolt (bandVolt (fun y' => rb j y' - 1)
      (minBandPot ρ (H k N₁).A (2 ^ (j : ℕ) * l₀) b (u₁ k) (u₂ k) x)) z a)
    (μ' := fun (j : Fin J) x z a => bandCurrent (fun y' => rb j y' - 1)
      (minBandTensor F ρ ρ (H k N₁).A (2 ^ (j : ℕ) * l₀) (K' j) b (u₁ k) (u₂ k) x) z a)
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
    have e3 : (L : ℝ) ^ d = L * (L : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [e1, hB₀, e3, Real.rpow_one, ← e2]
    field_simp
  · intro z a
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => (hXm i).1 (glue z a))
  · intro z a
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => (hXm i).2 z a)
  · filter_upwards [hE27] with x hx using hx.1
  · filter_upwards [hE27] with x hx z a
    have h1 := hx.2.1 z a
    simp only [hθsum, X, stripCut, minCut] at h1 ⊢
    exact h1
  · filter_upwards [hE27] with x hx z a
    have h1 := hx.2.2.1 z a
    simp only [hθsum, X, stripCut, minCut, hGk, Fin.val_last] at h1 ⊢
    exact h1
  · filter_upwards [hE30] with x hx z a
    have h1 := hx.2.2 rb (fun j => (hbd j).1) J z a
    rw [Finset.sum_range, Finset.sum_range, Finset.sum_range, Finset.sum_range] at h1
    have e1 : (X x (Fin.last k)).meanPot = kernelMean ρ ((2 ^ 0 * l₀) • (H k N₁).A)
        (potential b.1 (u₁ k x + u₂ k x)) := by
      change kernelMean ρ (stripMean E K N₁ (H k) (Fin.last (N₁ + i₀ k))) _ = _
      rw [stripMean_last]
      rfl
    have e2 : (X x (Fin.last k)).meanFlux = kernelMean ρ ((2 ^ 0 * l₀) • (H k N₁).A)
        (minFlux F ρ b (u₁ k) (u₂ k) x) := by
      change kernelMean ρ (stripMean E K N₁ (H k) (Fin.last (N₁ + i₀ k)))
        (minFlux (G k) ρ b (u₁ k) (u₂ k) x) = _
      rw [stripMean_last, hGk]
    rw [e1, e2]
    exact h1

end HDHC
