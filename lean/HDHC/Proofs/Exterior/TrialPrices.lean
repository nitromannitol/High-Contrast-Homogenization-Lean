module

public import HDHC.Proofs.Exterior.TrialLevels
public import HDHC.Proofs.Exterior.TrialSum
public import HDHC.Statements.Compact.TailFour
public import HDHC.Statements.Exterior.BandPrice
public import HDHC.Statements.Exterior.BandTail
public import HDHC.Statements.Exterior.RampExistence
public import HDHC.Statements.Exterior.StripLocal
public import HDHC.Statements.Exterior.StripSlope

/-!
# The prices of the strips and of the bands at the top level

The bounds of E28, E29, E30b and E31 in the form `t² B₀`, `B₀ = V 𝒢_V(b) L^{d-1}`, where the numbers
`t` decrease geometrically.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-! ## Environments and minimizing pairs of levels -/

/-- The levels of a class are environments with solutions, with common constants. -/
theorem exists_levelConst (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt) {d : ℕ}
    (hd : 3 ≤ d) (𝔟 : CompactBase) {c : ℝ} (hc : 1 ≤ c) : ∃ (s : WalkConst) (c₀ : ℝ),
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
        (F.walkEnv V m κ₀).IsEnvironment s K F.U ∧ (F.walkEnv V m κ₀).HasSolutions K F.U c₀ := by
  obtain ⟨s, hs⟩ := hlev d 𝔟 c (by omega) hc
  obtain ⟨c₀, hsol⟩ := hsol d s hd
  refine ⟨s, c₀, fun n S _ _ V K hn hK hV F hF => ?_⟩
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  exact ⟨m, κ₀, hE, hsol n S _ K F.U hK.le hF.one_le hE hm⟩

theorem exists_isMinimizer {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S}
    {F : Level d n S} {K c₀ κ₀ : ℝ} {m : Sample d S → Contact d n → ℝ}
    (h : (F.walkEnv V m κ₀).HasSolutions K F.U c₀) (b : BlockVec d) :
    ∃ u₁ u₂, IsMinimizer V F b u₁ u₂ := by
  obtain ⟨u₁, h1, -⟩ := h _ (Or.inl rfl) (splitSlope F.T F.Km b.1 b.2 1)
  obtain ⟨u₂, h2, -⟩ := h _ (Or.inr rfl) (splitSlope F.T F.Km b.1 b.2 (-1))
  exact ⟨u₁, u₂, h1, h2⟩

theorem Level.form_nonneg {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) (b : BlockVec d) : 0 ≤ F.form b :=
  div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)

theorem isCubeCorrection_zero {d n : ℕ} {S : Type} [MeasurableSpace S] (V : CellEnv d S)
    (z₀ : Fin d → ℤ) (L : ℕ) :
    IsCubeCorrection (n := n) V z₀ L (fun _ _ => 0) (fun _ _ _ => 0) where
  measurable_volt _ := measurable_const
  measurable_current _ _ := measurable_const
  isCorrection := Filter.Eventually.of_forall fun _ => IsCorrection.zero _

/-- A constant at least one is a power of `2K`. -/
theorem le_two_mul_rpow_of_nonneg {K : ℝ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 ≤ x) : x ≤ (2 * K) ^ x := by
  have h1 : x + 1 ≤ (1 + 1 : ℝ) ^ x ∨ x < 1 := by
    rcases lt_or_ge x 1 with h | h
    · exact Or.inr h
    · left
      have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h
      linarith
  rcases h1 with h | h
  · calc x ≤ (1 + 1 : ℝ) ^ x := by linarith
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) hx
  · exact h.le.trans (Real.one_le_rpow (by linarith) hx)

/-! ## Strips -/

theorem strip_arith {K κ e C Cw U T f g ℓ η : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (he : κ * κ ≤ (2 * K) ^ e) (hU : 1 ≤ U) (hT : 0 ≤ T) (hf : 0 ≤ f) (hℓ : 0 ≤ ℓ)
    (hg : g ≤ κ * (T / U) * f) :
    κ * ((2 * K) ^ C * U ^ (η / 16) * ((2 * K) ^ Cw * U ^ (1 - η / 8) * g * ℓ)) ≤
      ((2 * K) ^ ((C + Cw + e) / 2) * U ^ (-(η / 32))) ^ 2 * (T * f * ℓ) := by
  have h2K : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have e1 : ((2 * K) ^ ((C + Cw + e) / 2) * U ^ (-(η / 32))) ^ 2 =
      (2 * K) ^ C * (2 * K) ^ Cw * (2 * K) ^ e * U ^ (-(η / 16)) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2K.le,
      ← Real.rpow_mul hU0.le, ← Real.rpow_add h2K, ← Real.rpow_add h2K]
    congr 2 <;> push_cast <;> ring
  have e2 : U ^ (η / 16) * U ^ (1 - η / 8) = U ^ (-(η / 16)) * U := by
    rw [← Real.rpow_add hU0]
    nth_rw 3 [← Real.rpow_one U]
    rw [← Real.rpow_add hU0]
    congr 1
    ring
  rw [e1]
  calc κ * ((2 * K) ^ C * U ^ (η / 16) * ((2 * K) ^ Cw * U ^ (1 - η / 8) * g * ℓ))
      = κ * (2 * K) ^ C * (2 * K) ^ Cw * (U ^ (η / 16) * U ^ (1 - η / 8)) * ℓ * g := by ring
    _ ≤ κ * (2 * K) ^ C * (2 * K) ^ Cw * (U ^ (η / 16) * U ^ (1 - η / 8)) * ℓ *
        (κ * (T / U) * f) := by gcongr
    _ = (κ * κ) * ((2 * K) ^ C * (2 * K) ^ Cw * U ^ (-(η / 16)) * (T * f * ℓ)) := by
        rw [e2]
        field_simp
    _ ≤ (2 * K) ^ e * ((2 * K) ^ C * (2 * K) ^ Cw * U ^ (-(η / 16)) * (T * f * ℓ)) := by gcongr
    _ = _ := by ring

/-- E28 and E29 for the strip of a level `G`, priced at the level `F`. -/
theorem strip_costs (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (hcomp : MeanComparison.Stmt) (hlocal : StripLocal.Stmt) (hslope : StripSlope.Stmt) {d : ℕ}
    (hd : 4 ≤ d) {𝔟 : CompactBase} (hκ : 2000 ≤ 𝔟.compare) {E₀ : ℝ → ℝ → ℝ}
    (hE₀ : IsThreshold d 𝔟 E₀) {m₀ m : ℕ} (hm₀ : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) {𝒩 : LevelClass d}
    (h𝒩 : HasVarianceBound d 𝔟 E₀ 𝒩 m) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Cw : ℝ) (M : ℕ → ℝ), C₁ ≤ Cw → ∃ A a : ℝ, 0 ≤ A ∧ 0 ≤ a ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G →
      (IsReduction V 𝔟.compare G F ∨ G = F) → HasChildren 𝔟 (LevelClass.all d) c V K G →
      𝒩 n S V K G → (2 * K) ^ A ≤ G.U →
      ∀ (H : ℕ → Level d n S) (i₀ : ℕ), IsStripChain 𝔟 V c E K N₁ G H i₀ →
      ∀ b u₁ u₂, IsMinimizer V G b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ), 1 ≤ L →
      IsStrip z₀ L ((2 * K) ^ Cw * G.U ^ (1 - Exterior.eta / 8)) M ξ →
      let X := stripCut G ρ χ ξ b u₁ u₂ E K N₁ H i₀
      let B := ENNReal.ofReal (((2 * K) ^ a * G.U ^ (-(Exterior.eta / 32))) ^ 2 *
        (F.U * F.form b * (L : ℝ) ^ (d - 1)))
      ∃ (y₁ y₂ : Sample d S → Contact d n → ℝ)
        (g₁ g₂ : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y₁ g₁ ∧ IsCubeCorrection V z₀ L y₂ g₂ ∧
        HasCost V F z₀ L
          (fun x z a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y₁ x) z a)
          (fun x z a => (X x).stripCurrent z a - (X x).slopeCurrent z a + g₁ x z a) B ∧
        HasCost V F z₀ L (fun x z a => (X x).slopeVolt z a + cellVolt (y₂ x) z a)
          (fun x z a => (X x).slopeCurrent z a + g₂ x z a) B := by
  have : NeZero d := ⟨by omega⟩
  have hη : 0 < Exterior.eta := by norm_num [Exterior.eta]
  obtain ⟨N₂, hN₂, hlocal⟩ := hlocal d 𝔟 E₀ m₀ hd hκ hE₀ hm₀ hC ρ χ hρ hχ
  obtain ⟨N₃, hN₃, hslope⟩ := hslope d 𝔟 E₀ m₀ m 𝒩 hd hκ hE₀ hm₀ hC h𝒩 ρ χ hρ hχ
  refine ⟨max N₂ N₃, hN₂.trans (le_max_left _ _), fun c E hc hE => ?_⟩
  obtain ⟨C₂, hC₂, hlocal⟩ := hlocal _ c E (le_max_left _ _) hc hE
  obtain ⟨C₃, hC₃, hslope⟩ := hslope _ c E (le_max_right _ _) hc hE
  obtain ⟨s, c₀, hs⟩ := exists_levelConst hlev hsol (by omega : 3 ≤ d) 𝔟 hc
  refine ⟨max C₂ C₃, hC₂.trans (le_max_left _ _), fun Cw M hCw => ?_⟩
  have hCw0 : 0 ≤ Cw := (hC₂.trans (le_max_left _ _)).trans hCw
  obtain ⟨C₄, hC₄, hlocal⟩ := hlocal Cw M (Exterior.eta / 16) ((le_max_left _ _).trans hCw)
    (by positivity)
  obtain ⟨C₅, hC₅, hslope⟩ := hslope Cw M (Exterior.eta / 16) ((le_max_right _ _).trans hCw)
    (by positivity)
  set κ := 𝔟.compare with hκdef
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨max C₄ C₅, (max C₄ C₅ + Cw + κ * κ) / 2, hC₄.trans (le_max_left _ _), by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F G hF hG hr hch hcl hbig H i₀ hchain b u₁ u₂ hu z₀ L ξ hL hξ X B
  have h2K : 1 ≤ 2 * K := by linarith
  have hU := hG.one_le
  have hT := hF.one_le
  have hf := Level.form_nonneg hF b
  have hform : G.form b ≤ κ * (F.U / G.U) * F.form b := by
    rcases hr with hr | rfl
    · obtain ⟨m, κ₀, h1, h2⟩ := hs n S V K hn hK hV F hF
      obtain ⟨m', κ₀', h3, h4⟩ := hs n S V K hn hK hV G hG
      exact form_le_of_isReduction hcomp (by omega) hK.le (by linarith) hF hG hr h1 h2 h3 h4 b
    · rw [div_self (by linarith), mul_one]
      exact le_mul_of_one_le_left hf (by linarith)
  have key : ∀ C, 0 ≤ C → C ≤ max C₄ C₅ →
      ∀ f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ,
      HasCost V G z₀ L f h (lossFactor K G.U C (Exterior.eta / 16) * ENNReal.ofReal
        ((2 * K) ^ Cw * G.U ^ (1 - Exterior.eta / 8) * G.form b * (L : ℝ) ^ (d - 1))) →
      HasCost V F z₀ L f h B := by
    intro C hC0 hCle f h hc
    have hc' : HasCost V F z₀ L f h (ENNReal.ofReal κ *
        (lossFactor K G.U C (Exterior.eta / 16) * ENNReal.ofReal
          ((2 * K) ^ Cw * G.U ^ (1 - Exterior.eta / 8) * G.form b * (L : ℝ) ^ (d - 1)))) := by
      rcases hr with hr | rfl
      · exact hc.of_isReduction hκ0 hF hG hr
      · refine hc.mono (le_mul_of_one_le_left zero_le ?_)
        exact ENNReal.one_le_ofReal.2 (by linarith)
    refine hc'.mono ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ0]
    refine ENNReal.ofReal_le_ofReal ((strip_arith hK.le hκ0
      (le_two_mul_rpow_of_nonneg hK.le (mul_nonneg hκ0 hκ0)) hU (by linarith) hf (by positivity)
      hform).trans ?_)
    have : (2 * K) ^ ((C + Cw + κ * κ) / 2) ≤ (2 * K) ^ ((max C₄ C₅ + Cw + κ * κ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    have : 0 ≤ F.U := by linarith
    gcongr
  obtain ⟨y₁, g₁, h1, h2⟩ := hlocal n S V K hn hK hV G hG hch
    ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)).trans hbig) H i₀ hchain b u₁ u₂ hu
    z₀ L ξ hL hξ
  obtain ⟨y₂, g₂, h3, h4⟩ := hslope n S V K hn hK hV G hG hch hcl
    ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)).trans hbig) H i₀ hchain b u₁ u₂ hu
    z₀ L ξ hL hξ
  exact ⟨y₁, y₂, g₁, g₂, h1, h3, key C₄ hC₄ (le_max_left _ _) _ _ h2,
    key C₅ hC₅ (le_max_right _ _) _ _ h4⟩

/-! ## Bands -/

theorem IsThreshold.radius_facts {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ}
    (hE₀ : IsThreshold d 𝔟 E₀) {c E : ℝ} (hc : 1 ≤ c) (hE : E₀ (1 / 4) c ≤ E) (hd : 1 ≤ d) {n : ℕ}
    {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n)
    (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F) :
    1 ≤ F.radius Exterior.bet (1 / 4) E K ∧ HasRadiusGE (F.L Exterior.bet (1 / 4) E K) 1 ∧
      0 < √(opNorm F.M) := by
  have hshape : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hU := hF.one_le
  obtain ⟨h1, h2, h3⟩ := hE₀.one_level Exterior.bet (1 / 4) c E hshape hc hE n S V K hn hK hV F hF
  have h4 : 1 ≤ F.U ^ Exterior.bet :=
    Real.one_le_rpow hU (by norm_num [Exterior.bet, Exterior.eps])
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨h4.trans h1, fun w => ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg w)) (h2 w)
    have : 1 ≤ 10 * d * F.U ^ Exterior.bet := by nlinarith
    nlinarith
  · by_contra h
    have h0 : √(opNorm F.M) = 0 := le_antisymm (not_lt.1 h) (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at h3
    have := Real.rpow_pos_of_pos (by linarith : 0 < F.U) (2 * Exterior.bet + 1 / 2)
    linarith

theorem HasRadiusGE.smul_of_one_le {d : ℕ} {L : Mat d} (h : HasRadiusGE L 1) {t : ℝ} (ht : 1 ≤ t) :
    HasRadiusGE (t • L) 1 := by
  intro w
  have h1 := h w
  have h2 : vecNormSq ((t • L) *ᵥ w) = t ^ 2 * vecNormSq (L *ᵥ w) := by
    rw [smul_mulVec]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  have h3 := vecNormSq_nonneg (L *ᵥ w)
  have h4 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  calc 1 ^ 2 * vecNormSq w ≤ vecNormSq (L *ᵥ w) := h1
    _ ≤ t ^ 2 * vecNormSq (L *ᵥ w) := le_mul_of_one_le_left h3 h4

/-- The bands and the last remaining pair at the top level: E30b for the lengths up to `U^M` and
E31 for all others. The ramps and the skew matrices depend on the length. -/
theorem band_costs (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (hcomp : MeanComparison.Stmt) (htail : TailFour.Stmt) (hramp : RampExistence.Stmt)
    (hband : BandPrice.Stmt) (hlast : BandTail.Stmt) {d : ℕ} (hd : 4 ≤ d) {𝔟 : CompactBase}
    (hκ : 2000 ≤ 𝔟.compare) {E₀ : ℝ → ℝ → ℝ} (hE₀ : IsThreshold d 𝔟 E₀) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : IsBump χ) {c E : ℝ} (hc : 1 ≤ c) (hE : E₀ (1 / 4) c ≤ E) (N₁ : ℕ) :
    ∃ A a q : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ 0 < q ∧ q < 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all d) c V K F → (2 * K) ^ A ≤ F.U →
      ∀ (H : ℕ → Level d n S) (i₀ : ℕ), IsStripChain 𝔟 V c E K N₁ F H i₀ →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L →
      let l₀ := 2 ^ i₀ * (H N₁).radius Exterior.bet (1 / 4) E K
      let B₀ := F.U * F.form b * (L : ℝ) ^ (d - 1)
      ∃ (J : ℕ) (r : ℕ → Vec d → ℝ) (K' : ℕ → Mat d) (y : ℕ → Sample d S → Contact d n → ℝ)
        (g : ℕ → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        (∀ j, ContDiff ℝ ∞ (r j) ∧ (∃ w : ℝ, 0 < w ∧ ∀ y ∉ innerBox z₀ L w, r j y = 0) ∧
          IsSkewMat (K' j) ∧ IsCubeCorrection V z₀ L (y j) (g j) ∧
          HasCost V F z₀ L
            (fun x z a => cellVolt (bandVolt (fun y' => r j y' - 1)
              (minBandPot χ (H N₁).A (2 ^ j * l₀) b u₁ u₂ x)) z a + cellVolt (y j x) z a)
            (fun x z a => bandCurrent (fun y' => r j y' - 1)
              (minBandTensor F ρ χ (H N₁).A (2 ^ j * l₀) (K' j) b u₁ u₂ x) z a + g j x z a)
            (ENNReal.ofReal (((2 * K) ^ a * q ^ j) ^ 2 * B₀))) ∧
        HasCost V F z₀ L
          (fun x z a => kernelMean χ ((2 ^ J * l₀) • (H N₁).A) (potential b.1 (u₁ x + u₂ x))
            (intVec z + a.point))
          (fun x => faceFlux (kernelMean χ ((2 ^ J * l₀) • (H N₁).A) (minFlux F ρ b u₁ u₂ x)))
          (ENNReal.ofReal (1 ^ 2 * B₀)) := by
  obtain ⟨s, c₀, hs⟩ := exists_levelConst hlev hsol (by omega : 3 ≤ d) 𝔟 hc
  obtain ⟨c₆, hcomp⟩ := hcomp d s c₀ (by omega)
  obtain ⟨M', hramp⟩ := hramp d (by omega)
  obtain ⟨Ct, hCt, hlast⟩ := hlast d 𝔟 1 (1 / 2) c (max c₆ 0 + 2) (by omega) (by norm_num)
    (by norm_num) hc (by positivity) (htail d 𝔟 1 c hd le_rfl hc) ρ χ M' hρ hχ
  obtain ⟨Cl, hCl, hband⟩ := hband d 𝔟 E₀ m₀ hd hκ hE₀ hm₀ hC ρ χ hρ hχ c E hc hE
  set M : ℝ := 8 * Ct + 1 with hM
  have hsig : 0 < Exterior.sig ∧ Exterior.sig ≤ 1 := by norm_num [Exterior.sig]
  obtain ⟨Cb, hCb, hband⟩ := hband Cl M (Exterior.sig / 8) M' le_rfl (by linarith)
  set θ : ℝ := Exterior.sig / (8 * M) with hθ
  have hM1 : 1 ≤ M := by linarith
  have hθ0 : 0 < θ := div_pos hsig.1 (by linarith)
  have hθ1 : θ ≤ 1 / 4 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    linarith
  set q : ℝ := 2 ^ (-(θ / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hqj : ∀ j : ℕ, (q ^ j) ^ 2 = ((2 : ℝ) ^ j) ^ (-θ) := fun j => by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [hq, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2,
      ← Real.rpow_mul h2]
    congr 1
    push_cast
    ring
  refine ⟨max Cb 1, Cb / 2, q, by positivity, by positivity, hq0,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith), ?_⟩
  intro n S _ _ V K hn hK hV F hF hch hbig H i₀ hchain b u₁ u₂ hu z₀ L hL l₀ B₀
  have h2K : 1 ≤ 2 * K := by linarith
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hKU : 2 * K ≤ F.U := by
    refine le_trans ?_ hbig
    calc 2 * K = (2 * K) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)
  have hf := Level.form_nonneg hF b
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hB₀ : 0 ≤ B₀ := by positivity
  have hW := hchain.level N₁ le_rfl
  have hWU := hW.one_le
  obtain ⟨hS, hrad, -⟩ := hE₀.radius_facts hc hE (by omega) hn hK hV hW
  obtain ⟨-, -, hMpos⟩ := hE₀.radius_facts hc hE (by omega) hn hK hV hF
  have hl₀ : 1 ≤ l₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hS
  have hl : ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 ^ j * l₀ := fun j => le_mul_of_one_le_right (by positivity) hl₀
  have hl1 : ∀ j : ℕ, 1 ≤ 2 ^ j * l₀ := fun j => (one_le_pow₀ (by norm_num)).trans (hl j)
  have hradj : ∀ j : ℕ, HasRadiusGE ((2 ^ j * l₀) • (H N₁).A) 1 := fun j => by
    have e : (2 ^ j * l₀) • (H N₁).A =
        (2 ^ j * 2 ^ i₀ : ℝ) • (H N₁).L Exterior.bet (1 / 4) E K := by
      rw [Level.L, smul_smul, mul_assoc]
    rw [e]
    exact hrad.smul_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by norm_num)))
  have hAnorm : opNorm (H N₁).A + opNorm (H N₁).A⁻¹ ≤ (2 * K * F.U) ^ (max c₆ 0 + 2) := by
    obtain ⟨m, κ₀, h1, h2⟩ := hs n S V K hn hK hV _ hW
    have h3 := (hcomp n S _ K _ hK.le hWU h1 h2 _ _
      (Level.isMeanMatrix_walkEnv hW.isMeanMatrix m κ₀)).2.1
    refine (opNorm_A_add_le hW hK.le (le_max_right c₆ 0) fun a => ?_).trans ?_
    · have hv := vecNormSq_nonneg a
      refine ⟨le_trans ?_ (h3 a).1, (h3 a).2.1.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K
          (neg_le_neg (le_max_left _ _))) hv
      · have := Real.rpow_le_rpow_of_exponent_le h2K (le_max_left c₆ 0)
        gcongr
    · have := hchain.reduction.le
      gcongr
  have htailU : (2 * K * F.U) ^ Ct ≤ F.U ^ (2 * Ct) := by
    rw [two_mul Ct, Real.rpow_add hU0, ← Real.mul_rpow hU0.le hU0.le]
    gcongr
  -- the lengths above `U^M`
  have hfar : ∀ l : ℝ, 1 ≤ l → F.U ^ M ≤ l → (2 * K * F.U) ^ Ct * l ^ (-(1 / 4) : ℝ) ≤ 1 := by
    intro l h1 h2
    have h3 : l ^ (-(1 / 4) : ℝ) ≤ (F.U ^ M) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
    rw [← Real.rpow_mul hU0.le] at h3
    calc (2 * K * F.U) ^ Ct * l ^ (-(1 / 4) : ℝ) ≤ F.U ^ (2 * Ct) * F.U ^ (M * -(1 / 4)) := by
          gcongr
      _ = F.U ^ (2 * Ct + M * -(1 / 4)) := (Real.rpow_add hU0 _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hU (by rw [hM]; linarith)
  have key : ∀ j : ℕ, ∃ (r : Vec d → ℝ) (K' : Mat d) (y : Sample d S → Contact d n → ℝ)
      (g : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      ContDiff ℝ ∞ r ∧ (∃ w : ℝ, 0 < w ∧ ∀ y ∉ innerBox z₀ L w, r y = 0) ∧
        IsSkewMat K' ∧ IsCubeCorrection V z₀ L y g ∧
        HasCost V F z₀ L
          (fun x z a => cellVolt (bandVolt (fun y' => r y' - 1)
            (minBandPot χ (H N₁).A (2 ^ j * l₀) b u₁ u₂ x)) z a + cellVolt (y x) z a)
          (fun x z a => bandCurrent (fun y' => r y' - 1)
            (minBandTensor F ρ χ (H N₁).A (2 ^ j * l₀) K' b u₁ u₂ x) z a + g x z a)
          (ENNReal.ofReal (((2 * K) ^ (Cb / 2) * q ^ j) ^ 2 * B₀)) := by
    intro j
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have ha2 : ((2 * K) ^ (Cb / 2) * q ^ j) ^ 2 = (2 * K) ^ Cb * ((2 : ℝ) ^ j) ^ (-θ) := by
      rw [mul_pow, hqj, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 2
      push_cast
      ring
    rcases le_or_gt (2 ^ j * l₀) (F.U ^ M) with h | h
    · have hw : 0 < (2 * K) ^ Cl * (2 ^ j * l₀) * √(opNorm F.M) := by
        have := hl1 j
        positivity
      obtain ⟨r, hr⟩ := hramp z₀ L _ hw
      obtain ⟨y, g, h1, h2⟩ := hband n S V K hn hK hV F hF hch
        ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)).trans hbig) _ hW
        hchain.reduction hchain.top b u₁ u₂ hu z₀ L (2 ^ j * l₀) r hL
        (hchain.le_last.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))))
        h hr
      refine ⟨r, F.Km, y, g, hr.contDiff, ⟨_, hw, hr.eq_zero⟩, hF.isMeanMatrix.skew, h1,
        h2.mono ?_⟩
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ha2]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : F.U ^ (Exterior.sig / 8) * F.U ^ (1 - Exterior.sig / 4) =
          F.U ^ (-(Exterior.sig / 8)) * F.U := by
        rw [← Real.rpow_add hU0]
        nth_rw 3 [← Real.rpow_one F.U]
        rw [← Real.rpow_add hU0]
        congr 1
        ring
      have e2 : F.U ^ (-(Exterior.sig / 8)) ≤ ((2 : ℝ) ^ j) ^ (-θ) := by
        have e3 : F.U ^ (-(Exterior.sig / 8)) = (F.U ^ M) ^ (-θ) := by
          rw [← Real.rpow_mul hU0.le, hθ]
          congr 1
          field_simp
        rw [e3]
        exact Real.rpow_le_rpow_of_nonpos h2j ((hl j).trans h) (by linarith)
      calc (2 * K) ^ Cb * F.U ^ (Exterior.sig / 8) *
            (F.U ^ (1 - Exterior.sig / 4) * F.form b * (L : ℝ) ^ (d - 1))
          = (2 * K) ^ Cb * (F.U ^ (Exterior.sig / 8) * F.U ^ (1 - Exterior.sig / 4)) *
              (F.form b * (L : ℝ) ^ (d - 1)) := by ring
        _ = (2 * K) ^ Cb * F.U ^ (-(Exterior.sig / 8)) * B₀ := by rw [e1]; ring
        _ ≤ _ := by gcongr
    · obtain ⟨r, hr⟩ := hramp z₀ L (2 ^ j * l₀) (by linarith [hl1 j])
      have h1 := (hlast n S V K hn hK hV F hF b u₁ u₂ hu _ (2 ^ j * l₀) hW.posDef_A hAnorm (hl1 j)
        (hradj j) z₀ L hL).1 r hr
      refine ⟨r, 0, _, _, hr.contDiff, ⟨_, by linarith [hl1 j], hr.eq_zero⟩, ?_,
        isCubeCorrection_zero V z₀ L, ?_⟩
      · simp [IsSkewMat]
      simp only [show ∀ (z : Fin d → ℤ) (a : Terminal d n),
        cellVolt (fun _ : Contact d n => (0 : ℝ)) z a = 0 from fun _ _ => rfl, add_zero]
      refine h1.mono (ENNReal.ofReal_le_ofReal ?_)
      have hlp : 0 < 2 ^ j * l₀ := by linarith [hl1 j]
      have e1 : (2 ^ j * l₀) ^ (-(1 / 2) : ℝ) =
          (2 ^ j * l₀) ^ (-(1 / 4) : ℝ) * (2 ^ j * l₀) ^ (-(1 / 4) : ℝ) := by
        rw [← Real.rpow_add hlp]
        norm_num
      have e2 : (2 ^ j * l₀) ^ (-(1 / 4) : ℝ) ≤ ((2 : ℝ) ^ j) ^ (-θ) :=
        (Real.rpow_le_rpow_of_nonpos h2j (hl j) (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith))
      have e3 := hfar _ (hl1 j) h.le
      have e4 : F.form b * (L : ℝ) ^ (d - 1) ≤ B₀ := by
        have : 0 ≤ F.form b * (L : ℝ) ^ (d - 1) := by positivity
        calc F.form b * (L : ℝ) ^ (d - 1) ≤ F.U * (F.form b * (L : ℝ) ^ (d - 1)) :=
              le_mul_of_one_le_left this hU
          _ = B₀ := by ring
      have e5 : 1 ≤ (2 * K) ^ Cb := Real.one_le_rpow h2K hCb
      rw [ha2]
      calc (2 * K * F.U) ^ Ct * (2 ^ j * l₀) ^ (-(1 / 2) : ℝ) * F.form b * (L : ℝ) ^ (d - 1)
          = ((2 * K * F.U) ^ Ct * (2 ^ j * l₀) ^ (-(1 / 4) : ℝ)) *
              (2 ^ j * l₀) ^ (-(1 / 4) : ℝ) * (F.form b * (L : ℝ) ^ (d - 1)) := by rw [e1]; ring
        _ ≤ 1 * ((2 : ℝ) ^ j) ^ (-θ) * B₀ := by gcongr
        _ ≤ (2 * K) ^ Cb * ((2 : ℝ) ^ j) ^ (-θ) * B₀ := by gcongr
  choose r K' y g hr using key
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (max (L : ℝ) (F.U ^ M)) (one_lt_two (α := ℝ))
  refine ⟨J, r, K', y, g, hr, ?_⟩
  have h1 := (hlast n S V K hn hK hV F hF b u₁ u₂ hu _ (2 ^ J * l₀) hW.posDef_A hAnorm (hl1 J)
    (hradj J) z₀ L hL).2
  refine h1.mono (ENNReal.ofReal_le_ofReal ?_)
  have hlp : 0 < 2 ^ J * l₀ := by linarith [hl1 J]
  have hLJ : (L : ℝ) ≤ 2 ^ J * l₀ := ((le_max_left _ _).trans hJ.le).trans (hl J)
  have e3 := hfar _ (hl1 J) (((le_max_right _ _).trans hJ.le).trans (hl J))
  have e1 : (2 ^ J * l₀) ^ (-1 - 1 / 2 : ℝ) =
      (2 ^ J * l₀) ^ (-(1 / 4) : ℝ) * (2 ^ J * l₀) ^ (-(1 / 4) : ℝ) * (2 ^ J * l₀)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlp, ← Real.rpow_add hlp]
    norm_num
  have e2 : (2 ^ J * l₀) ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hl1 J) (by norm_num)
  have e4 : (2 ^ J * l₀)⁻¹ * (L : ℝ) ^ d ≤ (L : ℝ) ^ (d - 1) := by
    rw [inv_mul_le_iff₀ hlp]
    calc (L : ℝ) ^ d = L * (L : ℝ) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by gcongr
  have e6 : 0 ≤ (2 ^ J * l₀)⁻¹ := by positivity
  calc (2 * K * F.U) ^ Ct * (2 ^ J * l₀) ^ (-1 - 1 / 2 : ℝ) * F.form b * (L : ℝ) ^ d
      = ((2 * K * F.U) ^ Ct * (2 ^ J * l₀) ^ (-(1 / 4) : ℝ)) * (2 ^ J * l₀) ^ (-(1 / 4) : ℝ) *
          F.form b * ((2 ^ J * l₀)⁻¹ * (L : ℝ) ^ d) := by rw [e1]; ring
    _ ≤ 1 * 1 * F.form b * (L : ℝ) ^ (d - 1) := by gcongr
    _ ≤ F.U * F.form b * (L : ℝ) ^ (d - 1) := by
        rw [one_mul]
        gcongr
    _ = 1 ^ 2 * B₀ := by ring

/-! ## The levels of the trial -/

/-- The dyadic levels from a power of `2K` on, and the top level. -/
theorem exists_trialLevels {d : ℕ} {𝔟 : CompactBase} {𝒩 : LevelClass d} {c A K : ℝ} (hA : 0 ≤ A)
    (hK : 1 ≤ K) {n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
    (hF : IsLevel V c F) (hch : HasChildren 𝔟 𝒩 c V K F) (hbig : (2 * K) ^ A ≤ F.U) :
    ∃ (k : ℕ) (G : ℕ → Level d n S), G k = F ∧ (∀ i, IsLevel V c (G i) ∧ 𝒩 n S V K (G i) ∧
      (IsReduction V 𝔟.compare (G i) F ∨ G i = F) ∧ (2 * K) ^ A ≤ (G i).U ∧
      (G i).U ≤ (G (i + 1)).U ∧ (G (i + 1)).U ≤ 2 * (G i).U) ∧
      (∀ i ≤ k, (2 : ℝ) ^ i ≤ (G i).U) ∧ (G 0).U ≤ 2 * (2 * K) ^ A := by
  have h1 : 1 ≤ (2 * K) ^ A := Real.one_le_rpow (by linarith) hA
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h1 (one_lt_two (α := ℝ))
  have key : ∀ i : ℕ, ∃ G : Level d n S,
      (IsLevel V c G ∧ 𝒩 n S V K G ∧ (IsReduction V 𝔟.compare G F ∨ G = F)) ∧
      ((2 : ℝ) ^ (m + 1 + i) < F.U → G.U = 2 ^ (m + 1 + i)) ∧
      (F.U ≤ 2 ^ (m + 1 + i) → G = F) := by
    intro i
    rcases lt_or_ge ((2 : ℝ) ^ (m + 1 + i)) F.U with h | h
    · obtain ⟨G, h1, h2, h3, h4⟩ := hch.2 _ h
      exact ⟨G, ⟨h2, h4, Or.inl h3⟩, fun _ => h1, fun h' => absurd h' (not_le.2 h)⟩
    · exact ⟨F, ⟨hF, hch.1, Or.inr rfl⟩, fun h' => absurd h' (not_lt.2 h), fun _ => rfl⟩
  choose G hG hlt hge using key
  have hex : ∃ k : ℕ, F.U ≤ 2 ^ (m + 1 + k) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt F.U (one_lt_two (α := ℝ))
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  classical
  have hsucc : ∀ i : ℕ, (2 : ℝ) ^ (m + 1 + (i + 1)) = 2 * 2 ^ (m + 1 + i) := fun i => by
    rw [← add_assoc, pow_succ]
    ring
  refine ⟨Nat.find hex, G, hge _ (Nat.find_spec hex), fun i => ⟨(hG i).1, (hG i).2.1, (hG i).2.2,
    ?_⟩, fun i hi => ?_, ?_⟩
  · have hpos : (0 : ℝ) < 2 ^ (m + 1 + i) := by positivity
    rcases lt_or_ge ((2 : ℝ) ^ (m + 1 + i)) F.U with h | h
    · rw [hlt i h]
      refine ⟨hm2.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
      rcases lt_or_ge ((2 : ℝ) ^ (m + 1 + (i + 1))) F.U with h' | h'
      · rw [hlt _ h', hsucc]
        constructor <;> linarith
      · rw [hge _ h']
        rw [hsucc] at h'
        exact ⟨h.le, h'⟩
    · have h' : F.U ≤ 2 ^ (m + 1 + (i + 1)) := by rw [hsucc]; linarith
      rw [hge i h, hge _ h']
      exact ⟨hbig, le_rfl, by linarith [hF.one_le]⟩
  · rcases lt_or_ge ((2 : ℝ) ^ (m + 1 + i)) F.U with h | h
    · rw [hlt i h]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [hge i h]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hF.one_le
      · have h2 := Nat.find_min hex (show i - 1 < Nat.find hex by omega)
        refine le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (not_le.1 h2).le
  · have h3 : (2 : ℝ) ^ (m + 1 + 0) ≤ 2 * (2 * K) ^ A := by
      rw [add_zero, pow_succ]
      linarith
    rcases lt_or_ge ((2 : ℝ) ^ (m + 1 + 0)) F.U with h | h
    · rwa [hlt 0 h]
    · rw [hge 0 h]
      exact h.trans h3

end HDHC
