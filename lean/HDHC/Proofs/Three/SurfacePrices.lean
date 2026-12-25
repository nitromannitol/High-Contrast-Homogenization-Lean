module

public import HDHC.Proofs.Three.SurfaceLists
public import HDHC.Statements.Three.WideBandPrice
public import HDHC.Statements.Three.WideStripLocal
public import HDHC.Statements.Three.WideStripSlope
public import HDHC.Statements.ThreeStart.StartTail

/-!
# The prices of the strips and of the bands in three dimensions

All costs are written as `t² B₀`, `B₀ = V^{1+ε} 𝒢_V(b) L²`, where the numbers `t` decrease
geometrically: `V^{4s}`, `s = ε / 4`, is taken out of the sum, since the terms of a level `U` cost
`V U^{2s}` and `U^{2s} ≤ V^{4s} U^{-2s}`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

theorem isShape_surface {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : IsShape (1 / 2 + ε / 3) (1 / 2) := by
  constructor <;> linarith

/-! ## Strips -/

theorem wideStrip_arith {K κ e C Cw U T f g ℓ ε : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (he : κ * κ ≤ (2 * K) ^ e) (hU : 1 ≤ U) (hUT : U ≤ T) (hε : 0 < ε) (hf : 0 ≤ f) (hℓ : 0 ≤ ℓ)
    (hg : g ≤ κ * (T / U) * f) :
    κ * ((2 * K) ^ C * U ^ (ε / 6) * ((2 * K) ^ Cw * U ^ (1 / 2 + ε / 3 + 1 / 2) * g * ℓ)) ≤
      ((2 * K) ^ ((C + Cw + e) / 2) * U ^ (-(ε / 4))) ^ 2 * (T ^ (1 + ε) * f * ℓ) := by
  have h2K : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hT0 : 0 < T := by linarith
  have e1 : ((2 * K) ^ ((C + Cw + e) / 2) * U ^ (-(ε / 4))) ^ 2 =
      (2 * K) ^ C * (2 * K) ^ Cw * (2 * K) ^ e * U ^ (-(ε / 2)) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2K.le,
      ← Real.rpow_mul hU0.le, ← Real.rpow_add h2K, ← Real.rpow_add h2K]
    congr 2 <;> push_cast <;> ring
  have e2 : U ^ (ε / 6) * U ^ (1 / 2 + ε / 3 + 1 / 2) = U ^ (-(ε / 2)) * U ^ ε * U := by
    nth_rw 5 [← Real.rpow_one U]
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
    congr 1
    ring
  have e3 : U ^ ε ≤ T ^ ε := Real.rpow_le_rpow hU0.le hUT hε.le
  have e4 : T ^ (1 + ε) = T * T ^ ε := by rw [Real.rpow_add hT0, Real.rpow_one]
  rw [e1, e4]
  calc κ * ((2 * K) ^ C * U ^ (ε / 6) * ((2 * K) ^ Cw * U ^ (1 / 2 + ε / 3 + 1 / 2) * g * ℓ))
      = κ * (2 * K) ^ C * (2 * K) ^ Cw * (U ^ (ε / 6) * U ^ (1 / 2 + ε / 3 + 1 / 2)) * ℓ * g := by
        ring
    _ ≤ κ * (2 * K) ^ C * (2 * K) ^ Cw * (U ^ (ε / 6) * U ^ (1 / 2 + ε / 3 + 1 / 2)) * ℓ *
        (κ * (T / U) * f) := by gcongr
    _ = (κ * κ) * ((2 * K) ^ C * (2 * K) ^ Cw * U ^ (-(ε / 2)) * (T * U ^ ε * f * ℓ)) := by
        rw [e2]
        field_simp
    _ ≤ (2 * K) ^ e * ((2 * K) ^ C * (2 * K) ^ Cw * U ^ (-(ε / 2)) * (T * T ^ ε * f * ℓ)) := by
        gcongr
    _ = _ := by ring

/-- (a)-(d) of AC16 for the strip of a level `G`, priced at the level `F`. -/
theorem wideStrip_costs (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (hcomp : MeanComparison.Stmt) (hlocal : WideStripLocal.Stmt) (hslope : WideStripSlope.Stmt)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {𝔟 : CompactBase} (hκ : 2000 ≤ 𝔟.compare)
    {E₀ : ℝ → ℝ → ℝ} (hE₀ : IsThreshold 3 𝔟 E₀) {m₀ : ℕ} (hm₀ : 2 ≤ m₀)
    (hC : CompactBound 3 𝔟 E₀ (1 / 2 + ε / 3) (1 / 2) m₀) {ρ χ : Vec 3 → ℝ} (hρ : IsBump ρ)
    (hχ : IsBump χ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 2) c ≤ E → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Cw : ℝ) (M : ℕ → ℝ), C₁ ≤ Cw → ∃ A a : ℝ, 0 ≤ A ∧ 0 ≤ a ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level 3 n S, IsLevel V c F → IsLevel V c G →
      (IsReduction V 𝔟.compare G F ∨ G = F) → HasChildren 𝔟 (LevelClass.all 3) c V K G →
      (2 * K) ^ A ≤ G.U → ∀ H : ℕ → Level 3 n S, IsLevelList 𝔟 V c N G H →
      ∀ b u₁ u₂, IsMinimizer V G b u₁ u₂ → ∀ (z₀ : Fin 3 → ℤ) (L : ℕ) (ξ : Vec 3 → ℝ), 1 ≤ L →
      IsWideStrip z₀ L (G.rampWidth (1 / 2 + ε / 3) Cw K) M ξ →
      let X := listCut G (1 / 2 + ε / 3) (1 / 2) E K N H ρ χ ξ b u₁ u₂
      let B := ENNReal.ofReal (((2 * K) ^ a * G.U ^ (-(ε / 4))) ^ 2 *
        (F.U ^ (1 + ε) * F.form b * (L : ℝ) ^ 2))
      ∃ (y₁ y₂ : Sample 3 S → Contact 3 n → ℝ)
        (g₁ g₂ : Sample 3 S → (Fin 3 → ℤ) → Terminal 3 n → ℝ),
        IsCubeCorrection V z₀ L y₁ g₁ ∧ IsCubeCorrection V z₀ L y₂ g₂ ∧
        HasCost V F z₀ L
          (fun x z a => (X x).stripVolt z a - (X x).slopeVolt z a + cellVolt (y₁ x) z a)
          (fun x z a => (X x).stripCurrent z a - (X x).slopeCurrent z a + g₁ x z a) B ∧
        HasCost V F z₀ L (fun x z a => (X x).slopeVolt z a + cellVolt (y₂ x) z a)
          (fun x z a => (X x).slopeCurrent z a + g₂ x z a) B := by
  have hsh := isShape_surface hε hε1
  obtain ⟨N₂, hN₂, hlocal⟩ := hlocal 3 𝔟 E₀ _ m₀ le_rfl hκ hE₀ hsh hm₀ hC ρ χ hρ hχ (ε / 6)
    (by positivity)
  obtain ⟨N₃, hN₃, hslope⟩ := hslope 3 𝔟 E₀ _ m₀ le_rfl hκ hE₀ hsh hm₀ hC ρ χ hρ hχ (ε / 6)
    (by positivity)
  refine ⟨max N₂ N₃, hN₂.trans (le_max_left _ _), fun c E hc hE => ?_⟩
  obtain ⟨C₂, hC₂, hlocal⟩ := hlocal _ c E (le_max_left _ _) hc hE
  obtain ⟨C₃, hC₃, hslope⟩ := hslope _ c E (le_max_right _ _) hc hE
  obtain ⟨s, c₀, hs⟩ := exists_levelConst hlev hsol (le_refl 3) 𝔟 hc
  refine ⟨max C₂ C₃, hC₂.trans (le_max_left _ _), fun Cw M hCw => ?_⟩
  have hCw0 : 0 ≤ Cw := (hC₂.trans (le_max_left _ _)).trans hCw
  obtain ⟨C₄, hC₄, hlocal⟩ := hlocal Cw M ((le_max_left _ _).trans hCw)
  obtain ⟨C₅, hC₅, hslope⟩ := hslope Cw M ((le_max_right _ _).trans hCw)
  set κ := 𝔟.compare with hκdef
  have hκ0 : 0 ≤ κ := by linarith
  refine ⟨max C₄ C₅, (max C₄ C₅ + Cw + κ * κ) / 2, hC₄.trans (le_max_left _ _), by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F G hF hG hr hch hbig H hlist b u₁ u₂ hu z₀ L ξ hL hξ X B
  have h2K : 1 ≤ 2 * K := by linarith
  have hU := hG.one_le
  have hT := hF.one_le
  have hf := Level.form_nonneg hF b
  have hUT : G.U ≤ F.U := by
    rcases hr with hr | rfl
    · exact hr.le
    · exact le_rfl
  have hform : G.form b ≤ κ * (F.U / G.U) * F.form b := by
    rcases hr with hr | rfl
    · obtain ⟨m, κ₀, h1, h2⟩ := hs n S V K hn hK hV F hF
      obtain ⟨m', κ₀', h3, h4⟩ := hs n S V K hn hK hV G hG
      exact form_le_of_isReduction hcomp (by norm_num) hK.le (by linarith) hF hG hr h1 h2 h3 h4 b
    · rw [div_self (by linarith), mul_one]
      exact le_mul_of_one_le_left hf (by linarith)
  have key : ∀ C, 0 ≤ C → C ≤ max C₄ C₅ →
      ∀ f h : Sample 3 S → (Fin 3 → ℤ) → Terminal 3 n → ℝ,
      HasCost V G z₀ L f h (lossFactor K G.U C (ε / 6) * ENNReal.ofReal
        (G.rampWidth (1 / 2 + ε / 3) Cw K * G.form b * (L : ℝ) ^ (3 - 1))) →
      HasCost V F z₀ L f h B := by
    intro C hC0 hCle f h hc
    have hc' : HasCost V F z₀ L f h (ENNReal.ofReal κ *
        (lossFactor K G.U C (ε / 6) * ENNReal.ofReal
          (G.rampWidth (1 / 2 + ε / 3) Cw K * G.form b * (L : ℝ) ^ (3 - 1)))) := by
      rcases hr with hr | rfl
      · exact hc.of_isReduction hκ0 hF hG hr
      · refine hc.mono (le_mul_of_one_le_left zero_le ?_)
        exact ENNReal.one_le_ofReal.2 (by linarith)
    refine hc'.mono ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ0]
    refine ENNReal.ofReal_le_ofReal ((wideStrip_arith hK.le hκ0
      (le_two_mul_rpow_of_nonneg hK.le (mul_nonneg hκ0 hκ0)) hU hUT hε hf (by positivity)
      hform).trans ?_)
    have : (2 * K) ^ ((C + Cw + κ * κ) / 2) ≤ (2 * K) ^ ((max C₄ C₅ + Cw + κ * κ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    have : 0 ≤ F.U := by linarith
    norm_num only
    gcongr
  obtain ⟨y₁, g₁, h1, h2⟩ := hlocal n S V K hn hK hV G hG hch
    ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)).trans hbig) H hlist b u₁ u₂ hu
    z₀ L ξ hL hξ
  obtain ⟨y₂, g₂, h3, h4⟩ := hslope n S V K hn hK hV G hG
    ((Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)).trans hbig) H hlist b u₁ u₂ hu
    z₀ L ξ hL hξ
  exact ⟨y₁, y₂, g₁, g₂, h1, h3, key C₄ hC₄ (le_max_left _ _) _ _ h2,
    key C₅ hC₅ (le_max_right _ _) _ _ h4⟩

/-! ## Bands -/

/-- `q^{2j} = (2^j)^{-θ}` for `q = 2^{-θ/2}`. -/
theorem sq_pow_two_rpow (θ : ℝ) (j : ℕ) :
    (((2 : ℝ) ^ (-(θ / 2))) ^ j) ^ 2 = ((2 : ℝ) ^ j) ^ (-θ) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2, ← Real.rpow_mul h2]
  congr 1
  push_cast
  ring

/-- The cost of a band below `(2KU)^M`. -/
theorem wideBand_arith {K C Cw U f ℓ ε x M : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hε : 0 < ε)
    (hM : 0 < M) (hf : 0 ≤ f) (hℓ : 0 ≤ ℓ) (hx : 0 < x) (hxM : x ≤ (2 * K * U) ^ M) :
    (2 * K) ^ C * U ^ (ε / 6) * ((2 * K) ^ Cw * U ^ (1 / 2 + ε / 3 + 1 / 2) * f * ℓ) ≤
      (2 * K) ^ (C + Cw + ε / 2) * x ^ (-(ε / (2 * M))) * (U ^ (1 + ε) * f * ℓ) := by
  have h2K : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : (2 * K) ^ (-(ε / 2)) * U ^ (-(ε / 2)) ≤ x ^ (-(ε / (2 * M))) := by
    have h2 : ((2 * K * U) ^ M) ^ (-(ε / (2 * M))) = (2 * K) ^ (-(ε / 2)) * U ^ (-(ε / 2)) := by
      rw [← Real.rpow_mul (by positivity), ← Real.mul_rpow h2K.le hU0.le]
      congr 1
      field_simp
    rw [← h2]
    exact Real.rpow_le_rpow_of_nonpos hx hxM (by
      have : 0 < ε / (2 * M) := by positivity
      linarith)
  have e1 : (2 * K) ^ (C + Cw + ε / 2) * (2 * K) ^ (-(ε / 2)) = (2 * K) ^ C * (2 * K) ^ Cw := by
    rw [← Real.rpow_add h2K, ← Real.rpow_add h2K]
    congr 1
    ring
  have e2 : U ^ (-(ε / 2)) * U ^ (1 + ε) = U ^ (ε / 6) * U ^ (1 / 2 + ε / 3 + 1 / 2) := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
    congr 1
    ring
  calc _ = (2 * K) ^ C * (2 * K) ^ Cw * (U ^ (ε / 6) * U ^ (1 / 2 + ε / 3 + 1 / 2)) * f * ℓ := by
        ring
    _ = (2 * K) ^ (C + Cw + ε / 2) * ((2 * K) ^ (-(ε / 2)) * U ^ (-(ε / 2))) *
        (U ^ (1 + ε) * f * ℓ) := by rw [← e1, ← e2]; ring
    _ ≤ _ := by gcongr

/-- The factor of `BandTail` at a length above `(2KU)^M`, `M ≥ 50 C`. -/
theorem tailBand_arith {B l C M : ℝ} (hB : 1 ≤ B) (hCM : 50 * C ≤ M) (h : B ^ M ≤ l) :
    B ^ C * l ^ (-(1 / 50) : ℝ) ≤ 1 := by
  have hB0 : 0 < B := by linarith
  have h3 : l ^ (-(1 / 50) : ℝ) ≤ (B ^ M) ^ (-(1 / 50) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
  rw [← Real.rpow_mul hB0.le] at h3
  calc B ^ C * l ^ (-(1 / 50) : ℝ) ≤ B ^ C * B ^ (M * -(1 / 50)) := by gcongr
    _ = B ^ (C + M * -(1 / 50)) := (Real.rpow_add hB0 _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)

/-- The bands and the last remaining pair at the top level: (f), (g) of AC16 for the lengths up to
`(2KU)^M` and E31 with TAIL(1/25) for all others. -/
theorem wideBand_costs (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (hcomp : MeanComparison.Stmt) (htail : StartTail.Stmt) (hramp : RampExistence.Stmt)
    (hband : WideBandPrice.Stmt) (hlast : BandTail.Stmt) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {𝔟 : CompactBase} (hκ : 2000 ≤ 𝔟.compare) {E₀ : ℝ → ℝ → ℝ} (hE₀ : IsThreshold 3 𝔟 E₀) {m₀ : ℕ}
    (hm₀ : 2 ≤ m₀) (hC : CompactBound 3 𝔟 E₀ (1 / 2 + ε / 3) (1 / 2) m₀) {ρ χ : Vec 3 → ℝ}
    (hρ : IsBump ρ) (hχ : IsBump χ) {c E : ℝ} (hc : 1 ≤ c) (hE : E₀ (1 / 2) c ≤ E) :
    ∃ A a q : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ 0 < q ∧ q < 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all 3) c V K F → (2 * K) ^ A ≤ F.U →
      ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (z₀ : Fin 3 → ℤ) (L : ℕ), 1 ≤ L →
      let l₀ := F.radius (1 / 2 + ε / 3) (1 / 2) E K
      let B₀ := F.U ^ (1 + ε) * F.form b * (L : ℝ) ^ 2
      ∃ (J : ℕ) (r : ℕ → Vec 3 → ℝ) (K' : ℕ → Mat 3) (y : ℕ → Sample 3 S → Contact 3 n → ℝ)
        (g : ℕ → Sample 3 S → (Fin 3 → ℤ) → Terminal 3 n → ℝ),
        (∀ j, ContDiff ℝ ∞ (r j) ∧ (∃ w : ℝ, 0 < w ∧ ∀ y ∉ innerBox z₀ L w, r j y = 0) ∧
          IsSkewMat (K' j) ∧ IsCubeCorrection V z₀ L (y j) (g j) ∧
          HasCost V F z₀ L
            (fun x z a => cellVolt (bandVolt (fun y' => r j y' - 1)
              (minBandPot χ F.A (2 ^ j * l₀) b u₁ u₂ x)) z a + cellVolt (y j x) z a)
            (fun x z a => bandCurrent (fun y' => r j y' - 1)
              (minBandTensor F ρ χ F.A (2 ^ j * l₀) (K' j) b u₁ u₂ x) z a + g j x z a)
            (ENNReal.ofReal (((2 * K) ^ a * q ^ j) ^ 2 * B₀))) ∧
        HasCost V F z₀ L
          (fun x z a => kernelMean χ ((2 ^ J * l₀) • F.A) (potential b.1 (u₁ x + u₂ x))
            (intVec z + a.point))
          (fun x => faceFlux (kernelMean χ ((2 ^ J * l₀) • F.A) (minFlux F ρ b u₁ u₂ x)))
          (ENNReal.ofReal (1 ^ 2 * B₀)) := by
  have hsh := isShape_surface hε hε1
  obtain ⟨s, c₀, hs⟩ := exists_levelConst hlev hsol (le_refl 3) 𝔟 hc
  obtain ⟨c₆, hcomp⟩ := hcomp 3 s c₀ (by norm_num)
  obtain ⟨M', hramp⟩ := hramp 3 (by norm_num)
  obtain ⟨Ct, hCt, hlast⟩ := hlast 3 𝔟 1 (1 / 25) c (max c₆ 0 + 2) le_rfl (by norm_num)
    (by norm_num) hc (by positivity) (htail 𝔟 c hc) ρ χ M' hρ hχ
  obtain ⟨Cl, hCl, hband⟩ := hband 3 𝔟 E₀ _ m₀ le_rfl hκ hE₀ hsh hm₀ hC ρ χ hρ hχ c E hc hE
  set M : ℝ := 50 * Ct + 25 with hM
  obtain ⟨Cb, hCb, hband⟩ := hband Cl M (ε / 6) M' le_rfl (by linarith)
  have hM0 : 0 < M := by positivity
  set θ : ℝ := ε / (2 * M) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 50 := by
    rw [hθ, div_le_iff₀ (by positivity)]
    linarith
  set q : ℝ := 2 ^ (-(θ / 2)) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨Cb, (Cb + Cl + ε / 2) / 2, q, hCb, by positivity, hq0,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith), ?_⟩
  intro n S _ _ V K hn hK hV F hF hch hbig b u₁ u₂ hu z₀ L hL l₀ B₀
  have h2K : 1 ≤ 2 * K := by linarith
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hKU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have hf := Level.form_nonneg hF b
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hU1 : 1 ≤ F.U ^ (1 + ε) := Real.one_le_rpow hU (by linarith)
  have hB₀ : 0 ≤ B₀ := by positivity
  have hfB : F.form b * (L : ℝ) ^ 2 ≤ B₀ := by
    have : 0 ≤ F.form b * (L : ℝ) ^ 2 := by positivity
    calc _ ≤ F.U ^ (1 + ε) * (F.form b * (L : ℝ) ^ 2) := le_mul_of_one_le_left this hU1
      _ = B₀ := by simp only [B₀]; ring
  obtain ⟨hr1, hr2, -⟩ := hE₀.one_level _ _ c E hsh hc hE n S V K hn hK hV F hF
  have hUβ : 1 ≤ F.U ^ (1 / 2 + ε / 3) := Real.one_le_rpow hU (by linarith)
  have hl₀ : 1 ≤ l₀ := hUβ.trans hr1
  have hrad : HasRadiusGE (F.L (1 / 2 + ε / 3) (1 / 2) E K) 1 := fun w => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg w)) (hr2 w)
    have : 1 ≤ 10 * ((3 : ℕ) : ℝ) * F.U ^ (1 / 2 + ε / 3) := by push_cast; linarith
    nlinarith
  have hl : ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 ^ j * l₀ := fun j => le_mul_of_one_le_right (by positivity) hl₀
  have hl1 : ∀ j : ℕ, 1 ≤ 2 ^ j * l₀ := fun j => (one_le_pow₀ (by norm_num)).trans (hl j)
  have hradj : ∀ j : ℕ, HasRadiusGE ((2 ^ j * l₀) • F.A) 1 := fun j => by
    have e : (2 ^ j * l₀) • F.A = (2 ^ j : ℝ) • F.L (1 / 2 + ε / 3) (1 / 2) E K := by
      rw [Level.L, smul_smul]
    rw [e]
    exact hrad.smul_of_one_le (one_le_pow₀ (by norm_num))
  have hAnorm : opNorm F.A + opNorm F.A⁻¹ ≤ (2 * K * F.U) ^ (max c₆ 0 + 2) := by
    obtain ⟨m, κ₀, h1, h2⟩ := hs n S V K hn hK hV _ hF
    have h3 := (hcomp n S _ K _ hK.le hU h1 h2 _ _
      (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀)).2.1
    refine opNorm_A_add_le hF hK.le (le_max_right c₆ 0) fun a => ?_
    have hv := vecNormSq_nonneg a
    refine ⟨le_trans ?_ (h3 a).1, (h3 a).2.1.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K
        (neg_le_neg (le_max_left _ _))) hv
    · have := Real.rpow_le_rpow_of_exponent_le h2K (le_max_left c₆ 0)
      gcongr
  have key : ∀ j : ℕ, ∃ (r : Vec 3 → ℝ) (K' : Mat 3) (y : Sample 3 S → Contact 3 n → ℝ)
      (g : Sample 3 S → (Fin 3 → ℤ) → Terminal 3 n → ℝ),
      ContDiff ℝ ∞ r ∧ (∃ w : ℝ, 0 < w ∧ ∀ y ∉ innerBox z₀ L w, r y = 0) ∧
        IsSkewMat K' ∧ IsCubeCorrection V z₀ L y g ∧
        HasCost V F z₀ L
          (fun x z a => cellVolt (bandVolt (fun y' => r y' - 1)
            (minBandPot χ F.A (2 ^ j * l₀) b u₁ u₂ x)) z a + cellVolt (y x) z a)
          (fun x z a => bandCurrent (fun y' => r y' - 1)
            (minBandTensor F ρ χ F.A (2 ^ j * l₀) K' b u₁ u₂ x) z a + g x z a)
          (ENNReal.ofReal (((2 * K) ^ ((Cb + Cl + ε / 2) / 2) * q ^ j) ^ 2 * B₀)) := by
    intro j
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have ha2 : ((2 * K) ^ ((Cb + Cl + ε / 2) / 2) * q ^ j) ^ 2 =
        (2 * K) ^ (Cb + Cl + ε / 2) * ((2 : ℝ) ^ j) ^ (-θ) := by
      rw [mul_pow, hq, sq_pow_two_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 2
      push_cast
      ring
    rcases le_or_gt (2 ^ j * l₀) ((2 * K * F.U) ^ M) with h | h
    · have hw : 0 < F.rampWidth (1 / 2 + ε / 3) Cl K * (2 ^ j * l₀ / l₀) := by
        unfold Level.rampWidth
        have : 0 < l₀ := by linarith
        positivity
      obtain ⟨r, hr⟩ := hramp z₀ L _ hw
      obtain ⟨y, g, h1, h2⟩ := hband n S V K hn hK hV F hF hch hbig b u₁ u₂ hu z₀ L (2 ^ j * l₀) r
        hL (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))) h hr
      refine ⟨r, F.Km, y, g, hr.contDiff, ⟨_, hw, hr.eq_zero⟩, hF.isMeanMatrix.skew, h1,
        h2.mono ?_⟩
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ha2]
      exact ENNReal.ofReal_le_ofReal
        (wideBand_arith hK.le hU hε hM0 hf (by positivity) h2j ((hl j).trans h))
    · obtain ⟨r, hr⟩ := hramp z₀ L (2 ^ j * l₀) (by linarith [hl1 j])
      have h1 := (hlast n S V K hn hK hV F hF b u₁ u₂ hu _ (2 ^ j * l₀) hF.posDef_A hAnorm (hl1 j)
        (hradj j) z₀ L hL).1 r hr
      refine ⟨r, 0, _, _, hr.contDiff, ⟨_, by linarith [hl1 j], hr.eq_zero⟩, ?_,
        isCubeCorrection_zero V z₀ L, ?_⟩
      · simp [IsSkewMat]
      simp only [show ∀ (z : Fin 3 → ℤ) (a : Terminal 3 n),
        cellVolt (fun _ : Contact 3 n => (0 : ℝ)) z a = 0 from fun _ _ => rfl, add_zero]
      refine h1.mono (ENNReal.ofReal_le_ofReal ?_)
      have hlp : 0 < 2 ^ j * l₀ := by linarith [hl1 j]
      have e1 : (2 ^ j * l₀) ^ (-(1 / 25) : ℝ) =
          (2 ^ j * l₀) ^ (-(1 / 50) : ℝ) * (2 ^ j * l₀) ^ (-(1 / 50) : ℝ) := by
        rw [← Real.rpow_add hlp]
        norm_num
      have e2 : (2 ^ j * l₀) ^ (-(1 / 50) : ℝ) ≤ ((2 : ℝ) ^ j) ^ (-θ) :=
        (Real.rpow_le_rpow_of_nonpos h2j (hl j) (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith))
      have e3 := tailBand_arith (C := Ct) hKU (by linarith) h.le
      have e5 : 1 ≤ (2 * K) ^ (Cb + Cl + ε / 2) := Real.one_le_rpow h2K (by positivity)
      rw [ha2]
      calc (2 * K * F.U) ^ Ct * (2 ^ j * l₀) ^ (-(1 / 25) : ℝ) * F.form b * (L : ℝ) ^ (3 - 1)
          = ((2 * K * F.U) ^ Ct * (2 ^ j * l₀) ^ (-(1 / 50) : ℝ)) *
              (2 ^ j * l₀) ^ (-(1 / 50) : ℝ) * (F.form b * (L : ℝ) ^ 2) := by rw [e1]; ring
        _ ≤ 1 * ((2 : ℝ) ^ j) ^ (-θ) * B₀ := by gcongr
        _ ≤ (2 * K) ^ (Cb + Cl + ε / 2) * ((2 : ℝ) ^ j) ^ (-θ) * B₀ := by gcongr
  choose r K' y g hr using key
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (max (L : ℝ) ((2 * K * F.U) ^ M))
    (one_lt_two (α := ℝ))
  refine ⟨J, r, K', y, g, hr, ?_⟩
  have h1 := (hlast n S V K hn hK hV F hF b u₁ u₂ hu _ (2 ^ J * l₀) hF.posDef_A hAnorm (hl1 J)
    (hradj J) z₀ L hL).2
  refine h1.mono (ENNReal.ofReal_le_ofReal ?_)
  have hlp : 0 < 2 ^ J * l₀ := by linarith [hl1 J]
  have hLJ : (L : ℝ) ≤ 2 ^ J * l₀ := ((le_max_left _ _).trans hJ.le).trans (hl J)
  have e3 := tailBand_arith (C := Ct) hKU (by linarith)
    (((le_max_right _ _).trans hJ.le).trans (hl J))
  have e1 : (2 ^ J * l₀) ^ (-1 - 1 / 25 : ℝ) =
      (2 ^ J * l₀) ^ (-(1 / 50) : ℝ) * (2 ^ J * l₀) ^ (-(1 / 50) : ℝ) * (2 ^ J * l₀)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlp, ← Real.rpow_add hlp]
    norm_num
  have e2 : (2 ^ J * l₀) ^ (-(1 / 50) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hl1 J) (by norm_num)
  have e4 : (2 ^ J * l₀)⁻¹ * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 2 := by
    rw [inv_mul_le_iff₀ hlp]
    calc (L : ℝ) ^ 3 = L * (L : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have e6 : 0 ≤ (2 ^ J * l₀)⁻¹ := by positivity
  calc (2 * K * F.U) ^ Ct * (2 ^ J * l₀) ^ (-1 - 1 / 25 : ℝ) * F.form b * (L : ℝ) ^ 3
      = ((2 * K * F.U) ^ Ct * (2 ^ J * l₀) ^ (-(1 / 50) : ℝ)) * (2 ^ J * l₀) ^ (-(1 / 50) : ℝ) *
          F.form b * ((2 ^ J * l₀)⁻¹ * (L : ℝ) ^ 3) := by rw [e1]; ring
    _ ≤ 1 * 1 * F.form b * (L : ℝ) ^ 2 := by gcongr
    _ = F.form b * (L : ℝ) ^ 2 := by ring
    _ ≤ 1 ^ 2 * B₀ := by rw [one_pow, one_mul]; exact hfB

end HDHC
