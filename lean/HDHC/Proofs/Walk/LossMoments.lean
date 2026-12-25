module

public import HDHC.Statements.Walk.LossMoments
public import HDHC.Proofs.Walk.LossMoments.Weights
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Removing weights at the price of a loss: proof

Target `HDHC.LossMoments.Stmt`. A moment of high order of the maximum is bounded by the sum of the
moments; the tail follows from Markov's inequality; the two bounds with a second variable `Z` follow
from Hölder's inequality with the exponents `p₀`, `ρ` and `ρ`, where `1 / p₀ + 2 / ρ = 1`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

namespace WalkW7

/-- The number `(2K)^x T^y` in `[0, ∞]`. -/
private noncomputable def scale (K T x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((2 * K) ^ x * T ^ y)

variable {K T : ℝ}

private theorem scale_mul (hK : 1 ≤ K) (hT : 1 ≤ T) (x y x' y' : ℝ) :
    scale K T x y * scale K T x' y' = scale K T (x + x') (y + y') := by
  have h1 : 0 < 2 * K := by linarith
  have h2 : 0 < T := by linarith
  rw [scale, scale, scale, ← ENNReal.ofReal_mul (by positivity), Real.rpow_add h1,
    Real.rpow_add h2]
  ring_nf

private theorem scale_mono (hK : 1 ≤ K) (hT : 1 ≤ T) {x y x' y' : ℝ} (hx : x ≤ x')
    (hy : y ≤ y') : scale K T x y ≤ scale K T x' y' := by
  have h1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2 : 0 < T := by linarith
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 hx)
    (Real.rpow_le_rpow_of_exponent_le hT hy) (Real.rpow_nonneg h2.le _)
    (Real.rpow_nonneg (by linarith) _))

private theorem scale_rpow (hK : 1 ≤ K) (hT : 1 ≤ T) (x y : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    scale K T x y ^ p = scale K T (x * p) (y * p) := by
  have h1 : 0 ≤ 2 * K := by linarith
  have h2 : 0 ≤ T := by linarith
  rw [scale, scale, ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _)) hp,
    Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _), Real.rpow_mul h1,
    Real.rpow_mul h2]

section

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {U : ℝ}
  {a b : ℝ} {A : Finset (Fin d → ℤ)}

/-- The moment `r` of the maximum, for polynomially many cells. -/
private theorem moment_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hT : 1 ≤ T) (ha : 1 ≤ a)
    (hA : (A.card : ℝ) ≤ (2 * K * T) ^ b) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ x, (A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a) ^ r ∂E.law ≤
      scale K T (b + max (s.cH (a * r)) 0) b := by
  refine (lintegral_sup_weights_rpow_le hE hK A ha hr).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 2 * K := by linarith
  have h2 : 0 ≤ T := by linarith
  rw [Real.rpow_add h1, mul_right_comm, ← Real.mul_rpow h1.le h2]
  exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg h1.le _)

/-- The norm of order `r` of the maximum. -/
private theorem lqNorm_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hT : 1 ≤ T) (ha : 1 ≤ a)
    (hA : (A.card : ℝ) ≤ (2 * K * T) ^ b) {r : ℝ} (hr : 1 ≤ r) :
    lqNorm r (fun x => A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a) E.law ≤
      scale K T ((b + max (s.cH (a * r)) 0) / r) (b / r) := by
  have h0 : 0 ≤ 1 / r := by positivity
  rw [lqNorm, div_eq_mul_one_div (b + max (s.cH (a * r)) 0) r, div_eq_mul_one_div b r,
    ← scale_rpow hK hT _ _ h0]
  exact ENNReal.rpow_le_rpow (moment_le hE hK hT ha hA hr) h0

/-- The tail of the maximum. -/
private theorem tail_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hT : 1 ≤ T) (ha : 1 ≤ a)
    (hA : (A.card : ℝ) ≤ (2 * K * T) ^ b) {δ q r : ℝ} (hr : 1 ≤ r) (hrq : q + b ≤ δ * r) :
    E.law {x | ENNReal.ofReal (T ^ δ) < A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a} ≤
      scale K T (b + max (s.cH (a * r)) 0) (-q) := by
  set Y : Sample d S → ℝ≥0∞ := fun x => A.sup fun z => ENNReal.ofReal (E.weights x z) ^ a
    with hY
  have hr0 : 0 ≤ r := by linarith
  have hT0 : 0 < T := by linarith
  have hYm : Measurable Y := measurable_sup_weights hE A a
  have h1 : (ENNReal.ofReal (T ^ δ)) ^ r = scale K T 0 (δ * r) := by
    rw [scale, Real.rpow_zero, one_mul, Real.rpow_mul hT0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hT0.le _) hr0]
  have h2 : scale K T 0 (δ * r) * E.law {x | ENNReal.ofReal (T ^ δ) < Y x} ≤
      scale K T (b + max (s.cH (a * r)) 0) b := by
    rw [← h1]
    refine le_trans ?_ (moment_le hE hK hT ha hA hr)
    refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _)
      (mul_meas_ge_le_lintegral (hYm.pow_const r) (ENNReal.ofReal (T ^ δ) ^ r))
    exact ENNReal.rpow_le_rpow (le_of_lt hx) hr0
  have h3 := mul_le_mul_right h2 (scale K T 0 (-(δ * r)))
  rw [← mul_assoc, scale_mul hK hT, scale_mul hK hT] at h3
  have h4 : scale K T (0 + 0) (-(δ * r) + δ * r) = 1 := by simp [scale]
  rw [h4, one_mul, zero_add] at h3
  exact h3.trans (scale_mono hK hT le_rfl (by linarith))

/-- Hölder with the exponents `p₀`, `ρ`, `ρ`. -/
private theorem setLintegral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : Ω → ℝ≥0∞} (hY : Measurable Y) (hZ : Measurable Z) {G : Set Ω} (hG : MeasurableSet G)
    {p₀ p : ℝ} (hp : p₀.HolderConjugate p) :
    ∫⁻ x in G, Y x * Z x ∂μ ≤
      lqNorm p₀ Z μ * (∫⁻ x, Y x ^ (p * 2) ∂μ) ^ (1 / (p * 2)) * μ G ^ (1 / (p * 2)) := by
  have hp0 : 0 < p := hp.symm.pos
  have h1 : ∫⁻ x in G, Y x * Z x ∂μ = ∫⁻ x, (Z * G.indicator Y) x ∂μ := by
    rw [← lintegral_indicator hG]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ G <;> simp [hx, mul_comm]
  have h2 : ∫⁻ x, G.indicator Y x ^ p ∂μ ≤
      (∫⁻ x, Y x ^ (p * 2) ∂μ) ^ (1 / 2 : ℝ) * μ G ^ (1 / 2 : ℝ) := by
    have h3 : (fun x => G.indicator Y x ^ p) =
        (fun x => Y x ^ p) * G.indicator fun _ => (1 : ℝ≥0∞) := by
      funext x
      by_cases hx : x ∈ G <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
    rw [h3]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hY.pow_const p).aemeasurable (aemeasurable_const.indicator hG)).trans (le_of_eq ?_)
    congr 2
    · exact lintegral_congr fun x => (ENNReal.rpow_mul _ _ _).symm
    · rw [← lintegral_indicator_one hG]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ G <;> simp [hx]
  rw [h1, mul_assoc]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp hZ.aemeasurable
    (hY.indicator hG).aemeasurable).trans (mul_le_mul_right ?_ _)
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans (le_of_eq ?_)
  have h4 : (1 / 2 : ℝ) * (1 / p) = 1 / (p * 2) := by ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, h4]

end

end WalkW7

open WalkW7 in
theorem LossMoments.proof : LossMoments.Stmt := by
  intro d s a b p₀ q δ _hd ha hb hp₀ hq hδ
  set p := p₀.conjExponent with hpdef
  have hp : p₀.HolderConjugate p := Real.HolderConjugate.conjExponent hp₀
  set ρ := p * 2 with hρdef
  have hρ : 1 ≤ ρ := by have := hp.symm.lt; linarith
  set r := max q (b / δ) with hrdef
  set rt := max 1 ((q + b) / δ) with hrtdef
  set r₁ := max 1 ((ρ * (q + 2 * b) + b) / δ) with hr₁def
  set C : ℝ → ℝ := fun t => max (s.cH (a * t)) 0 with hCdef
  have hC : ∀ t, 0 ≤ C t := fun t => le_max_right _ _
  refine ⟨3 * b + C r + C rt + C ρ + C r₁, ρ * (q + 2 * b), ?_⟩
  intro n S _ _ E K U hK _hU hE T A hT hA Y
  have := hE.isProbabilityMeasure
  have hr : 1 ≤ r := le_max_of_le_left hq
  have hrt : 1 ≤ rt := le_max_left _ _
  have hr₁ : 1 ≤ r₁ := le_max_left _ _
  have hb0 : 0 ≤ b := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hYm : Measurable Y := measurable_sup_weights hE A a
  have htail : ∀ (q' r' : ℝ), 1 ≤ r' → (q' + b) / δ ≤ r' →
      E.law {x | ENNReal.ofReal (T ^ δ) < Y x} ≤ scale K T (b + C r') (-q') := by
    intro q' r' h1 h2
    refine tail_le hE hK hT ha hA h1 ?_
    have := (div_le_iff₀ hδ).1 h2
    linarith
  have hcr := hC r
  have hcrt := hC rt
  have hcρ := hC ρ
  have hcr₁ := hC r₁
  refine ⟨?_, ?_, ?_⟩
  · -- the moments
    have hqr : q ≤ r := le_max_left _ _
    have hbr : b / r ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ).1 (le_max_right q (b / δ))
      linarith
    have h1 : lqNorm q Y E.law ≤ lqNorm r Y E.law :=
      eLpNorm'_le_eLpNorm'_of_exponent_le (f := Y) (by linarith : (0 : ℝ) < q) hqr E.law
        hYm.aestronglyMeasurable
    refine h1.trans ((lqNorm_le hE hK hT ha hA hr).trans (scale_mono hK hT ?_ hbr))
    refine (div_le_self (by have := hC r; positivity) hr).trans ?_
    change b + C r ≤ _
    linarith
  · exact (htail q rt hrt (le_max_right _ _)).trans (scale_mono hK hT (by linarith) le_rfl)
  intro Z M hZm hZ
  -- the bound for the integral over a set in terms of its measure
  have hmain : ∀ G : Set (Sample d S), MeasurableSet G →
      ∫⁻ x in G, Y x * Z x ∂E.law ≤
        M * scale K T (2 * b + C ρ) (2 * b) * E.law G ^ (1 / ρ) := by
    intro G hG
    have h1 := setLintegral_mul_le (μ := E.law) hYm hZm hG hp
    refine h1.trans (mul_le_mul_left ?_ _)
    have h2 : lqNorm p₀ Z E.law ≤ scale K T b b * M := by
      refine hZ.trans (le_of_eq ?_)
      rw [scale, Real.mul_rpow (by linarith) (by linarith)]
    have h3 : (∫⁻ x, Y x ^ (p * 2) ∂E.law) ^ (1 / (p * 2)) ≤ scale K T (b + C ρ) b := by
      refine (lqNorm_le hE hK hT ha hA hρ).trans (scale_mono hK hT ?_ ?_)
      · exact div_le_self (by have := hC ρ; positivity) hρ
      · exact div_le_self hb0 hρ
    refine (mul_le_mul' h2 h3).trans (le_of_eq ?_)
    rw [mul_comm (scale K T b b), mul_assoc, scale_mul hK hT]
    ring_nf
  have hpow : ∀ (G : Set (Sample d S)) (x y y' : ℝ), 0 ≤ x → E.law G ≤ scale K T x (-y) →
      y' * ρ ≤ y → E.law G ^ (1 / ρ) ≤ scale K T x (-y') := by
    intro G x y y' hx hG hy
    refine (ENNReal.rpow_le_rpow hG (by positivity)).trans ?_
    rw [scale_rpow hK hT _ _ (by positivity : (0 : ℝ) ≤ 1 / ρ)]
    refine scale_mono hK hT ?_ ?_
    · rw [mul_one_div]; exact div_le_self hx hρ
    · rw [mul_one_div, neg_div, neg_le_neg_iff, le_div_iff₀ hρ0]
      exact hy
  constructor
  · set G := {x | ENNReal.ofReal (T ^ δ) < Y x} with hGdef
    have hG : MeasurableSet G := measurableSet_lt measurable_const hYm
    have h1 : ∫⁻ x in G, Y x * Z x ∂E.law ≤
        M * scale K T (3 * b + C ρ + C r₁) (-q) := by
      refine (hmain G hG).trans ?_
      have h2 : E.law G ^ (1 / ρ) ≤ scale K T (b + C r₁) (-(q + 2 * b)) :=
        hpow G _ _ _ (by positivity) (htail (ρ * (q + 2 * b)) r₁ hr₁ (le_max_right _ _))
          (le_of_eq (mul_comm _ _))
      refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
      rw [mul_assoc, scale_mul hK hT]
      ring_nf
    have h3 : ∫⁻ x in Gᶜ, Y x * Z x ∂E.law ≤ scale K T 0 δ * ∫⁻ x, Z x ∂E.law := by
      refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral Gᶜ Z) _)
      rw [← lintegral_const_mul _ hZm]
      refine setLIntegral_mono (hZm.const_mul _) fun x hx => mul_le_mul_left ?_ _
      rw [scale, Real.rpow_zero, one_mul]
      exact not_lt.1 hx
    rw [← lintegral_add_compl _ hG, add_comm (∫⁻ x in G, _ ∂_), mul_add]
    refine add_le_add (h3.trans (mul_le_mul_left ?_ _)) (h1.trans ?_)
    · exact scale_mono hK hT (by linarith) le_rfl
    · have h4 : lossFactor K T (3 * b + C r + C rt + C ρ + C r₁) δ =
          scale K T (3 * b + C r + C rt + C ρ + C r₁) δ := rfl
      have h5 : ENNReal.ofReal (T ^ (-q)) = scale K T 0 (-q) := by
        rw [scale, Real.rpow_zero, one_mul]
      rw [h4, h5, ← mul_assoc, scale_mul hK hT, mul_comm M]
      exact mul_le_mul_left (scale_mono hK hT (by linarith) (by linarith)) _
  · intro G hG hGle
    refine (hmain G hG).trans ?_
    have h2 : E.law G ^ (1 / ρ) ≤ scale K T b (-(q + 2 * b)) :=
      hpow G _ _ _ hb0 hGle (le_of_eq (mul_comm _ _))
    refine (mul_le_mul_right h2 _).trans ?_
    rw [mul_assoc, scale_mul hK hT, mul_comm M]
    refine mul_le_mul_left (scale_mono hK hT ?_ (le_of_eq (by ring))) _
    linarith

end HDHC
