module

public import HDHC.Statements.ThreeStart.StartVoltage
public import HDHC.Statements.Walk.StationaryCancellation
public import HDHC.Defs.Network.CellFacts
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The energy of a cell of a solution, with weights, in `L^p`, `p > 1`

Helper for `SeparateMoments.Stmt`: the bound of T3.1 for the moment `1 + δ₁` of the cell energy,
carried to any solution of slope `p` by `StationaryCancellation`, with a power of the weight
inserted by Hölder.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.T4

/-- The energy of a network depends on the differences of the voltage only. -/
theorem energy_congr_of_sub {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (h : IsNetwork Λ)
    {f g : X → ℝ} (hfg : ∀ a b, f a - f b = g a - g b) : energy Λ f = energy Λ g := by
  rw [h.energy_eq, h.energy_eq]
  simp only [hfg]

/-- `U H_z^κ E_{C_z}(u) + |p|²`: every quantity of one cell that is used is at most a constant
times this. -/
noncomputable def cellSize {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S)
    (U κ : ℝ) (p : Vec d) (u : Sample d S → Contact d n → ℝ) (x : Sample d S)
    (z : Fin d → ℤ) : ℝ :=
  U * E.weights x z ^ κ * cellE (E.field x) z (u x) + vecNormSq p

/-- Hölder for a weighted energy with a moment of order `1 + δ₁`. -/
private theorem lintegral_weighted_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H G : Ω → ℝ≥0∞} (hH : AEMeasurable H μ) (hG : AEMeasurable G μ) {p₁ r q : ℝ}
    (hrq : r.HolderConjugate q) (hp : 0 ≤ p₁) :
    ∫⁻ x, (H x * G x) ^ p₁ ∂μ ≤
      (∫⁻ x, G x ^ (p₁ * r) ∂μ) ^ (1 / r) * (∫⁻ x, H x ^ (p₁ * q) ∂μ) ^ (1 / q) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hrq (hG.pow_const p₁) (hH.pow_const p₁)
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at h
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, mul_comm]

/-- The quantity `cellSize` has a norm of order `p₁ > 1` that is at most `(2KU)^c 𝒟(u)`; and `𝒟(u)`
is finite. -/
theorem eLpNorm_cellSize_le (hV : StartVoltage.Stmt) (hC : StationaryCancellation.Stmt) :
    ∃ p₁ : ℝ, 1 < p₁ ∧ ∀ (s : WalkConst) (κ : ℝ), 1 ≤ κ → ∃ c : ℝ, 0 ≤ c ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S)
        (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
        ∀ p u, E.IsSolution U p u →
          eLpNorm (fun x => cellSize E U κ p u x 0) (ENNReal.ofReal p₁) E.law ≤
              ENNReal.ofReal ((2 * K * U) ^ c) * E.meanEnergy u ∧
            E.meanEnergy u < ∞ := by
  obtain ⟨σ, δ₁, -, -, hδ, -, hV⟩ := hV (1 / 4) (by norm_num) (by norm_num)
  set p₁ : ℝ := 1 + δ₁ / 2 with hp₁
  have hp1 : 1 < p₁ := by linarith
  have hp0 : 0 < p₁ := zero_lt_one.trans hp1
  set r : ℝ := (1 + δ₁) / p₁ with hr
  have hr1 : 1 < r := by
    rw [hr, one_lt_div hp0]
    linarith
  set q : ℝ := r.conjExponent with hq
  have hrq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr1
  have hq0 : 0 < q := hrq.symm.pos
  have hpr : p₁ * r = 1 + δ₁ := by
    rw [hr]
    field_simp
  refine ⟨p₁, hp1, fun s κ hκ => ?_⟩
  obtain ⟨cv, ks, hV⟩ := hV s
  obtain ⟨cw, c₄, hV⟩ := hV (max ks 0) (le_max_left _ _)
  set cm : ℝ := s.cH (κ * (p₁ * q)) with hcm
  set c₁ : ℝ := max c₄ 0 * (1 / r) * (1 / p₁) + max cm 0 * (1 / q) * (1 / p₁) with hc₁
  have hc₁0 : 0 ≤ c₁ := by
    have := hrq.pos
    positivity
  refine ⟨max c₁ (max cv 0) + 2, by positivity, ?_⟩
  intro n S _ _ E K U hK hU hE hAd p u hu
  have hprob := hE.isProbabilityMeasure
  obtain ⟨u', hu'⟩ := hV n S E K U hK hU hE hAd p
  set B : ℝ := 2 * K * U with hB
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hB2 : 2 ≤ B := by
    have : 1 ≤ K * U := one_le_mul_of_one_le_of_one_le hK hU
    rw [hB, mul_assoc]
    linarith
  have hB1 : 1 ≤ B := one_le_two.trans hB2
  have h2KB : 2 * K ≤ B := le_mul_of_one_le_right (by positivity) hU
  have hUB : U ≤ B := by
    rw [hB]
    exact le_mul_of_one_le_left hU0.le (by linarith)
  -- the two solutions have the same energies
  have hdiff := (hC 3 s (by norm_num) n S E K U hK hU hE).2 p u u' hu hu'.isSolution
  have henergy : ∀ᵐ x ∂E.law, ∀ z, cellE (E.field x) z (u x) = cellE (E.field x) z (u' x) := by
    filter_upwards [hdiff, hE.isNetworkField] with x h1 h2 z
    exact energy_congr_of_sub (h2.regular z).isNetwork fun a b => h1 _ _
  have hmean : E.meanEnergy u = E.meanEnergy u' :=
    lintegral_congr_ae (henergy.mono fun x hx => by dsimp only; rw [hx 0])
  have hfin : E.meanEnergy u < ∞ := hmean ▸ hu'.energy_lt_top
  refine ⟨?_, hfin⟩
  set e := E.meanEnergy u with he
  set H : Sample 3 S → ℝ≥0∞ := fun x => ENNReal.ofReal (E.weights x 0) ^ κ with hH
  set G : Sample 3 S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x)) with hG
  have hHm : AEMeasurable H E.law :=
    ((hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const κ).aemeasurable
  have hGm : AEMeasurable G E.law := by
    refine (Measurable.ennreal_ofReal ?_).aemeasurable
    simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec, cellVolt, WalkEnv.field]
    refine Finset.measurable_sum _ fun a _ => Measurable.mul (hu.measurable_volt _) ?_
    refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ (hu.measurable_volt _)
    exact (hE.measurable_map a b).comp (measurable_pi_apply 0)
  -- the weighted energy
  have hHG : (∫⁻ x, (H x * G x) ^ p₁ ∂E.law) ^ (1 / p₁) ≤ ENNReal.ofReal (B ^ c₁) * e := by
    by_cases h0 : e = 0
    · have hG0 : ∀ᵐ x ∂E.law, G x = 0 := by
        have h1 : ∫⁻ x, G x ∂E.law = 0 := h0
        exact (lintegral_eq_zero_iff' hGm).1 h1
      have h2 : ∫⁻ x, (H x * G x) ^ p₁ ∂E.law = 0 := by
        rw [← lintegral_zero (μ := E.law)]
        refine lintegral_congr_ae (hG0.mono fun x hx => ?_)
        simp [hx, ENNReal.zero_rpow_of_pos hp0]
      rw [h2, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
    have htop : e ≠ ∞ := hfin.ne
    set G' : Sample 3 S → ℝ≥0∞ := fun x => G x / e with hG'
    have hG'm : AEMeasurable G' E.law := hGm.div_const e
    have hhigh : ∫⁻ x, G' x ^ (1 + δ₁) ∂E.law ≤ ENNReal.ofReal (B ^ max c₄ 0) := by
      have h1 := hu'.higher (by rwa [← hmean])
      rw [← hmean] at h1
      refine le_trans (le_of_eq (lintegral_congr_ae (henergy.mono fun x hx => ?_)))
        (h1.trans (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_left _ _))))
      simp only [hG', hG, hx 0]
    have hmom : ∫⁻ x, H x ^ (p₁ * q) ∂E.law ≤ ENNReal.ofReal (B ^ max cm 0) := by
      have h1 : 1 ≤ κ * (p₁ * q) := by
        have : 1 ≤ p₁ * q := one_le_mul_of_one_le_of_one_le hp1.le hrq.symm.lt.le
        exact one_le_mul_of_one_le_of_one_le hκ this
      have h2 := hE.moment _ h1
      simp only [hH, ← ENNReal.rpow_mul]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ 0)).trans ?_
      exact Real.rpow_le_rpow (by positivity) h2KB (le_max_right _ _)
    have h1 := lintegral_weighted_le hHm hG'm hrq hp0.le
    rw [hpr] at h1
    have h2 : ∫⁻ x, (H x * G x) ^ p₁ ∂E.law = e ^ p₁ * ∫⁻ x, (H x * G' x) ^ p₁ ∂E.law := by
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le htop)]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hG', mul_left_comm,
        ENNReal.mul_div_cancel h0 htop]
    have hr0 : 0 ≤ 1 / r := by
      have := hrq.pos
      positivity
    have hq1 : 0 ≤ 1 / q := by positivity
    have hp2 : 0 ≤ 1 / p₁ := by positivity
    rw [h2, ENNReal.mul_rpow_of_nonneg _ _ hp2, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
    refine mul_le_mul_left ?_ e
    refine (ENNReal.rpow_le_rpow (h1.trans (mul_le_mul'
      (ENNReal.rpow_le_rpow hhigh hr0) (ENNReal.rpow_le_rpow hmom hq1))) hp2).trans (le_of_eq ?_)
    have hB0 : 0 < B := zero_lt_one.trans_le hB1
    have hpow : ∀ a b : ℝ, 0 ≤ b → ENNReal.ofReal (B ^ a) ^ b = ENNReal.ofReal (B ^ (a * b)) :=
      fun a b hb => by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB0.le _) hb, ← Real.rpow_mul hB0.le]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp2, hpow _ _ hr0, hpow _ _ hq1, hpow _ _ hp2,
      hpow _ _ hp2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB0.le _), ← Real.rpow_add hB0, hc₁]
  -- the slope
  have hslope : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal (B ^ (max cv 0 + 1)) * e := by
    refine hu'.slope_le.trans ?_
    rw [← hmean]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) e
    rw [Real.rpow_add (zero_lt_one.trans_le hB1), Real.rpow_one]
    refine mul_le_mul ?_ hUB hU0.le (Real.rpow_nonneg (zero_le_one.trans hB1) _)
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ 0)).trans ?_
    exact Real.rpow_le_rpow (by positivity) h2KB (le_max_right _ _)
  -- the sum
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₁ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hnn : ∀ᵐ x ∂E.law, 0 ≤ U * E.weights x 0 ^ κ * cellE (E.field x) 0 (u x) := by
    filter_upwards [hE.isNetworkField] with x hx
    have h1 : 0 ≤ E.weights x 0 := zero_le_one.trans (hx.one_le_H 0)
    exact mul_nonneg (mul_nonneg hU0.le (Real.rpow_nonneg h1 _))
      ((hx.regular 0).isNetwork.energy_nonneg _)
  set Y : Sample 3 S → ℝ := fun x => U * E.weights x 0 ^ κ * cellE (E.field x) 0 (u x) with hY
  have hYm : AEStronglyMeasurable Y E.law := by
    refine AEMeasurable.aestronglyMeasurable ?_
    refine AEMeasurable.mul (AEMeasurable.const_mul ?_ U) ?_
    · exact ((hE.measurable_weight.comp (measurable_pi_apply 0)).pow_const κ).aemeasurable
    · refine Measurable.aemeasurable ?_
      simp only [cellE, energy, pairing_eq_dotProduct, dotProduct, mulVec, cellVolt,
        WalkEnv.field]
      refine Finset.measurable_sum _ fun a _ => Measurable.mul (hu.measurable_volt _) ?_
      refine Finset.measurable_sum _ fun b _ => Measurable.mul ?_ (hu.measurable_volt _)
      exact (hE.measurable_map a b).comp (measurable_pi_apply 0)
  have hYnorm : eLpNorm Y (ENNReal.ofReal p₁) E.law ≤ ENNReal.ofReal (B ^ (c₁ + 1)) * e := by
    have h1 : eLpNorm Y (ENNReal.ofReal p₁) E.law =
        ENNReal.ofReal U * (∫⁻ x, (H x * G x) ^ p₁ ∂E.law) ^ (1 / p₁) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hYm, ENNReal.toReal_ofReal hp0.le]
      have h2 : ∫⁻ x, ‖Y x‖ₑ ^ p₁ ∂E.law =
          ENNReal.ofReal U ^ p₁ * ∫⁻ x, (H x * G x) ^ p₁ ∂E.law := by
        rw [← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
        refine lintegral_congr_ae ?_
        filter_upwards [hE.isNetworkField, hnn] with x hx h0
        have h3 : 0 ≤ E.weights x 0 := zero_le_one.trans (hx.one_le_H 0)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, Real.enorm_of_nonneg h0, hH, hG]
        dsimp only
        rw [ENNReal.ofReal_rpow_of_nonneg h3 (zero_le_one.trans hκ), ← mul_assoc,
          ← ENNReal.ofReal_mul hU0.le,
          ← ENNReal.ofReal_mul (mul_nonneg hU0.le (Real.rpow_nonneg h3 _))]
      rw [h2, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rw [h1]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hUB) hHG).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (zero_le_one.trans hB1),
      Real.rpow_add (zero_lt_one.trans_le hB1) c₁ 1, Real.rpow_one, mul_comm (B ^ c₁)]
  have hsum : eLpNorm (fun x => cellSize E U κ p u x 0) (ENNReal.ofReal p₁) E.law ≤
      eLpNorm Y (ENNReal.ofReal p₁) E.law + ENNReal.ofReal (vecNormSq p) := by
    refine (eLpNorm_add_le (f := Y) (g := fun _ => vecNormSq p) hp').trans
      (add_le_add le_rfl ?_)
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hp0).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg]
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have hadd : eLpNorm Y (ENNReal.ofReal p₁) E.law + ENNReal.ofReal (vecNormSq p) ≤
      ENNReal.ofReal (B ^ (c₁ + 1)) * e + ENNReal.ofReal (B ^ (max cv 0 + 1)) * e :=
    add_le_add hYnorm hslope
  refine le_trans hsum (le_trans hadd ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (Real.rpow_nonneg (zero_le_one.trans hB1) _)
    (Real.rpow_nonneg (zero_le_one.trans hB1) _)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) e
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  set m : ℝ := max c₁ (max cv 0) with hm
  have h1 : B ^ (c₁ + 1) ≤ B ^ (m + 1) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (add_le_add (le_max_left _ _) le_rfl)
  have h2 : B ^ (max cv 0 + 1) ≤ B ^ (m + 1) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (add_le_add (le_max_right _ _) le_rfl)
  have h3 : B ^ (m + 2) = B ^ (m + 1) * B := by
    rw [show m + 2 = (m + 1) + 1 by ring, Real.rpow_add hB0, Real.rpow_one]
  have h4 := Real.rpow_pos_of_pos hB0 (m + 1)
  rw [h3]
  nlinarith only [h1, h2, hB2, h4]

end HDHC.T4
