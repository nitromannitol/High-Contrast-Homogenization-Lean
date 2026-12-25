module

public import HDHC.Proofs.Compact.CellSamples.Sample
public import HDHC.Proofs.Compact.FieldBounds.Environment

/-!
# Convolutions and cell samples, for a walk environment

For a general `WalkEnv` with mean matrices `T`, `K`, the decay `DEC` and a minimizing pair. The load
is arbitrary; the right side carries `meanForm T K b / √U`. A power of the weight of any cell is
inserted, as `FieldMeans.Stmt` needs. `CellSamples.Stmt` is the case of a level and the power zero.

The error on one sample is a mean of the bounds of `WalkEnv.exists_cellMajorant` over the cells
near the ellipsoid. The weight, which may sit at a far cell, is inserted by Hölder's inequality
between the second moment and the moment of higher order of these bounds.

Main result: `WalkEnv.cellSamples`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CellSampling

/-- A weight with all moments is inserted into the integral of a function with a moment of an
order `q > 1`, at the price of a small power of that moment. -/
theorem lintegral_weight_le_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y w : Ω → ℝ≥0∞} (hY : AEMeasurable Y μ) (hw : AEMeasurable w μ) {q θ p' A B W : ℝ}
    (hq : 1 < q) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp' : p' = q / (q - θ * (q - 1)) / (q / (q - θ * (q - 1)) - 1))
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hW1 : 1 ≤ W)
    (hA : ∫⁻ x, Y x ∂μ ≤ ENNReal.ofReal A) (hB : lqNorm q Y μ ≤ ENNReal.ofReal B)
    (hW : ∫⁻ x, w x ^ p' ∂μ ≤ ENNReal.ofReal W) :
    ∫⁻ x, w x * Y x ∂μ ≤ ENNReal.ofReal (W * (A ^ (1 - θ) * B ^ θ)) := by
  set D := q - θ * (q - 1) with hD
  have hq1 : 0 < q - 1 := by linarith
  have hD1 : 1 < D := by
    have : θ * (q - 1) < 1 * (q - 1) := mul_lt_mul_of_pos_right hθ1 hq1
    rw [hD]; linarith
  have hDq : D < q := by
    have : 0 < θ * (q - 1) := mul_pos hθ0 hq1
    rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  set p := q / D with hp
  have hp1 : 1 < p := (one_lt_div hD0).2 hDq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hconj : p'.HolderConjugate p := by
    rw [hp']
    exact (Real.HolderConjugate.conjExponent hp1).symm
  have hp'1 : 1 ≤ p' := hconj.lt.le
  set α := (1 - θ) * p with hα
  set β := θ * p / q with hβ
  have hα0 : 0 ≤ α := mul_nonneg (by linarith) hp0.le
  have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg hθ0.le hp0.le) hq0.le
  have hαβ : α + β = 1 := by
    have : α + β = p * D / q := by
      rw [hα, hβ, hD]; field_simp; ring
    rw [this, hp, div_mul_cancel₀ _ hD0.ne', div_self hq0.ne']
  have hαp : α + q * β = p := by
    rw [hα, hβ, mul_div_cancel₀ _ hq0.ne']; ring
  have hYp : ∫⁻ x, Y x ^ p ∂μ ≤ (∫⁻ x, Y x ∂μ) ^ α * (∫⁻ x, Y x ^ q ∂μ) ^ β := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_))
      (ENNReal.lintegral_mul_norm_pow_le hY (hY.pow_const q) hα0 hβ0 hαβ)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hα0 (mul_nonneg hq0.le hβ0), hαp]
  have hN : (∫⁻ x, Y x ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (A ^ (1 - θ) * B ^ θ) := by
    refine (ENNReal.rpow_le_rpow hYp (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ENNReal.ofReal_mul (Real.rpow_nonneg hA0 _),
      ← ENNReal.ofReal_rpow_of_nonneg hA0 (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg hB0 hθ0.le]
    have e1 : α * (1 / p) = 1 - θ := by
      rw [hα]; field_simp
    have e2 : β * (1 / p) = 1 / q * θ := by
      rw [hβ]; field_simp
    rw [e1, e2, ENNReal.rpow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hA (by linarith)) (ENNReal.rpow_le_rpow hB hθ0.le)
  have hM : (∫⁻ x, w x ^ p' ∂μ) ^ (1 / p') ≤ ENNReal.ofReal W := by
    refine (ENNReal.rpow_le_rpow hW (by positivity)).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hW1)
      (show 1 / p' ≤ 1 from (div_le_one (by linarith)).2 hp'1)).trans_eq (ENNReal.rpow_one _)
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hw hY).trans ?_
  rw [ENNReal.ofReal_mul (zero_le_one.trans hW1)]
  exact mul_le_mul' hM hN

/-- The exponents of the two bounds combine to one loss. -/
theorem interpolate_arith {β U g δ C θ : ℝ} (hβ : 1 ≤ β) (hU : 1 ≤ U) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : C * θ ≤ δ / 2) :
    (β ^ C * U ^ (δ / 2) * (U * g)) ^ (1 - θ) * ((β * U) ^ C * g) ^ θ ≤
      β ^ (2 * C) * U ^ δ * (U * g) := by
  have hβ0 : 0 < β := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : 1 - θ + θ ≠ 0 := by rw [sub_add_cancel]; exact one_ne_zero
  set X := β ^ C * U ^ (δ / 2) * U with hX
  set Y := (β * U) ^ C with hY
  have hX1 : 1 ≤ X := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hβ hC) (Real.one_le_rpow hU ?_)) hU
    exact (mul_nonneg hC hθ0).trans hθ
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (mul_nonneg hβ0.le hU0.le) _
  have e : β ^ C * U ^ (δ / 2) * (U * g) = X * g := by rw [hX]; ring
  have hg' : g ^ (1 - θ) * g ^ θ = g := by
    rw [← Real.rpow_add' hg h1, sub_add_cancel, Real.rpow_one]
  have hXθ : X ^ (1 - θ) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq (Real.rpow_one _)
  have hYθ : Y ^ θ ≤ β ^ C * U ^ (δ / 2) := by
    rw [hY, ← Real.rpow_mul (mul_nonneg hβ0.le hU0.le), Real.mul_rpow hβ0.le hU0.le]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hβ ?_)
      (Real.rpow_le_rpow_of_exponent_le hU hθ) (Real.rpow_nonneg hU0.le _)
      (Real.rpow_nonneg hβ0.le _)
    exact mul_le_of_le_one_right hC hθ1
  calc (β ^ C * U ^ (δ / 2) * (U * g)) ^ (1 - θ) * (Y * g) ^ θ
      = X ^ (1 - θ) * Y ^ θ * (g ^ (1 - θ) * g ^ θ) := by
        rw [e, Real.mul_rpow hX0 hg, Real.mul_rpow hY0 hg]; ring
    _ ≤ X * (β ^ C * U ^ (δ / 2)) * g := by
        rw [hg']
        exact mul_le_mul_of_nonneg_right (mul_le_mul hXθ hYθ (Real.rpow_nonneg hY0 _) hX0) hg
    _ = β ^ (2 * C) * U ^ δ * (U * g) := by
        have h2 : β ^ (2 * C) = β ^ C * β ^ C := by rw [two_mul, Real.rpow_add hβ0]
        have h3 : U ^ δ = U ^ (δ / 2) * U ^ (δ / 2) := by rw [← Real.rpow_add hU0, add_halves]
        rw [hX, h2, h3]; ring

end HDHC.CellSampling

namespace HDHC

open CellSampling FieldInterp PairBounds

/-- **C5**, (7.7), for a walk environment: a mean of `F` or `J` over an ellipsoid of shortest
radius `l ≥ 1` is the sum of the cell moments with the kernel at the centers of the cells, up to an
error whose second moment is `≲ U 𝒢 / l²`, also with a power of the weight of any cell. -/
theorem WalkEnv.cellSamples (d : ℕ) (s : WalkConst) (a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ)
    (hd : 1 ≤ d) (ha : 0 < a) (hδ₁ : 0 < δ₁) :
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ r δ : ℝ, 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U T₀ : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ T Km, E.IsMeanMatrix U T Km → HasDecay E K U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (L : Mat d) (l : ℝ) (χ : Vec d → ℝ) (y : Vec d), L.PosDef → 1 ≤ l → HasRadiusGE L l →
        IsKernel 2 χ → ∀ z' : Fin d → ℤ,
        let ψ : (Fin d → ℤ) → ℝ := fun z => L.det⁻¹ * χ (L⁻¹ *ᵥ (y - intVec z))
        ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) *
            (ENNReal.ofReal (vecNormSq (kernelMean χ L (gradField b.1 (u₁ x + u₂ x)) y -
                ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1))) +
              ENNReal.ofReal (vecNormSq (kernelMean χ L
                  (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y -
                ∑' z, ψ z • (cellMoment (E.pairCurrent U u₁ u₂ x z) - b.2)))) ∂E.law ≤
          lossFactor K U C δ *
            ENNReal.ofReal (U * (meanForm T Km b.1 b.2 / √U) / l ^ 2) := by
  intro ρ hρ r δ hr hδ
  obtain ⟨p₁, hp₁, H⟩ := WalkEnv.exists_cellMajorant d s a C₀ δ₁ cw hd ha hδ₁
  obtain ⟨CY, hCY, H⟩ := H ρ hρ 0 0 0 (δ / 2) le_rfl (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = p₁ / 2 := ⟨_, rfl⟩
  have hq1 : 1 < q := by rw [hq]; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (1 / 2) (δ / 2 / (CY + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]; exact lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hθ1 : θ < 1 := by
    rw [hθ]; exact (min_le_left _ _).trans_lt (by norm_num)
  have hθC : CY * θ ≤ δ / 2 := by
    have h1 : θ ≤ δ / 2 / (CY + 1) := hθ ▸ min_le_right _ _
    have h2 := (le_div_iff₀ (show (0 : ℝ) < CY + 1 by linarith)).1 h1
    nlinarith
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ,
      p' = q / (q - θ * (q - 1)) / (q / (q - θ * (q - 1)) - 1) := ⟨_, rfl⟩
  obtain ⟨CW, hCW⟩ : ∃ CW, CW = max (s.cH (max (r * p') 1)) 0 := ⟨_, rfl⟩
  have hCW0 : 0 ≤ CW := hCW ▸ le_max_right _ _
  have hD1 : 1 < q - θ * (q - 1) := by
    have : θ * (q - 1) < 1 * (q - 1) := mul_lt_mul_of_pos_right hθ1 (by linarith)
    linarith
  have hp'0 : 0 < p' := by
    have h1 : 1 < q / (q - θ * (q - 1)) := by
      refine (one_lt_div (by linarith)).2 ?_
      have : 0 < θ * (q - 1) := mul_pos hθ0 (by linarith)
      linarith
    rw [hp']; exact div_pos (by linarith) (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 * (1 + 3 * d)) ^ d := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hKs : 0 < sampleConst d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    unfold sampleConst compConst
    positivity
  obtain ⟨cA, hcA, hA⟩ := exists_le_rpow (sampleConst d * N)
  refine ⟨cA + CW + 2 * CY, by linarith, ?_⟩
  intro n S _ _ E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu L l χ y hL hl hrad hχ z' ψ
  have hP := hE.isProbabilityMeasure
  obtain ⟨g, hg⟩ : ∃ g, g = meanForm T Km b.1 b.2 / √U := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : 0 ≤ g := hg ▸ div_nonneg (meanForm_nonneg' hM _ _) (Real.sqrt_nonneg _)
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hKU : (0 : ℝ) ≤ 2 * K * U := mul_nonneg h2K0.le hU0
  have hβ0 : ∀ x : ℝ, 0 ≤ (2 * K) ^ x := fun x => Real.rpow_nonneg h2K0.le x
  have hmem : ∀ z : Fin d → ℤ, z ∈ latticeBox 0 z := fun z => by
    simp [latticeBox]
  have hmaj := fun z : Fin d → ℤ => H n S E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu z z (hmem z)
  choose Y hYm hYle hY1 hY2 using hmaj
  -- the weight
  obtain ⟨w, hw⟩ : ∃ w : Sample d S → ℝ≥0∞, w = fun x =>
      ENNReal.ofReal (E.weight (x z') ^ r) := ⟨_, rfl⟩
  have hwm : Measurable w := by
    rw [hw]
    exact ((hE.measurable_weight.comp (measurable_pi_apply z')).pow_const r).ennreal_ofReal
  have hwW : ∫⁻ x, w x ^ p' ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ CW) := by
    refine le_trans (lintegral_mono_ae ?_)
      ((lintegral_weight_rpow_le hE z' (le_max_right (r * p') 1)).trans
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h2K1
          (hCW ▸ le_max_left _ _))))
    filter_upwards [ae_one_le_weight hE] with x hx
    have h1 : 1 ≤ E.weight (x z') := hx z'
    simp only [hw]
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans h1) hr, ← ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 h1) (le_max_left _ _)
  -- one cell
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = (2 * K) ^ CW * ((2 * K) ^ (2 * CY) * U ^ δ * (U * g)) :=
    ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    exact mul_nonneg (hβ0 _) (mul_nonneg (mul_nonneg (hβ0 _) (Real.rpow_nonneg hU0 _))
      (mul_nonneg hU0 hg0))
  have hcell : ∀ z, ∫⁻ x, w x * Y z x ∂E.law ≤ ENNReal.ofReal Bd := by
    intro z
    have hA1 : ∫⁻ x, Y z x ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ CY * U ^ (δ / 2) * (U * g)) := by
      have h := hY1 z
      simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul, ← hg] at h
      rwa [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hβ0 _) (Real.rpow_nonneg hU0 _))] at h
    have hB1 : lqNorm q (Y z) E.law ≤ ENNReal.ofReal ((2 * K * U) ^ CY * g) := by
      have h := hY2 z
      rw [← hg, ← hq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hKU _)] at h
      exact h
    have hA0 : 0 ≤ (2 * K) ^ CY * U ^ (δ / 2) * (U * g) :=
      mul_nonneg (mul_nonneg (hβ0 _) (Real.rpow_nonneg hU0 _)) (mul_nonneg hU0 hg0)
    have hB0 : 0 ≤ (2 * K * U) ^ CY * g := mul_nonneg (Real.rpow_nonneg hKU _) hg0
    refine (lintegral_weight_le_of_moments (hYm z).aemeasurable hwm.aemeasurable hq1 hθ0 hθ1 hp'
      hA0 hB0 (Real.one_le_rpow h2K1 hCW0) hA1 hB1 hwW).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hBd]
    exact mul_le_mul_of_nonneg_left
      (interpolate_arith h2K1 hU hg0 hCY hθ0.le hθ1.le hθC) (hβ0 _)
  -- one sample
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = sampleConst d / (l ^ 2 * L.det) := ⟨_, rfl⟩
  have hdet := hL.det_pos
  have hl0 : 0 < l := by linarith
  have hκ0 : 0 < κ := hκ ▸ div_pos hKs (mul_pos (pow_pos hl0 2) hdet)
  have hae : ∀ᵐ x ∂E.law, (∀ z, cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z)
      (Fin.elim0 : Fin 0 → Fin d) z ≤ Y z x) ∧ ∀ z, IsZeroTotal (E.pairCurrent U u₁ u₂ x z) := by
    refine (ae_all_iff.2 fun z => hYle z Fin.elim0).and ?_
    filter_upwards [WalkW10.ae_regular hE] with x hx z
    have h1 := sum_mulVec_eq_zero (hx z).1 (cellVolt (u₁ x) z)
    have h2 := sum_mulVec_eq_zero (hx z).1.transpose (cellVolt (u₂ x) z)
    simp only [IsZeroTotal, WalkEnv.pairCurrent, WalkEnv.physCurrent, WalkEnv.transpose,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change √U * ∑ i, (E.field x z *ᵥ cellVolt (u₁ x) z) i -
      √U * ∑ i, ((E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) i = 0
    rw [h1, h2, mul_zero, sub_zero]
  have hpt : ∀ᵐ x ∂E.law,
      ENNReal.ofReal (vecNormSq (kernelMean χ L (gradField b.1 (u₁ x + u₂ x)) y -
          ∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1))) +
        ENNReal.ofReal (vecNormSq (kernelMean χ L (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y -
          ∑' z, ψ z • (cellMoment (E.pairCurrent U u₁ u₂ x z) - b.2))) ≤
      ENNReal.ofReal κ * ∑ z ∈ coverCells L y, Y z x := by
    filter_upwards [hae] with x hx
    by_cases htop : ∃ z ∈ coverCells L y, Y z x = ∞
    · obtain ⟨z, hz, h⟩ := htop
      rw [ENNReal.sum_eq_top.2 ⟨z, hz, h⟩, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ0).ne']
      exact le_top
    have hfin : ∀ z ∈ coverCells L y, Y z x ≠ ∞ := fun z hz h => htop ⟨z, hz, h⟩
    have hle : ∀ z ∈ coverCells L y, ∀ t : ℝ, ENNReal.ofReal t ≤ Y z x → t ≤ (Y z x).toReal :=
      fun z hz t h => (ENNReal.ofReal_le_iff_le_toReal (hfin z hz)).1 h
    have h := sample_error_le hχ hL hl hrad y hρ b.1 b.2 (u₁ x + u₂ x)
      (E.pairCurrent U u₁ u₂ x) hx.2 (fun z => (Y z x).toReal) (fun _ => ENNReal.toReal_nonneg)
      (fun z hz => by
        have h1 : ∀ᵐ v ∂volume.restrict {v : Vec d | v - intVec z ∈ closedCell d},
            ENNReal.ofReal (vecNormSq (gradField b.1 (u₁ x + u₂ x) v)) ≤ Y z x := by
          filter_upwards [ENNReal.ae_le_essSup fun v =>
            ENNReal.ofReal (vecNormSq (gradField b.1 (u₁ x + u₂ x) v))] with v hv
          exact hv.trans (le_trans (le_trans le_self_add le_self_add) (hx.1 z))
        have h2 := ae_restrict_of_ae_restrict_of_subset
          (s := openCell z) (fun v hv => sub_mem_closedCell_of_mem_openCell hv) h1
        exact h2.mono fun v hv => hle z hz _ hv)
      (fun z hz => hle z hz _ (le_trans (le_trans le_add_self le_self_add) (hx.1 z)))
      (fun z hz v => by
        refine hle z hz _ (le_trans (le_trans ?_ le_add_self) (hx.1 z))
        refine le_trans (le_of_eq ?_) (le_iSup _ v)
        simp [coordDeriv])
    rw [← ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _)]
    rw [← ENNReal.toReal_sum hfin, ← hκ] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul hκ0.le, ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 hfin)]
  -- the sum over the cells
  have hmain : ∫⁻ x, w x * (ENNReal.ofReal κ * ∑ z ∈ coverCells L y, Y z x) ∂E.law ≤
      ENNReal.ofReal (κ * ((coverCells L y).card * Bd)) := by
    have e : ∀ x, w x * (ENNReal.ofReal κ * ∑ z ∈ coverCells L y, Y z x) =
        ENNReal.ofReal κ * ∑ z ∈ coverCells L y, w x * Y z x := fun x => by
      rw [mul_left_comm, Finset.mul_sum]
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' (f := fun z x => w x * Y z x) _
        fun z _ => (hwm.mul (hYm z)).aemeasurable,
      ENNReal.ofReal_mul hκ0.le, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine mul_le_mul' le_rfl ((Finset.sum_le_sum fun z _ => hcell z).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans (lintegral_mono_ae (hpt.mono fun x hx => ?_)) (hmain.trans ?_)
  · rw [hw]; exact mul_le_mul' le_rfl hx
  rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hβ0 _) (Real.rpow_nonneg hU0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((coverCells L y).card : ℝ) ≤ N * L.det := hN ▸ card_coverCells_le hL hl hrad y
  have h1 : κ * ((coverCells L y).card * Bd) ≤ sampleConst d * N * Bd / l ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hBd0) hκ0.le).trans_eq ?_
    rw [hκ]
    field_simp
  refine h1.trans ?_
  have h2 : sampleConst d * N * Bd ≤ (2 * K) ^ (cA + CW + 2 * CY) * U ^ δ * (U * g) := by
    refine (mul_le_mul_of_nonneg_right (hA _ h2K) hBd0).trans_eq ?_
    rw [hBd, Real.rpow_add h2K0, Real.rpow_add h2K0]
    ring
  refine (div_le_div_of_nonneg_right h2 (sq_nonneg l)).trans_eq ?_
  ring

end HDHC
