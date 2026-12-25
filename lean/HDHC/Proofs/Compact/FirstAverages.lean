module

public import HDHC.Statements.Compact.FirstAverages
public import HDHC.Statements.Compact.CellSamples
public import HDHC.Proofs.Compact.CellSumVariance
public import HDHC.Proofs.Compact.FirstAverages.Sum

/-!
# Means of the two fields over balls

`FirstAverages.Stmt`, node C7; from `FluxVariance.Stmt` (6.6) through C7g and from
`CellSamples.Stmt` (7.7). The kernel sum has `r = l`, `Θ = 3^d` and `q = 3^d l^{-d}`, and its mean
is zero because the slope of the pair is its load.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC.K7

variable {d : ℕ}

theorem posDef_smul_one {l : ℝ} (hl : 0 < l) : (l • 1 : Mat d).PosDef :=
  Matrix.PosDef.one.smul hl

theorem det_smul_one (l : ℝ) : (l • 1 : Mat d).det = l ^ d := by
  rw [det_smul, det_one, mul_one, Fintype.card_fin]

theorem inv_smul_one_mulVec {l : ℝ} (hl : l ≠ 0) (v : Vec d) :
    (l • 1 : Mat d)⁻¹ *ᵥ v = l⁻¹ • v := by
  have h : (l • 1 : Mat d)⁻¹ = l⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hl, one_smul])
  rw [h, smul_mulVec, one_mulVec]

theorem hasRadiusGE_smul_one (l : ℝ) : HasRadiusGE (l • 1 : Mat d) l := by
  intro w
  rw [smul_mulVec, one_mulVec, vecNormSq_smul']

theorem abs_le_one_of_isKernel {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) (x : Vec d) :
    |χ x| ≤ 1 := by
  have h := hχ.deriv_le 0 (Nat.zero_le m) Fin.elim0 x
  simpa [coordDeriv] using h

theorem vecNormSq_lt_of_isKernel {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) {x : Vec d}
    (hx : χ x ≠ 0) : vecNormSq x < 1 := by
  obtain ⟨w, hw, rfl⟩ := hχ.support (subset_tsupport χ hx)
  rwa [zero_add, one_mulVec]

/-- The weight `ψ_z = l^{-d} χ((y - z) / l)` of the ball of radius `l`: it has `r = l`,
`Σ |ψ| ≤ 3^d` and `Σ ψ² ≤ 3^d l^{-d}`. -/
theorem ballWeight_bounds {χ : Vec d → ℝ} (hχ : IsKernel 2 χ) {l : ℝ} (hl : 1 ≤ l) (y : Vec d)
    (ψ : (Fin d → ℤ) → ℝ)
    (hψ : ∀ z, ψ z = (l • 1 : Mat d).det⁻¹ * χ ((l • 1 : Mat d)⁻¹ *ᵥ (y - intVec z))) :
    ∃ Z : Finset (Fin d → ℤ), (∀ z ∉ Z, ψ z = 0) ∧
      (∀ z, l < eucDist (intVec z) y → ψ z = 0) ∧ ∑' z, |ψ z| ≤ 3 ^ d ∧
        ∑' z, ψ z ^ 2 ≤ 3 ^ d * l ^ (-(d : ℝ)) := by
  have hl0 : 0 < l := by linarith
  have hld : 0 < l ^ d := pow_pos hl0 d
  have hfar : ∀ z, l < eucDist (intVec z) y → ψ z = 0 := by
    intro z hz
    by_contra h
    rw [hψ, inv_smul_one_mulVec hl0.ne'] at h
    have h1 := vecNormSq_lt_of_isKernel hχ (right_ne_zero_of_mul h)
    rw [vecNormSq_smul'] at h1
    have h2 : vecNormSq (y - intVec z) < l ^ 2 := by
      rw [inv_pow, inv_mul_lt_iff₀ (pow_pos hl0 2), mul_one] at h1
      exact h1
    have h3 : vecNormSq (intVec z - y) = vecNormSq (y - intVec z) := by
      rw [show intVec z - y = (-1 : ℝ) • (y - intVec z) by rw [neg_one_smul, neg_sub],
        vecNormSq_smul']
      ring
    have h4 : eucDist (intVec z) y ≤ l := by
      change √(vecNormSq (intVec z - y)) ≤ l
      rw [h3]
      exact (Real.sqrt_le_sqrt h2.le).trans_eq (Real.sqrt_sq hl0.le)
    linarith
  have habs : ∀ z, |ψ z| ≤ (l ^ d)⁻¹ := by
    intro z
    rw [hψ, det_smul_one, abs_mul, abs_of_pos (inv_pos.2 hld)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hld.le) (abs_le_one_of_isKernel hχ _)
  set Z : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc ⌈y i - l⌉ ⌊y i + l⌋ with hZ
  have hψZ : ∀ z ∉ Z, ψ z = 0 := by
    intro z hz
    by_contra hne
    refine hz (Fintype.mem_piFinset.2 fun i => ?_)
    have h1 : eucDist (intVec z) y ≤ l := by
      by_contra h
      exact hne (hfar z (not_le.1 h))
    have h2 : |(intVec z - y) i| ≤ eucDist (intVec z) y := by
      rw [eucDist, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun k => (intVec z - y) k * (intVec z - y) k)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h3 := abs_le.1 (h2.trans h1)
    simp only [Pi.sub_apply, intVec] at h3
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith [h3.1]),
      Int.le_floor.2 (by linarith [h3.2])⟩
  have hcard : (Z.card : ℝ) ≤ (3 * l) ^ d := by
    rw [hZ, Fintype.card_piFinset, Nat.cast_prod]
    have h1 : ∀ i : Fin d, ((Finset.Icc ⌈y i - l⌉ ⌊y i + l⌋).card : ℝ) ≤ 3 * l := by
      intro i
      rw [Int.card_Icc]
      have h2 := Int.floor_le (y i + l)
      have h3 := Int.le_ceil (y i - l)
      have h4 : (((⌊y i + l⌋ + 1 - ⌈y i - l⌉).toNat : ℕ) : ℝ) =
          max ((⌊y i + l⌋ : ℝ) + 1 - ⌈y i - l⌉) 0 := by
        rw [← Int.cast_natCast, Int.toNat_eq_max]
        push_cast
        rfl
      rw [h4]
      exact max_le (by linarith) (by linarith)
    refine (Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => h1 i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨Z, hψZ, hfar, ?_, ?_⟩
  · rw [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, abs_zero]]
    refine (Finset.sum_le_sum fun z _ => habs z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hld.le)).trans_eq ?_
    rw [mul_pow, mul_assoc, mul_inv_cancel₀ hld.ne', mul_one]
  · rw [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, zero_pow two_ne_zero]]
    have h1 : ∀ z, ψ z ^ 2 ≤ (l ^ d)⁻¹ ^ 2 := fun z => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (habs z) 2
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq ?_
    rw [Real.rpow_neg hl0.le, Real.rpow_natCast, mul_pow]
    field_simp

end HDHC.K7

namespace HDHC

open K7

/-- C7, from (6.6) and (7.7). -/
theorem FirstAverages.proof_of (hFlux : FluxVariance.Stmt) (hSam : CellSamples.Stmt) :
    FirstAverages.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁ ρ hρ δ hδ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₁, hC₁, hvar⟩ :=
    CellSumVariance.proof_of hFlux d 𝔟 s c a C₀ δ₁ cw hd hc ha hδ₁ δ hδ
  obtain ⟨C₂, hC₂, hsam⟩ := hSam d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁ ρ hρ δ hδ
  set N : ℝ := 2 * d * 9 ^ d + 2 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨max C₁ C₂ + N, by have := le_max_left C₁ C₂; linarith, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ hML hT₀ hTM hdec b u₁ u₂ hform hmin l χ y j hl hχ t hUt hlt
  set E := F.walkEnv V m κ₀ with hEdef
  have hE : E.IsEnvironment s K F.U := hML.environment
  have := hE.isProbabilityMeasure
  have hK1 : 1 ≤ K := hK.le
  have hU : 1 ≤ F.U := by
    obtain ⟨x, hx⟩ := hE.isNetworkField.exists
    exact hx.one_le_U
  have ht0 : 0 < t := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hl0 : 0 < l := by linarith
  -- the weight of the ball
  set ψ : (Fin d → ℤ) → ℝ := fun z =>
    (l • 1 : Mat d).det⁻¹ * χ ((l • 1 : Mat d)⁻¹ *ᵥ (y - intVec z)) with hψ
  obtain ⟨Z, hψZ, hfar, hΘ, hq⟩ := ballWeight_bounds hχ hl y ψ fun z => rfl
  -- the error of the samples
  have herr := hsam n S V K hn hK F m κ₀ T₀ hML hT₀ hTM hdec b u₁ u₂ hform hmin (l • 1) l χ y
    (posDef_smul_one hl0) hl (hasRadiusGE_smul_one l) hχ
  change meanNormSq V _ + meanNormSq V _ ≤ _ at herr
  -- the variances
  set B : ℝ := F.U * t * l ^ (-(d : ℝ)) + (T₀ / t) ^ a with hB
  have hB0 : 0 ≤ B :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0.le) (Real.rpow_nonneg hl0.le _))
      (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _)
  have hvi : ∀ i : Fin d,
      evariance (fun x => ∑' z, ψ z *
          vecDot (Pi.single i 1) (cellSlope (cellVolt (u₁ x + u₂ x) z))) V.law +
        evariance (fun x => ∑' z, ψ z *
          vecDot (Pi.single i 1) (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z))) V.law ≤
      lossFactor K t C₁ δ * ENNReal.ofReal (9 ^ d * (F.U * B)) := by
    intro i
    have hν : vecNormSq (Pi.single i 1 : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have h3 := hvar n S V K hn hK F m κ₀ T₀ hML hT₀ hdec b u₁ u₂ hform hmin l (3 ^ d)
      (3 ^ d * l ^ (-(d : ℝ))) y (Pi.single i 1) ψ j hl hν hfar hΘ hq hUt hlt
    refine h3.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have h39 : (3 : ℝ) ^ d ≤ 9 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    have h9 : ((3 : ℝ) ^ d) ^ 2 = 9 ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hP : 0 ≤ F.U * t * l ^ (-(d : ℝ)) :=
      mul_nonneg (mul_nonneg (by linarith) ht0.le) (Real.rpow_nonneg hl0.le _)
    change F.U * (F.U * t * (3 ^ d * l ^ (-(d : ℝ))) + (3 ^ d) ^ 2 * (T₀ / t) ^ a) ≤
      9 ^ d * (F.U * B)
    rw [h9, show 9 ^ d * (F.U * B) =
      F.U * (9 ^ d * (F.U * t * l ^ (-(d : ℝ))) + 9 ^ d * (T₀ / t) ^ a) by rw [hB]; ring]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h39 hP)
    ring
  -- assembly
  refine (meanNormSq_fields_le hd1 hK1 hML hdec hmin ψ Z hψZ
    (fun x => kernelMean χ (l • 1) (minGrad b u₁ u₂ x) y)
    (fun x => kernelMean χ (l • 1) (minFlux F ρ b u₁ u₂ x) y) _ _ herr hvi).trans ?_
  set L : ℝ := (2 * K) ^ (max C₁ C₂) * t ^ δ with hL
  have hL0 : 0 ≤ L := mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
  set w₀ : ℝ := F.U * (l ^ 2)⁻¹ with hw₀
  have hw00 : 0 ≤ w₀ := mul_nonneg (by linarith) (inv_nonneg.2 (sq_nonneg _))
  have hsam_le : lossFactor K F.U C₂ δ * ENNReal.ofReal (F.U / l ^ 2) ≤
      ENNReal.ofReal (L * w₀) := by
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg (by linarith) _)), div_eq_mul_inv]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw00)
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _))
      (Real.rpow_le_rpow (by linarith) hUt hδ.le) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg h2K0.le _)
  have hvar_le : (d : ℝ≥0∞) * (lossFactor K t C₁ δ * ENNReal.ofReal (9 ^ d * (F.U * B))) ≤
      ENNReal.ofReal ((d : ℝ) * 9 ^ d * (L * (F.U * B))) := by
    have h9 : (0 : ℝ) ≤ 9 ^ d * (F.U * B) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) hB0)
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg ht0.le _)), ← ENNReal.ofReal_natCast d,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h10 : (2 * K) ^ C₁ * t ^ δ ≤ L :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
        (Real.rpow_nonneg ht0.le _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h10 h9)
      (Nat.cast_nonneg _)).trans_eq ?_
    ring
  refine (add_le_add (mul_le_mul' le_rfl hsam_le) (mul_le_mul' le_rfl hvar_le)).trans ?_
  have hA : 0 ≤ L * w₀ := mul_nonneg hL0 hw00
  have hBB : 0 ≤ (d : ℝ) * 9 ^ d * (L * (F.U * B)) :=
    mul_nonneg (by positivity) (mul_nonneg hL0 (mul_nonneg (by linarith) hB0))
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two hA)
      (mul_nonneg zero_le_two hBB), lossFactor,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hNle : N ≤ (2 * K) ^ N := const_le_rpow hN0 hK1
  have hW : F.U * (F.U * t * l ^ (-(d : ℝ)) + (T₀ / t) ^ a + (l ^ 2)⁻¹) = F.U * B + w₀ := by
    rw [hB, hw₀]; ring
  rw [hW, Real.rpow_add h2K0]
  have hUB : 0 ≤ F.U * B := mul_nonneg (by linarith) hB0
  have h11 : 0 ≤ L * (F.U * B) := mul_nonneg hL0 hUB
  have h12 : (2 : ℝ) ≤ N := by
    have : (0 : ℝ) ≤ 2 * d * 9 ^ d := by positivity
    linarith
  have h13 : 2 * ((d : ℝ) * 9 ^ d) ≤ N := by rw [hN]; linarith
  have h14 : 2 * (L * w₀) + 2 * ((d : ℝ) * 9 ^ d * (L * (F.U * B))) ≤
      N * (L * (F.U * B + w₀)) := by
    have h15 := mul_le_mul_of_nonneg_right h12 hA
    have h16 := mul_le_mul_of_nonneg_right h13 h11
    linear_combination h15 + h16
  refine h14.trans ((mul_le_mul_of_nonneg_right hNle
    (mul_nonneg hL0 (add_nonneg hUB hw00))).trans_eq ?_)
  rw [hL]; ring

end HDHC
