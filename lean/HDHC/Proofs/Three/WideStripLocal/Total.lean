module

public import HDHC.Proofs.Exterior.StripLocal.Total

/-!
# The mean of the bound of a strip with `e = 1/2`

Helper of `WideStripLocal.Stmt`: the sum over the cells near the faces of the four local terms, and
the flat load on the cube, have mean at most `(2K)^C U^δ w L^{d-1}`. The statement is that of
`Proofs/Exterior/StripLocal/Total.lean`, for the width `w ≥ U^{β+1/2}`, the cells within `6w + 6` of
the faces and `FaceLoads` with `Z_max = U`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.H13

open HDHC.X7 (le_rpow_self)

variable {d : ℕ} {S : Type} [MeasurableSpace S]

theorem total_bound (μ : Measure (Sample d S)) {T cube : Finset (Fin d → ℤ)}
    {Q1 Q2 Hq Gz Lz : (Fin d → ℤ) → Sample d S → ℝ≥0∞}
    {K U w β δ δ' Θ e c3 c4 c5 cX eX eB Clp CW0 CW CF Ct Et C Ld : ℝ}
    (h2K : 2 ≤ 2 * K) (hU1 : 1 ≤ U) (hwU : U ^ (β + 1 / 2) ≤ w) (hw : 1 ≤ w) (hwsq : U ≤ w ^ 2)
    (hδ0 : 0 ≤ δ') (hδ : 2 * δ' ≤ δ) (hc30 : 0 ≤ c3) (hc40 : 0 ≤ c4) (hc50 : 0 ≤ c5)
    (hcX0 : 0 ≤ cX) (hLd0 : 0 ≤ Ld)
    (hCt : Ct = 5 * (26 * d * (2 * Θ ^ 2 + c3 + c4 * c5) + 7 * cX))
    (hE1 : Clp ≤ Et) (hE2 : e + CW0 ≤ Et) (hE3 : CW + eB ≤ Et) (hE4 : CF + eX ≤ Et)
    (hC : Ct + Et ≤ C)
    (hQ : ∀ z, (AEMeasurable (Q1 z) μ ∧
        ∫⁻ x, Q1 z x ∂μ ≤ lossFactor K U Clp δ' * ENNReal.ofReal (Θ ^ 2)) ∧
      AEMeasurable (Q2 z) μ ∧
        ∫⁻ x, Q2 z x ∂μ ≤ lossFactor K U Clp δ' * ENNReal.ofReal (Θ ^ 2 * U / w ^ 2))
    (hHq : ∀ z, Measurable (Hq z)) (hGz : ∀ z, Measurable (Gz z))
    (hI3 : ∀ z, ∫⁻ x, Hq z x ∂μ ≤ ENNReal.ofReal ((2 * K) ^ CW0 * U ^ δ'))
    (hI4 : ∀ z, ∫⁻ x, Hq z x * Gz z x ∂μ ≤
      ENNReal.ofReal ((2 * K) ^ CW * U ^ δ') * ENNReal.ofReal (c5 * (2 * K) ^ eB * U ^ δ'))
    (hLz : ∀ z, AEMeasurable (Lz z) μ)
    (hload : ∫⁻ x, ∑ z ∈ cube, Lz z x ∂μ ≤ lossFactor K U CF δ' *
      ENNReal.ofReal ((U ^ (β + 1 / 2) + 6 * w * U / U) * (cX * (2 * K) ^ eX * U ^ δ') * Ld))
    (hcard : (T.card : ℝ) ≤ 26 * d * w * Ld) :
    ∫⁻ x, 5 * (∑ z ∈ T, (Q1 z x + Q2 z x + ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x +
        ENNReal.ofReal c4 * (Hq z x * Gz z x)) + ∑ z ∈ cube, Lz z x) ∂μ ≤
      lossFactor K U C δ * ENNReal.ofReal (w * Ld) := by
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hw0 : 0 < w := by linarith
  have hKp : ∀ a b : ℝ, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hUp : ∀ a b : ℝ, a ≤ b → U ^ a ≤ U ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  have hKpos : ∀ a : ℝ, 0 < (2 * K) ^ a := fun a => Real.rpow_pos_of_pos h2K0 a
  have hUpos : ∀ a : ℝ, 0 < U ^ a := fun a => Real.rpow_pos_of_pos hU0 a
  obtain ⟨P, hP⟩ : ∃ P, P = (2 * K) ^ Et * U ^ (2 * δ') := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact mul_nonneg (hKpos _).le (hUpos _).le
  obtain ⟨cN, hcN⟩ : ∃ cN, cN = 2 * Θ ^ 2 + c3 + c4 * c5 := ⟨_, rfl⟩
  have hcN4 : 0 ≤ c4 * c5 := mul_nonneg hc40 hc50
  have hcN0 : 0 ≤ cN := by
    rw [hcN]
    exact add_nonneg (add_nonneg (by positivity) hc30) hcN4
  have hPle : ∀ a t : ℝ, a ≤ Et → t ≤ 2 * δ' → (2 * K) ^ a * U ^ t ≤ P := by
    intro a t ha ht
    rw [hP]
    exact mul_le_mul (hKp _ _ ha) (hUp _ _ ht) (hUpos _).le (hKpos _).le
  have hNm : ∀ z, AEMeasurable (fun x => Q1 z x + Q2 z x +
      ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x + ENNReal.ofReal c4 * (Hq z x * Gz z x)) μ :=
    fun z => (((hQ z).1.1.add (hQ z).2.1).add ((hHq z).aemeasurable.const_mul _)).add
      (((hHq z).mul (hGz z)).aemeasurable.const_mul _)
  have hN : ∀ z, ∫⁻ x, (Q1 z x + Q2 z x + ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x +
      ENNReal.ofReal c4 * (Hq z x * Gz z x)) ∂μ ≤ ENNReal.ofReal (cN * P) := by
    intro z
    have m1 := (hQ z).1.1
    have m2 := (hQ z).2.1
    have m3 : AEMeasurable (fun x => ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x) μ :=
      (hHq z).aemeasurable.const_mul _
    have m4 : Measurable fun x => Hq z x * Gz z x := (hHq z).mul (hGz z)
    have m12 : AEMeasurable (fun x => Q1 z x + Q2 z x) μ := m1.add m2
    have m123 : AEMeasurable (fun x => Q1 z x + Q2 z x +
        ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x) μ := m12.add m3
    rw [lintegral_add_left' m123, lintegral_add_left' m12, lintegral_add_left' m1,
      lintegral_const_mul _ (hHq z), lintegral_const_mul _ m4]
    have b1 : ∫⁻ x, Q1 z x ∂μ ≤ ENNReal.ofReal (Θ ^ 2 * P) := by
      refine (hQ z).1.2.trans ?_
      rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le), mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hPle _ _ hE1 (by linarith)) (sq_nonneg _))
    have b2 : ∫⁻ x, Q2 z x ∂μ ≤ ENNReal.ofReal (Θ ^ 2 * P) := by
      refine (hQ z).2.2.trans ?_
      rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le), mul_comm]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (hPle _ _ hE1 (by linarith))
        (mul_nonneg (hKpos _).le (hUpos _).le) (sq_nonneg _))
      rw [div_le_iff₀ (pow_pos hw0 2)]
      exact mul_le_mul_of_nonneg_left hwsq (sq_nonneg _)
    have b3 : ENNReal.ofReal (c3 * (2 * K) ^ e) * ∫⁻ x, Hq z x ∂μ ≤
        ENNReal.ofReal (c3 * P) := by
      refine (mul_le_mul_right (hI3 z) _).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hc30 (hKpos _).le), mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc30)
      rw [← mul_assoc, ← Real.rpow_add h2K0]
      exact hPle _ _ hE2 (by linarith)
    have b4 : ENNReal.ofReal c4 * ∫⁻ x, Hq z x * Gz z x ∂μ ≤
        ENNReal.ofReal (c4 * c5 * P) := by
      refine (mul_le_mul_right (hI4 z) _).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le),
        ← ENNReal.ofReal_mul hc40, mul_assoc c4 _ P]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc40)
      have e1 : (2 * K) ^ CW * U ^ δ' * (c5 * (2 * K) ^ eB * U ^ δ') =
          c5 * ((2 * K) ^ (CW + eB) * U ^ (2 * δ')) := by
        rw [two_mul δ', Real.rpow_add hU0, Real.rpow_add h2K0]
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (hPle _ _ hE3 le_rfl) hc50
    refine (add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans_eq ?_
    have n1 : 0 ≤ Θ ^ 2 * P := mul_nonneg (sq_nonneg _) hP0
    have n3 : 0 ≤ c3 * P := mul_nonneg hc30 hP0
    have n4 : 0 ≤ c4 * c5 * P := mul_nonneg hcN4 hP0
    rw [← ENNReal.ofReal_add n1 n1, ← ENNReal.ofReal_add (add_nonneg n1 n1) n3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n1) n3) n4, hcN]
    congr 1
    ring
  have hsumN : ∫⁻ x, ∑ z ∈ T, (Q1 z x + Q2 z x + ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x +
      ENNReal.ofReal c4 * (Hq z x * Gz z x)) ∂μ ≤
      ENNReal.ofReal (26 * d * w * Ld * (cN * P)) := by
    rw [lintegral_finsetSum' _ fun z _ => hNm z]
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => hN z).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (mul_nonneg hcN0 hP0))
  have hsumL : ∫⁻ x, ∑ z ∈ cube, Lz z x ∂μ ≤ ENNReal.ofReal (7 * cX * w * Ld * P) := by
    refine hload.trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbr : U ^ (β + 1 / 2) + 6 * w * U / U ≤ 7 * w := by
      rw [mul_div_assoc, div_self hU0.ne', mul_one]
      linarith
    have hbr0 : 0 ≤ U ^ (β + 1 / 2) + 6 * w * U / U :=
      add_nonneg (hUpos _).le (div_nonneg (mul_nonneg (by linarith) hU0.le) hU0.le)
    have e3 : (2 * K) ^ CF * U ^ δ' *
        ((U ^ (β + 1 / 2) + 6 * w * U / U) * (cX * (2 * K) ^ eX * U ^ δ') * Ld) =
        cX * ((2 * K) ^ (CF + eX) * U ^ (2 * δ')) * Ld * (U ^ (β + 1 / 2) + 6 * w * U / U) := by
      rw [two_mul δ', Real.rpow_add hU0 δ' δ', Real.rpow_add h2K0 CF eX]
      ring
    rw [e3]
    have h4 : (2 * K) ^ (CF + eX) * U ^ (2 * δ') ≤ P := hPle _ _ hE4 le_rfl
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hcX0) hLd0)
      hbr hbr0 (mul_nonneg (mul_nonneg hcX0 hP0) hLd0)).trans_eq ?_
    ring
  have hsumNm : AEMeasurable (fun x => ∑ z ∈ T, (Q1 z x + Q2 z x +
      ENNReal.ofReal (c3 * (2 * K) ^ e) * Hq z x + ENNReal.ofReal c4 * (Hq z x * Gz z x))) μ :=
    Finset.aemeasurable_fun_sum _ fun z _ => hNm z
  have hsumLm : AEMeasurable (fun x => ∑ z ∈ cube, Lz z x) μ :=
    Finset.aemeasurable_fun_sum _ fun z _ => hLz z
  rw [lintegral_const_mul'' _ (hsumNm.fun_add hsumLm), lintegral_add_left' hsumNm]
  refine (mul_le_mul_right (add_le_add hsumN hsumL) _).trans ?_
  have h1 : 0 ≤ 26 * d * w * Ld * (cN * P) :=
    mul_nonneg (mul_nonneg (by positivity) hLd0) (mul_nonneg hcN0 hP0)
  have h2 : 0 ≤ 7 * cX * w * Ld * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hw0.le) hLd0) hP0
  rw [← ENNReal.ofReal_add h1 h2, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by
    rw [ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), lossFactor,
    ← ENNReal.ofReal_mul (mul_nonneg (hKpos _).le (hUpos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : 5 * (26 * d * w * Ld * (cN * P) + 7 * cX * w * Ld * P) = Ct * P * (w * Ld) := by
    rw [hCt, hcN]
    ring
  rw [e1]
  have hCt0 : 0 ≤ Ct := by
    rw [hCt]
    have : 0 ≤ 26 * (d : ℝ) * (2 * Θ ^ 2 + c3 + c4 * c5) :=
      mul_nonneg (by positivity) (add_nonneg (add_nonneg (by positivity) hc30) hcN4)
    linarith
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hw0.le hLd0)
  have h3 : Ct ≤ (2 * K) ^ Ct := le_rpow_self hCt0 h2K
  have h4 : U ^ (2 * δ') ≤ U ^ δ := hUp _ _ hδ
  have h5 : Ct * P ≤ (2 * K) ^ (Ct + Et) * U ^ δ := by
    rw [hP, Real.rpow_add h2K0, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (hKpos _).le) h4 (hUpos _).le
      (mul_nonneg (hKpos _).le (hKpos _).le)
  exact h5.trans (mul_le_mul_of_nonneg_right (hKp _ _ hC) (hUpos _).le)

end HDHC.H13
