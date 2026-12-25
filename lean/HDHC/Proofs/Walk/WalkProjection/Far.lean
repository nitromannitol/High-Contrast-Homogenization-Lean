module

public import HDHC.Proofs.Walk.WalkProjection.Ingredients

/-!
# The far part of the first factor of the projection

A high moment of the range pays for the sum over all cells with a summable weight; the masses of the
starts and the weights enter by their moments only. -/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

theorem exists_lintegral_far (d : ℕ) (s : WalkConst) (b : ℝ) (prof : ℝ → ℝ → ℝ) (kE KN : ℕ)
    {c1 cE : ℝ} (hc11 : 1 ≤ c1) (hcE1 : 1 ≤ cE) (cJ : ℝ) {δ' : ℝ} (hδ'0 : 0 < δ') (e : ℕ)
    (heδ : 2 * d + 3 * d * max b 0 ≤ δ' * e) :
    ∃ cf : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (t B : ℝ) (o : Observation d)
      (lo hi : Fin d → ℤ), IsVarianceSetting E K U b t B prof o lo hi →
      (∀ᵐ x ∂E.law, IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
        IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x)) →
      ∀ lo' hi' : Fin d → ℤ, (∀ i, ((hi' i : ℝ) - lo' i + 1) ≤ (2 * K * t) ^ max b 0) →
      ENNReal.ofReal (cJ * t ^ (e + 2 * d + 1)) *
        ∫⁻ x, ∑' z, farWeight lo' KN (e + 2 * d) (t ^ (1 + δ')) ((2 * K * t) ^ max b 0) z *
          ((∑ y ∈ Finset.Icc lo' hi' ×ˢ (Finset.univ : Finset (FacePlace d n)),
            ENNReal.ofReal (E.mass x y)) *
            weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x z) ∂E.law ≤
      lossFactor K t cf 2 * ENNReal.ofReal B := by
  classical
  set b0 : ℝ := max b 0 with hb0
  have hb00 : 0 ≤ b0 := le_max_right _ _
  set J : ℕ := e + 2 * d with hJ
  set Nk : ℕ := (2 * kE + 1) ^ d with hNk
  have h2cE : (1 : ℝ) ≤ 2 * cE * 4 := by linarith
  obtain ⟨cW, hW⟩ := lintegral_wsum_rpow d kE s h2cE
  have h4c : (1 : ℝ) ≤ c1 * 4 := by linarith
  obtain ⟨cM, hM4⟩ := lintegral_wsum_rpow d s.k s h4c
  set cf : ℝ := (⌈cJ⌉₊ : ℝ) + (⌈(latticeSum d).toReal⌉₊ : ℝ) +
    (⌈((KN : ℝ) + 3) ^ (2 * d)⌉₊ : ℝ) + b0 * (2 * d : ℕ) + (Nk : ℝ) + prof 2 1 + cW / 4 +
    (⌈c1⌉₊ : ℝ) + cM / 4 + b0 * d with hcf
  refine ⟨cf, fun n S _ E K U hK hU hE t B o lo hi hV hP0ae lo' hi' hsideL => ?_⟩
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 ≤ U := by linarith
  set Q : Measure (Sample d S) := E.law with hQdef
  have hM := isMeasurableEnv hE
  have hwm : ∀ (k : ℕ) (a : ℝ) (j : Fin d → ℤ),
      Measurable fun x => ENNReal.ofReal (wsum E k x j) ^ a := fun k a j =>
    ((measurable_wsum hM k j).ennreal_ofReal).pow_const a
  set ρ : ℝ := t ^ (1 + δ') with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow ht (by linarith)
  set L : ℝ := (2 * K * t) ^ b0 with hLdef
  have h2Kt : 1 ≤ 2 * K * t := by
    have h1 : 2 * K ≤ 2 * K * t := le_mul_of_one_le_right hK0.le ht
    linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow h2Kt hb00
  set G1 : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun j x =>
    weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x j with hG1
  have hG1m : ∀ j, Measurable (G1 j) := fun j => (hwm _ _ _).mul
    (Finset.measurable_sum _ fun z _ => hM.cost U t o z).ennreal_ofReal
  set Y : Finset (Contact d n) := Finset.Icc lo' hi' ×ˢ Finset.univ with hY
  set Z : Sample d S → ℝ≥0∞ := E.totalCost U t o with hZdef
  have hZm : Measurable Z := hM.totalCost U t o
  have hZ2 : lqNorm 2 Z Q ≤ lossFactor K t (prof 2 1) 1 * ENNReal.ofReal B :=
    hV.profile 2 1 (by norm_num) one_pos
  set Mm : Sample d S → ℝ≥0∞ := fun x => ∑ y ∈ Y, ENNReal.ofReal (E.mass x y) with hMm
  set w : (Fin d → ℤ) → ℝ≥0∞ := farWeight lo' KN J ρ L with hwdef
  set Bn : ℝ≥0∞ := ENNReal.ofReal B with hBn
  change ENNReal.ofReal (cJ * t ^ (J + 1)) * ∫⁻ x, ∑' z, w z * (Mm x * G1 z x) ∂Q ≤
    lossFactor K t cf 2 * Bn
  have hMmm : Measurable Mm := Finset.measurable_sum _ fun y _ => (hM.mass y).ennreal_ofReal
  set W4 : ℝ≥0∞ := lossFactor K t (cW / 4) 0 with hW4
  set M4 : ℝ≥0∞ := lossFactor K t (b0 * d) (b0 * d) *
    (lossFactor K t ⌈c1⌉₊ 0 * lossFactor K t (cM / 4) 0) with hM4def
  have hroot : ∀ a : ℝ, ENNReal.ofReal ((2 * K) ^ a) ^ (1 / 4 : ℝ) = lossFactor K t (a / 4) 0 :=
    fun a => by
      rw [lossFactor, Real.rpow_zero, mul_one,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK0.le _) (by norm_num),
        ← Real.rpow_mul hK0.le]
      congr 2
      ring
  have hWn : ∀ z, (∫⁻ x, (ENNReal.ofReal (wsum E kE x z) ^ (2 * cE)) ^ (4 : ℝ) ∂Q) ^
      (1 / 4 : ℝ) ≤ W4 := fun z => by
    rw [hW4, ← hroot]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hW n S E K U hK hE z)
    rw [← ENNReal.rpow_mul]
  have hMn : (∫⁻ x, Mm x ^ (4 : ℝ) ∂Q) ^ (1 / 4 : ℝ) ≤ M4 := by
    set f : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
      ENNReal.ofReal c1 * ENNReal.ofReal (wsum E s.k x z) ^ c1 with hf
    have hfm : ∀ z, Measurable (f z) := fun z => (hwm _ _ _).const_mul _
    have h1 : ∀ᵐ x ∂Q, Mm x ≤ ∑ z ∈ Finset.Icc lo' hi', f z x := by
      filter_upwards [hP0ae] with x hx
      have hH := hx.1.one_le_H
      have hm0 : ∀ y, 0 ≤ E.mass x y := fun y =>
        (contactArea_pos d n).le.trans (hx.2.area_le y)
      simp only [hMm, hY, Finset.sum_product]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hm0 _]
      have h2 := hx.2.mass_le z _ (weightBound_wsum hH s.k z)
      have hw0 : 0 ≤ wsum E s.k x z := zero_le_one.trans (one_le_wsum hH _ _)
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_rpow_of_nonneg hw0 (by linarith)]
    have h3 : ∀ z, (∫⁻ x, f z x ^ (4 : ℝ) ∂Q) ^ (1 / 4 : ℝ) ≤
        lossFactor K t ⌈c1⌉₊ 0 * lossFactor K t (cM / 4) 0 := fun z => by
      have h4 : ∫⁻ x, f z x ^ (4 : ℝ) ∂Q = ENNReal.ofReal c1 ^ (4 : ℝ) *
          ∫⁻ x, ENNReal.ofReal (wsum E s.k x z) ^ (c1 * 4) ∂Q := by
        rw [← lintegral_const_mul _ (hwm _ _ _)]
        refine lintegral_congr fun x => ?_
        rw [hf]
        simp only
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      rw [h4, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one]
      refine mul_le_mul' (ofReal_le_lossFactor hK c1) ?_
      rw [← hroot]
      exact ENNReal.rpow_le_rpow (hM4 n S E K U hK hE z) (by norm_num)
    refine (ENNReal.rpow_le_rpow (lintegral_mono_ae (h1.mono fun x hx =>
      ENNReal.rpow_le_rpow hx (by norm_num))) (by norm_num)).trans ?_
    refine (lintegral_sum_rpow_le (by norm_num) _ _ hfm).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => h3 z).trans ?_
    rw [nsmul_eq_mul, hM4def]
    refine mul_le_mul_left ?_ _
    have h5 : ((Finset.Icc lo' hi').card : ℝ) ≤ (2 * K * t) ^ (b0 * d) := by
      have h6 := card_growBox_le (lo := lo') (hi := hi') (m := 0)
        (le_trans zero_le_one hL1) hsideL
      have h7 : growBox lo' hi' 0 = Finset.Icc lo' hi' := by
        simp [growBox]
      rw [h7] at h6
      refine h6.trans (le_of_eq ?_)
      rw [Nat.cast_zero, mul_zero, add_zero, hLdef,
        ← Real.rpow_mul_natCast (by linarith)]
    rw [← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_le_ofReal h5).trans (le_of_eq ?_)
    rw [lossFactor, Real.mul_rpow hK0.le ht0.le]
  set V : ℝ≥0∞ := (Nk : ℝ≥0∞) * ((lossFactor K t (prof 2 1) 1 * Bn) * (W4 * M4)) with hVdef
  have hzb : ∀ z, ∫⁻ x, Mm x * G1 z x ∂Q ≤ V := fun z => by
    set A4 : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (wsum E kE x z) ^ (2 * cE) with hA4
    have hA4m : Measurable A4 := hwm _ _ _
    have h1 : ∀ᵐ x ∂Q, Mm x * G1 z x ≤ (Nk : ℝ≥0∞) * (Z x * (A4 x * Mm x)) := by
      filter_upwards [hP0ae] with x hx
      have h2 : G1 z x ≤ A4 x * ((Nk : ℝ≥0∞) * Z x) := by
        refine mul_le_mul_right ?_ _
        have hm0 : ∀ y, 0 ≤ E.mass x y := fun y =>
          (contactArea_pos d n).le.trans (hx.2.area_le y)
        rw [ENNReal.ofReal_sum_of_nonneg fun z' _ =>
          cost_nonneg ht0.le hU0 hx.1 hm0 o z', hNk, ← card_latticeBox kE z, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun z' _ => ENNReal.le_tsum
          (f := fun v => ENNReal.ofReal (o.cost E.rateBound U t (E.field x) (E.mass x) v)) z'
      refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
      ring
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), hVdef]
    refine mul_le_mul_right ?_ _
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two
      hZm.aemeasurable (hA4m.mul hMmm).aemeasurable
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two
      (hA4m.pow_const (2 : ℝ)).aemeasurable (hMmm.pow_const (2 : ℝ)).aemeasurable
    have h5 : (∫⁻ x, (A4 * Mm) x ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) ≤ W4 * M4 := by
      have h6 : ∫⁻ x, (A4 * Mm) x ^ (2 : ℝ) ∂Q ≤
          (∫⁻ x, A4 x ^ (4 : ℝ) ∂Q) ^ (1 / 2 : ℝ) *
            (∫⁻ x, Mm x ^ (4 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
        have h7 : ∀ f : Sample d S → ℝ≥0∞,
            ∫⁻ x, (f x ^ (2 : ℝ)) ^ (2 : ℝ) ∂Q = ∫⁻ x, f x ^ (4 : ℝ) ∂Q := fun f =>
          lintegral_congr fun x => by rw [← ENNReal.rpow_mul]; norm_num
        rw [h7, h7] at h4
        refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h4
        simp only [Pi.mul_apply]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      refine (ENNReal.rpow_le_rpow h6 (by norm_num)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
      exact mul_le_mul' (hWn z) hMn
    exact h3.trans (mul_le_mul' hZ2 h5)
  have h1 : ∫⁻ x, ∑' z, w z * (Mm x * G1 z x) ∂Q ≤ (∑' z, w z) * V := by
    have h0 : ∀ z, AEMeasurable (fun x => w z * (Mm x * G1 z x)) Q := fun z =>
      ((hMmm.mul (hG1m z)).const_mul _).aemeasurable
    rw [lintegral_tsum h0, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [lintegral_const_mul _ (f := fun x => Mm x * G1 z x) (hMmm.mul (hG1m z))]
    exact mul_le_mul_right (hzb z) _
  have h2 : ∑' z, w z ≤ (lossFactor K t ⌈((KN : ℝ) + 3) ^ (2 * d)⌉₊ 0 *
      lossFactor K t (b0 * (2 * d : ℕ)) (b0 * (2 * d : ℕ)) *
      lossFactor K t 0 (-((1 + δ') * e))) *
        lossFactor K t ⌈(latticeSum d).toReal⌉₊ 0 := by
    refine (tsum_farWeight_le lo' KN e hρ1 (le_trans zero_le_one hL1)).trans
      (mul_le_mul' ?_ ?_)
    swap
    · refine le_trans (le_of_eq (ENNReal.ofReal_toReal (latticeSum_ne_top d)).symm)
        (ofReal_le_lossFactor hK _)
    have h3 : ((KN : ℝ) + L + 2) ^ (2 * d) ≤ ((KN : ℝ) + 3) ^ (2 * d) * L ^ (2 * d) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h4 : (0 : ℝ) ≤ KN + 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL1 h4]
    have h5 : (ρ ^ e)⁻¹ = t ^ (-((1 + δ') * e)) := by
      rw [hρ, ← Real.rpow_mul_natCast ht0.le, Real.rpow_neg ht0.le]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h3
      (inv_nonneg.2 (pow_nonneg (le_trans zero_le_one hρ1) _)))).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by positivity) _)
      (pow_nonneg (le_trans zero_le_one hL1) _)), ENNReal.ofReal_mul
      (pow_nonneg (by positivity) _), h5, ofReal_rpow_eq_lossFactor (K := K) _ ht]
    refine mul_le_mul_left (mul_le_mul' (ofReal_le_lossFactor hK _) (le_of_eq ?_)) _
    rw [hLdef, ← Real.rpow_mul_natCast (by linarith), lossFactor,
      Real.mul_rpow hK0.le ht0.le]
  have h3 : ENNReal.ofReal (cJ * t ^ (J + 1)) ≤
      lossFactor K t ⌈cJ⌉₊ 0 * lossFactor K t 0 (J + 1 : ℕ) := by
    rw [mul_comm cJ, ENNReal.ofReal_mul (pow_nonneg ht0.le _), mul_comm]
    refine mul_le_mul' (ofReal_le_lossFactor hK cJ) (le_of_eq ?_)
    rw [← Real.rpow_natCast, ofReal_rpow_eq_lossFactor (K := K) _ ht]
  refine (mul_le_mul' h3 (h1.trans (mul_le_mul_left h2 _))).trans ?_
  have h4 : (Nk : ℝ≥0∞) ≤ lossFactor K t Nk 0 := natCast_le_lossFactor hK _
  rw [hVdef]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h4 _) _) _).trans ?_
  rw [hW4, hM4def]
  refine le_trans (le_of_eq (show _ = (lossFactor K t ⌈cJ⌉₊ 0 *
      lossFactor K t 0 (J + 1 : ℕ) * lossFactor K t ⌈((KN : ℝ) + 3) ^ (2 * d)⌉₊ 0 *
      lossFactor K t (b0 * (2 * d : ℕ)) (b0 * (2 * d : ℕ)) *
      lossFactor K t 0 (-((1 + δ') * e)) * lossFactor K t ⌈(latticeSum d).toReal⌉₊ 0 *
      lossFactor K t Nk 0 * lossFactor K t (prof 2 1) 1 * lossFactor K t (cW / 4) 0 *
      lossFactor K t (b0 * d) (b0 * d) * lossFactor K t ⌈c1⌉₊ 0 *
      lossFactor K t (cM / 4) 0) * Bn by ring)) ?_
  simp only [lossFactor_mul hK ht]
  refine mul_le_mul_left (lossFactor_mono hK ht (le_of_eq ?_) ?_) _
  · rw [hcf]
    ring
  · have h6 : ((J + 1 : ℕ) : ℝ) = e + 2 * d + 1 := by
      rw [hJ]
      push_cast
      ring
    rw [h6]
    push_cast
    linarith

end HDHC.W8
