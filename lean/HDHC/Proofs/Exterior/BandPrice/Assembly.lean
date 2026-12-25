module

public import HDHC.Proofs.Exterior.BandPrice.Band

/-!
# Assembling the price of the band

Helper of `BandPrice.Stmt`: the exponents, the coordinates of the lower levels against the chart of
the band, the moments of the loads and the cost of the sampling error.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type}

/-! ## Exponents -/

/-- The exponent of the flat pair: the depth `2 a_r + 1` of the load costs no more than the top
level. -/
theorem face_exponent {K U l S0 opA ar f Cl Cr E : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hf : 0 ≤ f)
    (hS : 1 ≤ S0) (hCl : 0 ≤ Cl) (hCr : 0 ≤ Cr)
    (htop : S0 * opA ≤ (2 * K) ^ (Cr + E) * U ^ (Exterior.bet + 1 / 2))
    (har : ar ≤ (2 * K) ^ Cl * l * opA) (hl : S0 * U ^ (Exterior.sig / 2) ≤ l) :
    (U ^ (Exterior.bet + 1 / 2) + (2 * ar + 1)) *
        ((S0 * U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2 * f) ≤
      4 * (2 * K) ^ (Cl + Cr + |E|) * (U ^ (1 - Exterior.sig / 4) * f) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hS0 : 0 < S0 := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le (mul_pos hS0 (Real.rpow_pos_of_pos hU0 _)) hl
  have hpow : ∀ x y : ℝ, x ≤ y → U ^ x ≤ U ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hU h
  set D : ℝ := S0 * U ^ (2 * Exterior.eta) with hD
  have hD0 : 0 ≤ D := mul_nonneg hS0.le (Real.rpow_nonneg hU0.le _)
  have h1 : D / l ≤ U ^ (2 * Exterior.eta - Exterior.sig / 2) := by
    rw [div_le_iff₀ hl0]
    have e : D = U ^ (2 * Exterior.eta - Exterior.sig / 2) * (S0 * U ^ (Exterior.sig / 2)) := by
      rw [hD, mul_left_comm, ← Real.rpow_add hU0, sub_add_cancel]
    rw [e]
    exact mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hU0.le _)
  have h2 : D ^ 2 / l ^ 2 ≤ U ^ (4 * Exterior.eta - Exterior.sig) := by
    rw [← div_pow]
    refine (pow_le_pow_left₀ (div_nonneg hD0 hl0.le) h1 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    congr 1
    push_cast
    ring
  set P : ℝ := (2 * K) ^ (Cl + Cr + |E|) with hP
  set Q : ℝ := U ^ (1 - Exterior.sig / 4) with hQ
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hU0.le _
  have hP1 : 1 ≤ P := Real.one_le_rpow h2K (by positivity)
  have hbet : Exterior.bet + 1 / 2 = 1 + Exterior.eps := by
    unfold Exterior.bet
    ring
  have t1 : U ^ (Exterior.bet + 1 / 2) * (D ^ 2 / l ^ 2) ≤ Q := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hU0.le _)).trans ?_
    rw [← Real.rpow_add hU0]
    refine hpow _ _ ?_
    rw [hbet]
    norm_num [Exterior.eps, Exterior.eta, Exterior.sig]
  have t3 : D ^ 2 / l ^ 2 ≤ Q :=
    h2.trans (hpow _ _ (by norm_num [Exterior.eta, Exterior.sig]))
  have t2 : ar * (D ^ 2 / l ^ 2) ≤ P * Q := by
    have h3 : ar * (D ^ 2 / l ^ 2) ≤ (2 * K) ^ Cl * ((D * opA) * (D / l)) := by
      refine (mul_le_mul_of_nonneg_right har (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
      field_simp
    have h4 : D * opA ≤ (2 * K) ^ (Cr + E) * U ^ (Exterior.bet + 1 / 2) *
        U ^ (2 * Exterior.eta) := by
      have e : D * opA = S0 * opA * U ^ (2 * Exterior.eta) := by
        rw [hD]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right htop (Real.rpow_nonneg hU0.le _)
    have h5 := mul_le_mul_of_nonneg_left
      (mul_le_mul h4 h1 (div_nonneg hD0 hl0.le) (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg hU0.le _)))
      (Real.rpow_nonneg h2K0.le Cl)
    refine (h3.trans h5).trans ?_
    have e : (2 * K) ^ Cl * ((2 * K) ^ (Cr + E) * U ^ (Exterior.bet + 1 / 2) *
          U ^ (2 * Exterior.eta) * U ^ (2 * Exterior.eta - Exterior.sig / 2)) =
        (2 * K) ^ (Cl + Cr + E) * U ^ (Exterior.bet + 1 / 2 + 2 * Exterior.eta +
          (2 * Exterior.eta - Exterior.sig / 2)) := by
      rw [Real.rpow_add hU0 (Exterior.bet + 1 / 2 + 2 * Exterior.eta),
        Real.rpow_add hU0 (Exterior.bet + 1 / 2), add_assoc Cl Cr E,
        Real.rpow_add h2K0 Cl (Cr + E)]
      ring
    rw [e]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K
      (add_le_add_right (le_abs_self E) _)) (hpow _ _ ?_) (Real.rpow_nonneg hU0.le _) (by linarith)
    rw [hbet]
    norm_num [Exterior.eps, Exterior.eta, Exterior.sig]
  have hsum : (U ^ (Exterior.bet + 1 / 2) + (2 * ar + 1)) * (D ^ 2 / l ^ 2) ≤ 4 * P * Q := by
    have e : (U ^ (Exterior.bet + 1 / 2) + (2 * ar + 1)) * (D ^ 2 / l ^ 2) =
        U ^ (Exterior.bet + 1 / 2) * (D ^ 2 / l ^ 2) + 2 * (ar * (D ^ 2 / l ^ 2)) +
          D ^ 2 / l ^ 2 := by ring
    rw [e]
    have h6 : Q ≤ P * Q := le_mul_of_one_le_left hQ0 hP1
    linarith
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hsum hf).trans_eq ?_
  ring

/-- The exponent of the sampling error. -/
theorem sample_exponent {K U l S0 opA ar f Cl Cm : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hf : 0 ≤ f)
    (hS : U ^ Exterior.bet ≤ S0) (hCl : 0 ≤ Cl) (hCm : 0 ≤ Cm) (hAm : opA ≤ (2 * K) ^ Cm * √U)
    (har : ar ≤ (2 * K) ^ Cl * l * opA) (hl : S0 * U ^ (Exterior.sig / 2) ≤ l) :
    (2 * ar + 3) / l ^ 2 * (U * ((S0 * U ^ (2 * Exterior.eta)) ^ 2 / l ^ 2 * f)) ≤
      5 * (2 * K) ^ (Cl + Cm) * (U ^ (1 - Exterior.sig / 4) * f) := by
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hbet1 : 1 ≤ U ^ Exterior.bet :=
    Real.one_le_rpow hU (by norm_num [Exterior.bet, Exterior.eps])
  have hS1 : 1 ≤ S0 := hbet1.trans hS
  have hS0 : 0 < S0 := by linarith
  have hsig : 1 ≤ U ^ (Exterior.sig / 2) := Real.one_le_rpow hU (by norm_num [Exterior.sig])
  have hSl : S0 ≤ l := (le_mul_of_one_le_right hS0.le hsig).trans hl
  have hl1 : 1 ≤ l := hS1.trans hSl
  have hl0 : 0 < l := by linarith
  have hsq : √U ≤ l := by
    refine le_trans ?_ (hS.trans hSl)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.bet, Exterior.eps])
  set D : ℝ := S0 * U ^ (2 * Exterior.eta) with hD
  have hD0 : 0 ≤ D := mul_nonneg hS0.le (Real.rpow_nonneg hU0.le _)
  have h1 : D / l ≤ U ^ (2 * Exterior.eta - Exterior.sig / 2) := by
    rw [div_le_iff₀ hl0]
    have e : D = U ^ (2 * Exterior.eta - Exterior.sig / 2) * (S0 * U ^ (Exterior.sig / 2)) := by
      rw [hD, mul_left_comm, ← Real.rpow_add hU0, sub_add_cancel]
    rw [e]
    exact mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hU0.le _)
  have h2 : U * (D ^ 2 / l ^ 2) ≤ U ^ (1 - Exterior.sig / 4) := by
    have h3 : D ^ 2 / l ^ 2 ≤ U ^ (4 * Exterior.eta - Exterior.sig) := by
      rw [← div_pow]
      refine (pow_le_pow_left₀ (div_nonneg hD0 hl0.le) h1 2).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
      congr 1
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_left h3 hU0.le).trans ?_
    conv_lhs => lhs; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.eta, Exterior.sig])
  have h4 : (2 * ar + 3) / l ^ 2 ≤ 5 * (2 * K) ^ (Cl + Cm) := by
    have hP : 1 ≤ (2 * K) ^ (Cl + Cm) := Real.one_le_rpow h2K (by positivity)
    have hA' : opA ≤ (2 * K) ^ Cm * l :=
      hAm.trans (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg h2K0.le _))
    have h5 : ar ≤ (2 * K) ^ (Cl + Cm) * l ^ 2 := by
      refine har.trans ?_
      refine (mul_le_mul_of_nonneg_left hA' (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        hl0.le)).trans_eq ?_
      rw [Real.rpow_add h2K0]
      ring
    rw [div_le_iff₀ (pow_pos hl0 2)]
    have h6 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
    have h7 : 1 ≤ (2 * K) ^ (Cl + Cm) * l ^ 2 := one_le_mul_of_one_le_of_one_le hP h6
    linarith
  have hDl : 0 ≤ D ^ 2 / l ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← mul_assoc U]
  refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right h2 hf)
    (mul_nonneg (mul_nonneg hU0.le hDl) hf)
    (mul_nonneg (by norm_num) (Real.rpow_nonneg h2K0.le _))).trans_eq ?_
  ring

/-! ## The chart of the band -/

theorem inv_smul_matrix {A : Mat d} (hA : A.det ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]

/-- The coordinates of a lower level are small against the chart `l A_W` of the band. -/
theorem chart_le {F W G : Level d n S} {C E β e K l : ℝ} (hK : 1 < K) (hl : 0 < l)
    (hF : F.A.PosDef) (hW : W.A.PosDef) (hS : 0 < F.radius β e E K)
    (hWr : RedBounds C E β e K F W) (hGr : RedBounds C E β e K F G) (hβ : 0 ≤ β)
    (hGU : G.U ≤ F.U) (hG0 : 0 ≤ G.U) (hF0 : 0 < F.U) {η σ : ℝ}
    (hWU : √(F.U / W.U) = F.U ^ (η / 2)) (h3 : (2 * K) ^ (3 * C) * F.U ^ (η / 2) ≤ F.U ^ σ)
    (hlS : F.radius β e E K * F.U ^ σ ≤ l) :
    opNorm ((l • W.A)⁻¹ * G.L β e E K) ≤ 1 := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  set SF := F.radius β e E K with hSF
  set SG := G.radius β e E K with hSG
  have hFL : (F.L β e E K)⁻¹ = SF⁻¹ • F.A⁻¹ :=
    inv_smul_matrix hF.det_pos.ne' hS.ne'
  have e1 : (l • W.A)⁻¹ * G.L β e E K =
      (l⁻¹ * SF) • ((W.A⁻¹ * F.A) * ((F.L β e E K)⁻¹ * G.L β e E K)) := by
    have h1 : SF • (F.A * (F.L β e E K)⁻¹) = 1 := by
      rw [hFL, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hS.ne', one_smul,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF.det_pos.ne')]
    have h2 : (W.A⁻¹ * F.A) * ((F.L β e E K)⁻¹ * G.L β e E K) =
        W.A⁻¹ * ((F.A * (F.L β e E K)⁻¹) * G.L β e E K) := by
      simp only [Matrix.mul_assoc]
    have h3 : SF • (W.A⁻¹ * ((F.A * (F.L β e E K)⁻¹) * G.L β e E K)) =
        W.A⁻¹ * ((SF • (F.A * (F.L β e E K)⁻¹)) * G.L β e E K) := by
      rw [Matrix.smul_mul, Matrix.mul_smul]
    rw [inv_smul_matrix hW.det_pos.ne' hl.ne', h2, Matrix.smul_mul, mul_smul, h3, h1,
      Matrix.one_mul]
  have hSG0 : 0 ≤ SG :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hG0 _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hP : 0 ≤ (2 * K) ^ C := Real.rpow_nonneg h2K0.le _
  have hGS : SG ≤ (2 * K) ^ C * SF := by
    refine hGr.radius_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hP ?_) hS.le)
    exact Real.rpow_le_one (div_nonneg hG0 hF0.le) ((div_le_one hF0).2 hGU) hβ
  have h4 : opNorm ((W.A⁻¹ * F.A) * ((F.L β e E K)⁻¹ * G.L β e E K)) ≤
      ((2 * K) ^ C * F.U ^ (η / 2)) * ((2 * K) ^ C * (SG / SF)) := by
    have h5 : opNorm ((W.A⁻¹ * F.A) * ((F.L β e E K)⁻¹ * G.L β e E K)) ≤
        opNorm (W.A⁻¹ * F.A) * opNorm ((F.L β e E K)⁻¹ * G.L β e E K) := by
      unfold opNorm
      rw [map_mul]
      exact norm_mul_le _ _
    refine h5.trans (mul_le_mul ?_ hGr.L_le (norm_nonneg _)
      (mul_nonneg hP (Real.rpow_nonneg hF0.le _)))
    rw [← hWU]
    exact hWr.inv_A_le
  rw [e1, CompactK1.opNorm_smul_of_nonneg (mul_nonneg (inv_nonneg.2 hl.le) hS.le)]
  refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg (inv_nonneg.2 hl.le) hS.le)).trans ?_
  have e2 : l⁻¹ * SF * (((2 * K) ^ C * F.U ^ (η / 2)) * ((2 * K) ^ C * (SG / SF))) =
      ((2 * K) ^ C * (2 * K) ^ C * F.U ^ (η / 2) * SG) / l := by
    field_simp
  rw [e2, div_le_one hl]
  refine le_trans ?_ hlS
  have h6 : (2 * K) ^ (3 * C) = (2 * K) ^ C * (2 * K) ^ C * (2 * K) ^ C := by
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    ring_nf
  have h7 := mul_le_mul_of_nonneg_left hGS
    (mul_nonneg (mul_nonneg hP hP) (Real.rpow_nonneg hF0.le (η / 2)))
  refine h7.trans ?_
  have e3 : (2 * K) ^ C * (2 * K) ^ C * F.U ^ (η / 2) * ((2 * K) ^ C * SF) =
      SF * ((2 * K) ^ (3 * C) * F.U ^ (η / 2)) := by
    rw [h6]
    ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left h3 hS.le

/-! ## The moments of a load -/

/-- The mean and the higher moment of a price of a derivative which the size of the band bounds. -/
theorem face_moments {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {g Y : Ω → ℝ≥0∞}
    (hY : Measurable Y) {p K U c0 Cs Cx Ch M δ A f : ℝ} (hp : 1 ≤ p) (hK : 1 < K) (hU : 1 ≤ U)
    (hδ : 0 ≤ δ) (hc0 : 0 ≤ c0) (hCs : 0 ≤ Cs) (hcx : c0 ≤ (2 * K) ^ (Cx - Cs))
    (hCh : 0 ≤ Ch) (hA : 0 ≤ A) (hf : 0 ≤ f)
    (hfA : U ^ (-(2 * |M|)) * f ≤ A) (hg : ∀ᵐ o ∂Q, g o ≤ ENNReal.ofReal c0 * Y o ^ 2)
    (h2 : ∫⁻ o, Y o ^ 2 ∂Q ≤ lossFactor K U Cs δ * ENNReal.ofReal A)
    (h2p : ∫⁻ o, (Y o ^ 2) ^ p ∂Q ≤ ENNReal.ofReal ((2 * K * U) ^ Ch) * ENNReal.ofReal f ^ p) :
    ∫⁻ o, g o ∂Q ≤ ENNReal.ofReal ((2 * K) ^ Cx * U ^ δ * A) ∧
      lqNorm p g Q ≤
        ENNReal.ofReal ((2 * K * U) ^ (Ch + 2 * |M|) * ((2 * K) ^ Cx * U ^ δ * A)) := by
  have hp0 : 0 < p := by linarith
  have hU0 : 0 < U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hZ0 : 0 < 2 * K * U := mul_pos h2K0 hU0
  have hZ1 : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have hUZ : U ≤ 2 * K * U := le_mul_of_one_le_left hU0.le h2K
  have hUδ : 0 ≤ U ^ δ := Real.rpow_nonneg hU0.le _
  have hcCs : c0 * (2 * K) ^ Cs ≤ (2 * K) ^ Cx := by
    refine (mul_le_mul_of_nonneg_right hcx (Real.rpow_nonneg h2K0.le _)).trans_eq ?_
    rw [← Real.rpow_add h2K0, sub_add_cancel]
  constructor
  · refine (lintegral_mono_ae hg).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h2 _).trans ?_
    unfold lossFactor
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ),
      ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcCs hUδ) hA
  · unfold lqNorm
    have h3 : ∫⁻ o, g o ^ p ∂Q ≤ ENNReal.ofReal c0 ^ p * ∫⁻ o, (Y o ^ 2) ^ p ∂Q := by
      rw [← lintegral_const_mul _ ((hY.pow_const 2).pow_const p)]
      refine lintegral_mono_ae ?_
      filter_upwards [hg] with o ho
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      exact ENNReal.rpow_le_rpow ho hp0.le
    have h4 : (∫⁻ o, g o ^ p ∂Q) ^ (1 / p) ≤
        ENNReal.ofReal (c0 * ((2 * K * U) ^ Ch * f)) := by
      refine (ENNReal.rpow_le_rpow (h3.trans (mul_le_mul_right h2p _))
        (by positivity)).trans ?_
      have hq : 0 ≤ 1 / p := by positivity
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.rpow_one, ENNReal.ofReal_mul hc0,
        ENNReal.ofReal_mul (Real.rpow_nonneg hZ0.le _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hZ0.le _) hq, ← Real.rpow_mul hZ0.le]
      refine mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le hZ1 ?_)) _) _
      rw [mul_one_div]
      exact div_le_self hCh hp
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 : f ≤ (2 * K * U) ^ (2 * |M|) * A := by
      have h6 : f = U ^ (2 * |M|) * (U ^ (-(2 * |M|)) * f) := by
        rw [← mul_assoc, ← Real.rpow_add hU0, add_neg_cancel, Real.rpow_zero, one_mul]
      calc f = U ^ (2 * |M|) * (U ^ (-(2 * |M|)) * f) := h6
        _ ≤ (2 * K * U) ^ (2 * |M|) * A :=
          mul_le_mul (Real.rpow_le_rpow hU0.le hUZ (by positivity)) hfA
            (mul_nonneg (Real.rpow_nonneg hU0.le _) hf) (Real.rpow_nonneg hZ0.le _)
    have h7 : c0 ≤ (2 * K) ^ Cx * U ^ δ := by
      refine hcx.trans ((Real.rpow_le_rpow_of_exponent_le h2K
        (show Cx - Cs ≤ Cx by linarith)).trans ?_)
      exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow hU hδ)
    have h8 := mul_le_mul h7 (mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hZ0.le Ch))
      (mul_nonneg (Real.rpow_nonneg hZ0.le _) hf)
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ)
    refine h8.trans_eq ?_
    rw [Real.rpow_add hZ0 Ch]
    ring

/-! ## The cost of the sampling error -/

/-- The sampling error of the band, on all cells of the cube: only the cells next to the boundary
contribute. -/
theorem sampling_cost [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} {χ ρ' : Vec d → ℝ}
    {B : Mat d} {l κ : ℝ} {Φ : Sample d S → Vec d → ℝ} {J : Sample d S → Vec d → Vec d}
    (h : ∀ o, BandData F χ B l κ (Φ o) (J o)) (hdiv : ∀ᵐ o ∂V.law, ∀ x, divergence (J o) x = 0)
    (hκ : 1 ≤ κ) {z₀ : Fin d → ℤ} {L : ℕ} {ar : ℝ} {M' : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L ar M' r) (hρ' : ρ' = fun y => r y - 1) (har : 0 < ar)
    (hAr : ∀ v : Vec d, ‖(l • B) *ᵥ v‖ ≤ d * ar * ‖v‖)
    (hAe : ∀ i, ‖F.A *ᵥ Pi.single i 1‖ ≤ ar / l) {N : ℕ} (hN : 1 ≤ N)
    (hYm : ∀ a, Measurable fun o =>
      cellSize χ (l • B) (bandMat B l) N (formField F (Φ o) (J o)) a)
    {Me βB : ℝ} (hMe : 0 ≤ Me)
    (hform : ∀ p q : Vec d, vecNormSq p + vecNormSq q ≤
      Me * (vecNormSq (formMap F (p, q)).1 + vecNormSq (formMap F (p, q)).2))
    (hBi : opNorm B⁻¹ ≤ βB) {k c₁ : ℝ} (hk : 1 ≤ k)
    (hcell : ∀ (H : ℝ), 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap F.U c₁ H A →
      ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
        centeredPrice F.U A ℓ q ≤ k * H ^ k * (b ^ 2 + currentNormSq q))
    (hreg : ∀ᵐ o ∂V.law, ∀ z, 1 ≤ V.weight (o z) ∧
      IsRegularCellMap F.U c₁ (V.weight (o z)) (F.field o z))
    (hHm : ∀ z, Measurable fun o : Sample d S => ENNReal.ofReal (V.weight (o z)))
    {T : ℝ≥0∞} (hT : ∀ z a, ∫⁻ o, ENNReal.ofReal (V.weight (o z)) ^ k *
      cellSize χ (l • B) (bandMat B l) N (formField F (Φ o) (J o)) a ^ 2 ∂V.law ≤ T) :
    HasCost V F z₀ L
      (fun o z => cellVolt (bandVolt ρ' (bandPot χ B l (Φ o))) z -
        cellFlatVolt (bandLoad F χ B l (Φ o) (J o) ρ' (intVec z)).1)
      (fun o z => bandCurrent ρ' (bandTensor χ B l F.Km (Φ o) (J o)) z -
        flatCurrent (bandLoad F χ B l (Φ o) (J o) ρ' (intVec z)).2)
      ((X6.nearCells z₀ L (2 * ar + 2)).card *
        (ENNReal.ofReal (6 * d ^ 5 * k * bandConst d N M' ^ 2 * κ ^ 2 * βB ^ 2 * Me / l ^ 2) *
          T)) := by
  subst hρ'
  set c3 : ℝ := 6 * d ^ 5 * k * bandConst d N M' ^ 2 * κ ^ 2 * βB ^ 2 * Me / l ^ 2 with hc3
  have hk0 : 0 ≤ k := by linarith
  have hc30 : 0 ≤ c3 := by positivity
  set g : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z o => ENNReal.ofReal c3 *
    (ENNReal.ofReal (V.weight (o z)) ^ k *
      cellSize χ (l • B) (bandMat B l) N (formField F (Φ o) (J o)) (intVec z) ^ 2) with hg
  refine X6.hasCost_of_majorant (g := g)
    (fun z => (((hHm z).pow_const k).mul ((hYm _).pow_const 2)).const_mul _) (fun z _ => ?_) ?_
  · rw [hg]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hT z _) _
  filter_upwards [hdiv, hreg] with o ho hro z hz
  set H := V.weight (o z) with hH
  have hH1 : 1 ≤ H := (hro z).1
  have hprice := hcell H hH1 (F.field o z) (hro z).2
  have hkH : 0 ≤ k * H ^ k := mul_nonneg hk0 (Real.rpow_nonneg (by linarith) _)
  split_ifs with hzT
  · have hM : ∀ i, (bandMat B l i).PosDef := (h o).posM
    have hfin := cellSize_ne_top (h o).bump (l • B) hM N (h o).locInt_field (intVec z)
    have hbound := cell_sample_le (n := n) (h o) ho hκ hr har hAr hAe hN (z := z)
      (cellBound_toReal (h o).bump (l • B) hM N (h o).locInt_field (intVec z))
      hMe hform hBi hprice hkH
    refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
    set Y := cellSize χ (l • B) (bandMat B l) N (formField F (Φ o) (J o)) (intVec z) with hY
    have e : 3 * (d : ℝ) ^ 4 * (k * H ^ k) *
        (Me * (2 * d * (bandConst d N M' * κ * Y.toReal * βB / l) ^ 2)) =
          c3 * (H ^ k * Y.toReal ^ 2) := by
      rw [hc3]
      ring
    have hY2 : ENNReal.ofReal (Y.toReal ^ 2) = Y ^ 2 := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    rw [e, ENNReal.ofReal_mul hc30, ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), hY2,
      ← ENNReal.ofReal_rpow_of_nonneg (by linarith) hk0]
  · have h0 := cell_sample_zero (n := n) (h o) hr hz hzT hprice hkH
    exact le_of_eq (ENNReal.ofReal_eq_zero.2 h0)

end HDHC.X8
