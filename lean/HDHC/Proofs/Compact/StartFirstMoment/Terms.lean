module

public import HDHC.Proofs.Compact.StartFirstMoment.Cell
public import HDHC.Defs.Compact.FirstList

/-!
# The bounds of one cell

Helpers for node C12: the residual voltage, the zero order term and the value at the center, and the
three bounds of one cell together.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.K9

variable {d n : ℕ}

namespace CellData

variable {X : CutData d n 0} {l r U Θ M : ℝ} {G : Vec d → ℝ≥0∞} (h : CellData X l r U Θ M G)
include h

/-- A Lipschitz bound of the residual voltage from bounds of `∇PΦ` on the closed cell. -/
theorem residual_of_bounds (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) {cR : ℝ}
    (hRes : ∀ (z : Fin d → ℤ) (s₁ s₂ : ℝ),
        (∀ y ∈ closedCell d, √(vecNormSq (vecGrad X.meanPot (intVec z + y))) ≤ s₁) →
        (∀ y ∈ closedCell d, ∀ y' ∈ closedCell d, eucDist (vecGrad X.meanPot (intVec z + y))
          (vecGrad X.meanPot (intVec z + y')) ≤ s₂ * eucDist y y') → 0 ≤ s₂ →
        HasLipBound (X.residualMean z)
          (cR * Θ * (|X.Φ (intVec z) - X.meanPot (intVec z)| / r ^ 2 + s₁ / r + s₂)))
    (z : Fin d → ℤ) {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∀ y ∈ closedCell d, ∀ i,
      kernelMean X.χ (l • 1) (fun y => X.F y i) (intVec z + y) ^ 2 ≤ A)
    (hB : ∀ y ∈ closedCell d, ∀ i j, |fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.F y i)
      (intVec z + y) (Pi.single j 1)| ≤ B) :
    HasLipBound (X.residualMean z) (cR * Θ *
      (|X.Φ (intVec z) - X.meanPot (intVec z)| / r ^ 2 + √(d * A) / r + d * (d * B))) := by
  refine hRes z _ _ (fun y hy => ?_) (fun y hy y' hy' => ?_) (by positivity)
  · refine Real.sqrt_le_sqrt (vecNormSq_le_of_sq_le fun i => ?_)
    rw [h.gradMean_apply hMP hd]
    exact hA y hy i
  · have hdiff : ∀ i, ContDiff ℝ ∞ (kernelMean X.χ (l • 1) fun y => X.F y i) := fun i =>
      contDiff_mean h.adm.bump_χ (posDef_smul_one h.l_pos).det_pos.ne'
        (integrable_partial_Φ X i)
    set N := ‖y - y'‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have hi : ∀ i, (vecGrad X.meanPot (intVec z + y) - vecGrad X.meanPot (intVec z + y')) i ^ 2 ≤
        (d * B * N) ^ 2 := fun i => by
      rw [Pi.sub_apply, h.gradMean_apply hMP hd, h.gradMean_apply hMP hd, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      set f := kernelMean X.χ (l • 1) (fun y => X.F y i) with hf
      have hfd : Differentiable ℝ f := (hdiff i).differentiable (by simp)
      have h1 := abs_sub_le_of_partial (f := fun w => f (intVec z + w)) (s := closedCell d)
        convex_closedCell (fun w _ => (differentiableAt_comp_add_left (intVec z)).2 (hfd _))
        hB0 (fun w hw j => by rw [fderiv_comp_add_left]; exact hB w hw i j) hy hy'
      exact h1
    have h2 : N ≤ eucDist y y' := norm_le_eucDist _ _
    have hdd : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
      exact_mod_cast Nat.le_self_pow two_ne_zero d
    have h3 := Real.sqrt_le_sqrt (vecNormSq_le_of_sq_le hi)
    rw [eucDist]
    refine h3.trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hB0) hN0)]
    calc √(d : ℝ) * (d * B * N) ≤ d * (d * B * eucDist y y') := by gcongr
      _ = d * (d * B) * eucDist y y' := by ring

theorem exists_residual (hMP : MeanPotential.Stmt) (hd : 2 ≤ d) {cR : ℝ} (hcR : 0 ≤ cR)
    (hRes : ∀ (z : Fin d → ℤ) (s₁ s₂ : ℝ),
        (∀ y ∈ closedCell d, √(vecNormSq (vecGrad X.meanPot (intVec z + y))) ≤ s₁) →
        (∀ y ∈ closedCell d, ∀ y' ∈ closedCell d, eucDist (vecGrad X.meanPot (intVec z + y))
          (vecGrad X.meanPot (intVec z + y')) ≤ s₂ * eucDist y y') → 0 ≤ s₂ →
        HasLipBound (X.residualMean z)
          (cR * Θ * (|X.Φ (intVec z) - X.meanPot (intVec z)| / r ^ 2 + s₁ / r + s₂)))
    (z : Fin d → ℤ) : ∃ R : ℝ, 0 ≤ R ∧ HasLipBound (X.residualMean z) R := by
  have hdiff : ∀ i, ContDiff ℝ ∞ (kernelMean X.χ (l • 1) fun y => X.F y i) := fun i =>
    contDiff_mean h.adm.bump_χ (posDef_smul_one h.l_pos).det_pos.ne' (integrable_partial_Φ X i)
  have hc : Continuous fun y : Vec d => (fun i : Fin d =>
      (kernelMean X.χ (l • 1) (fun y => X.F y i) (intVec z + y), fun j : Fin d =>
        fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.F y i) (intVec z + y) (Pi.single j 1))) := by
    refine continuous_pi fun i => Continuous.prodMk ?_ (continuous_pi fun j => ?_)
    · exact (hdiff i).continuous.comp (continuous_const.add continuous_id)
    · exact (((hdiff i).continuous_fderiv (by simp)).comp
        (continuous_const.add continuous_id)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := isCompact_closedCell.exists_bound_of_continuousOn hc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 fun i => by simp)
  have hA : ∀ y ∈ closedCell d, ∀ i,
      kernelMean X.χ (l • 1) (fun y => X.F y i) (intVec z + y) ^ 2 ≤ B ^ 2 := fun y hy i => by
    have h1 := (norm_fst_le _).trans ((norm_le_pi_norm _ i).trans (hB y hy))
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hD : ∀ y ∈ closedCell d, ∀ i j, |fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.F y i)
      (intVec z + y) (Pi.single j 1)| ≤ B := fun y hy i j =>
    (norm_le_pi_norm (fun j : Fin d => fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.F y i)
      (intVec z + y) (Pi.single j 1)) j).trans
      ((norm_snd_le _).trans ((norm_le_pi_norm _ i).trans (hB y hy)))
  refine ⟨_, ?_, h.residual_of_bounds hMP hd hRes z hB0 hA hD⟩
  have := h.Θ_nonneg
  have := h.r_pos
  positivity

/-- The square of the Lipschitz bound of the residual voltage. -/
theorem sq_residual_le {cR k g t a : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g) (ht : 0 ≤ t)
    (ha0 : 0 ≤ a) (ha : a ≤ l * √g) :
    (cR * Θ * (a / r ^ 2 + √(d * (k * t)) / r + d * (d * (√(k * t) / l)))) ^ 2 ≤
      2 * cR ^ 2 * (1 + (d + d ^ 2) ^ 2 * k) * Θ ^ 2 / U * (g + t) := by
  have hr := h.r_pos
  have hl := h.l_pos
  have hU := h.U_pos
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  have h1 : √U ≤ l := (Real.sqrt_le_sqrt h.U_le).trans_eq (Real.sqrt_sq hl.le)
  have h2 : √U * l ≤ r := by
    have := Real.sqrt_le_sqrt h.le_r
    rwa [Real.sqrt_mul hU.le, Real.sqrt_sq hl.le, Real.sqrt_sq hr.le] at this
  have h3 : √U ≤ r := (le_mul_of_one_le_right hsU.le h.one_le_l).trans h2
  have h4 : l / r ^ 2 ≤ 1 / √U := by
    rw [div_le_div_iff₀ (pow_pos hr 2) hsU, one_mul, mul_comm, sq]
    exact h2.trans (le_mul_of_one_le_left hr.le h.one_le_r)
  have hdd : √(d : ℝ) ≤ d := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
    exact_mod_cast Nat.le_self_pow two_ne_zero d
  set w := √(k * t) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have T1 : a / r ^ 2 ≤ √g / √U := by
    calc a / r ^ 2 ≤ l * √g / r ^ 2 := by gcongr
      _ = l / r ^ 2 * √g := by ring
      _ ≤ 1 / √U * √g := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = _ := by ring
  have T2 : √(d * (k * t)) / r ≤ d * w / √U := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]
    exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg d) hw0)
      (mul_le_mul_of_nonneg_right hdd hw0) hsU h3
  have T3 : d * (d * (w / l)) ≤ d ^ 2 * w / √U := by
    have : w / l ≤ w / √U := div_le_div_of_nonneg_left hw0 hsU h1
    calc d * (d * (w / l)) ≤ d * (d * (w / √U)) := by gcongr
      _ = _ := by ring
  have hsum : a / r ^ 2 + √(d * (k * t)) / r + d * (d * (w / l)) ≤
      (√g + (d + d ^ 2) * w) / √U := by
    refine (add_le_add (add_le_add T1 T2) T3).trans_eq ?_
    ring
  have hsum0 : 0 ≤ a / r ^ 2 + √(d * (k * t)) / r + d * (d * (w / l)) := by positivity
  have hsq : (a / r ^ 2 + √(d * (k * t)) / r + d * (d * (w / l))) ^ 2 ≤
      2 * (1 + (d + d ^ 2) ^ 2 * k) * (g + t) / U := by
    refine (pow_le_pow_left₀ hsum0 hsum 2).trans ?_
    rw [div_pow, Real.sq_sqrt hU.le]
    refine div_le_div_of_nonneg_right (add_sq_le.trans ?_) hU.le
    rw [Real.sq_sqrt hg, mul_pow, hw, Real.sq_sqrt (mul_nonneg hk ht), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h5 : 0 ≤ (d + d ^ 2 : ℝ) ^ 2 * k := mul_nonneg (sq_nonneg _) hk
    nlinarith [mul_nonneg h5 hg]
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq ?_
  ring

/-- The area norm of the voltage of the closing (b) on one cell. -/
theorem areaNormSq_voltage_le (z : Fin d → ℤ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y ∈ closedCell d, ∀ i,
      |fderiv ℝ X.meanPot (intVec z + y) (Pi.single i 1)| ≤ A)
    (hPd : Differentiable ℝ X.meanPot) :
    areaNormSq (cellVolt (X.voltage X.meanPot) z : Terminal d n → ℝ) ≤
      3 * Θ ^ 2 * (oscVar X.a X.v z +
        2 * d * (X.Φ (intVec z) - X.meanPot (intVec z)) ^ 2 + 2 * d * (d * A) ^ 2) := by
  set e₂ := X.Φ (intVec z) - X.meanPot (intVec z) with he₂
  set e₁ : Terminal d n → ℝ := fun a =>
    X.v (glue z a) - vecDot X.a (glue z a).point - X.Φ (intVec z) with he₁
  have hω : 0 ≤ contactArea d n := (contactArea_pos d n).le
  have hpt : ∀ a : Terminal d n, contactArea d n * ‖cellVolt (X.voltage X.meanPot) z a‖ ^ 2 ≤
      3 * Θ ^ 2 * (contactArea d n * e₁ a ^ 2 + contactArea d n * e₂ ^ 2 +
        contactArea d n * (d * A) ^ 2) := by
    intro a
    have ha : a.point ∈ closedCell d := a.point_mem
    set e₃ := X.meanPot (intVec z) - X.meanPot (intVec z + a.point) with he₃
    have h3 : |e₃| ≤ d * A := by
      have h1 := abs_sub_le_of_partial (f := fun w => X.meanPot (intVec z + w))
        (s := closedCell d) convex_closedCell
        (fun w _ => (differentiableAt_comp_add_left (intVec z)).2 (hPd _)) hA0
        (fun w hw j => by rw [fderiv_comp_add_left]; exact hA w hw j) (a := 0) (b := a.point)
        (fun i => by simp) ha
      rw [add_zero, zero_sub, norm_neg] at h1
      refine h1.trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg d) hA0) ?_)
      exact (norm_le_half_of_mem ha).trans (by norm_num)
    have e : cellVolt (X.voltage X.meanPot) z a =
        X.θbar (intVec z + a.point) * (e₁ a + e₂ + e₃) := by
      simp only [cellVolt, CutData.voltage, he₁, he₂, he₃, glue_point]
      ring
    have hθ : |X.θbar (intVec z + a.point)| ≤ Θ := abs_bar_le h.smooth h.adm.bump_ρ _
    have h4 : (e₁ a + e₂ + e₃) ^ 2 ≤ 3 * (e₁ a ^ 2 + e₂ ^ 2 + (d * A) ^ 2) := by
      have h5 : e₃ ^ 2 ≤ (d * A) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      nlinarith [sq_nonneg (e₁ a - e₂), sq_nonneg (e₁ a - e₃), sq_nonneg (e₂ - e₃)]
    have h6 : X.θbar (intVec z + a.point) ^ 2 ≤ Θ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    have h7 := mul_le_mul h6 h4 (sq_nonneg _) (sq_nonneg Θ)
    rw [Real.norm_eq_abs, sq_abs, e, mul_pow]
    refine (mul_le_mul_of_nonneg_left h7 hω).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun a _ => hpt a).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_contactArea]
  have ho : ∑ a : Terminal d n, contactArea d n * e₁ a ^ 2 = oscVar X.a X.v z := by
    unfold oscVar areaNormSq
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [ho]

end CellData

/-- The three bounds of one cell. -/
theorem exists_cell_bounds (hMP : MeanPotential.Stmt) (d : ℕ) (hd : 2 ≤ d) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (X : CutData d n 0) (l r U Θ : ℝ) (G : Vec d → ℝ≥0∞),
    CellData X l r U Θ M G → ∀ z : Fin d → ℤ,
      (∃ R : ℝ, 0 ≤ R ∧ HasLipBound (X.residualMean z) R ∧
        ENNReal.ofReal (X.cellError z R) ≤ ENNReal.ofReal (C * Θ ^ 2 / U) *
          (segAvg X.χ l G (intVec z) + faceInt n X.χ l G z + boxAvg l G (intVec z))) ∧
      ENNReal.ofReal ((U * r ^ 2)⁻¹ *
          areaNormSq (cellVolt (X.voltage X.meanPot) z : Terminal d n → ℝ)) ≤
        ENNReal.ofReal (C * Θ ^ 2 / U) * (ENNReal.ofReal (oscVar X.a X.v z) +
          segAvg X.χ l G (intVec z) + boxAvg l G (intVec z)) ∧
      ENNReal.ofReal (vecNormSq (vecGrad X.meanPot (intVec z)) +
          vecNormSq (X.meanFlux (intVec z))) ≤
        ENNReal.ofReal C * boxAvg l G (intVec z) := by
  obtain ⟨cF, hcF, hFace⟩ := FaceValues.proof d (by omega)
  obtain ⟨cR, hcR, hRes⟩ := ResidualVoltage.proof d hd
  set k : ℝ := (4 ^ d * M) ^ 2 with hk
  have hk0 : 0 ≤ k := sq_nonneg _
  set c₃ : ℝ := cF * 8 * d ^ 3 * k with hc₃
  set c₄ : ℝ := 2 * cR ^ 2 * (1 + (d + d ^ 2) ^ 2 * k) with hc₄
  set c₅ : ℝ := 3 * (1 + 2 * d + 2 * d ^ 3 * k) with hc₅
  set c₆ : ℝ := 2 * d * k with hc₆
  have h3 : 0 ≤ c₃ := by positivity
  have h4 : 0 ≤ c₄ := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hk0))
  have h5 : 0 ≤ c₅ := by positivity
  have h6 : 0 ≤ c₆ := by positivity
  set C : ℝ := 1 + 5 * d + c₃ + c₄ + c₅ + c₆ with hC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, hC1, fun n X l r U Θ G h z => ?_⟩
  have hU := h.U_pos
  have hr := h.r_pos
  have hΘ := h.Θ_nonneg
  have hC0 : 0 < C * Θ ^ 2 / U := by
    have : 0 < Θ := zero_lt_one.trans_le h.one_le_Θ
    positivity
  have hne : ENNReal.ofReal (C * Θ ^ 2 / U) ≠ 0 := (ENNReal.ofReal_pos.2 hC0).ne'
  have hRes' := fun z => ((hRes n 0 X h.adm r Θ z hr hΘ h.smooth).2)
  -- a coefficient below the common one
  have hco : ∀ c : ℝ, c ≤ C → ENNReal.ofReal (c * Θ ^ 2 / U) ≤
      ENNReal.ofReal (C * Θ ^ 2 / U) := fun c hc => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hU.le)
  by_cases htop : segAvg X.χ l G (intVec z) = ⊤ ∨ boxAvg l G (intVec z) = ⊤
  · obtain ⟨R, hR0, hR⟩ := h.exists_residual hMP hd hcR hRes' z
    have e1 : ∀ a : ℝ≥0∞, segAvg X.χ l G (intVec z) + a + boxAvg l G (intVec z) = ⊤ := by
      intro a
      rcases htop with h0 | h0 <;> simp [h0]
    refine ⟨⟨R, hR0, hR, ?_⟩, ?_, ?_⟩
    · rw [e1, ENNReal.mul_top hne]
      exact le_top
    · rw [add_assoc (ENNReal.ofReal _)]
      have e2 : segAvg X.χ l G (intVec z) + boxAvg l G (intVec z) = ⊤ := by
        rcases htop with h0 | h0 <;> simp [h0]
      rw [e2, add_top, ENNReal.mul_top hne]
      exact le_top
    · rcases eq_or_ne (boxAvg l G (intVec z)) ⊤ with h0 | h0
      · rw [h0, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
        exact le_top
      · set t := (boxAvg l G (intVec z)).toReal with ht
        have hT : boxAvg l G (intVec z) ≤ ENNReal.ofReal t := (ENNReal.ofReal_toReal h0).ge
        have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
        have e3 : ENNReal.ofReal t = boxAvg l G (intVec z) := ENNReal.ofReal_toReal h0
        rw [← e3, ← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0c : (0 : Vec d) ∈ closedCell d := fun i => by simp
        have a1 : vecNormSq (vecGrad X.meanPot (intVec z)) ≤ d * (k * t) := by
          refine vecNormSq_le_of_sq_le fun i => ?_
          have := h.sq_mean_le (measurable_partial_Φ X i) (h.F_bound i) ht0 hT h0c
          rw [add_zero] at this
          rwa [h.gradMean_apply hMP hd]
        have a2 : vecNormSq (X.meanFlux (intVec z)) ≤ d * (k * t) := by
          refine vecNormSq_le_of_sq_le fun i => ?_
          have := h.sq_mean_le (h.continuous_J i).measurable (h.J_bound i) ht0 hT h0c
          rw [add_zero] at this
          rwa [h.meanFlux_apply]
        have a3 : c₆ * t ≤ C * t := mul_le_mul_of_nonneg_right (by linarith) ht0
        have e4 : c₆ * t = d * (k * t) + d * (k * t) := by rw [hc₆]; ring
        linarith
  rw [not_or] at htop
  obtain ⟨hs, hb⟩ := htop
  set g := (segAvg X.χ l G (intVec z)).toReal with hg
  set t := (boxAvg l G (intVec z)).toReal with ht
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have eg : ENNReal.ofReal g = segAvg X.χ l G (intVec z) := ENNReal.ofReal_toReal hs
  have et : ENNReal.ofReal t = boxAvg l G (intVec z) := ENNReal.ofReal_toReal hb
  have hl := h.l_pos
  have hPF : ∀ y ∈ closedCell d, ∀ i,
      kernelMean X.χ (l • 1) (fun y => X.F y i) (intVec z + y) ^ 2 ≤ k * t :=
    fun y hy i => h.sq_mean_le (measurable_partial_Φ X i) (h.F_bound i) ht0 et.ge hy
  have hPJ : ∀ y ∈ closedCell d, ∀ i,
      kernelMean X.χ (l • 1) (fun y => X.J y i) (intVec z + y) ^ 2 ≤ k * t :=
    fun y hy i => h.sq_mean_le (h.continuous_J i).measurable (h.J_bound i) ht0 et.ge hy
  have hDF : ∀ y ∈ closedCell d, ∀ i j, |fderiv ℝ (kernelMean X.χ (l • 1) fun y => X.F y i)
      (intVec z + y) (Pi.single j 1)| ≤ √(k * t) / l := by
    intro y hy i j
    have h1 := h.sq_fderiv_mean_le (measurable_partial_Φ X i) (integrable_partial_Φ X i)
      (h.F_bound i) ht0 et.ge hy j
    have h2 := Real.abs_le_sqrt h1
    rwa [Real.sqrt_div (mul_nonneg hk0 ht0), Real.sqrt_sq hl.le] at h2
  have hpot : (X.Φ (intVec z) - X.meanPot (intVec z)) ^ 2 ≤ l ^ 2 * g := by
    have h1 := h.sq_potential_le hMP hd (intVec z)
    rw [← eg, ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hg0)] at h1
    have e : X.termPot none (intVec z) = X.Φ (intVec z) - X.meanPot (intVec z) := rfl
    rwa [e] at h1
  have hpot' : |X.Φ (intVec z) - X.meanPot (intVec z)| ≤ l * √g := by
    have h1 := Real.abs_le_sqrt hpot
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le] at h1
  have h0c : (0 : Vec d) ∈ closedCell d := fun i => by simp
  refine ⟨?_, ?_, ?_⟩
  · have hR := h.residual_of_bounds hMP hd hRes' z (B := √(k * t) / l) (by positivity) hPF hDF
    set R := cR * Θ * (|X.Φ (intVec z) - X.meanPot (intVec z)| / r ^ 2 + √(d * (k * t)) / r +
      d * (d * (√(k * t) / l))) with hRdef
    have hR0 : 0 ≤ R := by positivity
    refine ⟨R, hR0, hR, ?_⟩
    have T1 := h.potTerm_le hMP hd (intVec z)
    have T2 := h.faceTerm_le hMP hd z
    have T3 := h.smoothedTerm_le hcF (fun V z hV => hFace n V z hV) z ht0 et.ge
    have T4 := h.sq_residual_le (cR := cR) hk0 hg0 ht0 (abs_nonneg _) hpot'
    rw [← hRdef] at T4
    set S1 := segAvg X.χ l G (intVec z) with hS1
    set S2 := faceInt n X.χ l G z with hS2
    set S3 := boxAvg l G (intVec z) with hS3
    set Sig := S1 + S2 + S3 with hSig
    have le1 : S1 ≤ Sig := le_add_right (le_add_right le_rfl)
    have le2 : S2 ≤ Sig := le_add_right (le_add_left le_rfl)
    have le3 : S3 ≤ Sig := le_add_left le_rfl
    have P1 : ENNReal.ofReal (X.termPot none (intVec z) ^ 2 *
        vecNormSq (vecGrad X.θ (intVec z))) ≤ ENNReal.ofReal (d * Θ ^ 2 / U) * Sig :=
      T1.trans (mul_le_mul_right le1 _)
    have P2 : ENNReal.ofReal (currentNormSq fun a : Terminal d n =>
        faceFlux (X.termField none) z a) ≤ ENNReal.ofReal (4 * d * Θ ^ 2 / U) * Sig :=
      T2.trans (mul_le_mul_right le2 _)
    have P3 : ENNReal.ofReal (currentNormSq fun a : Terminal d n =>
        faceFlux (fun y => X.θ y • X.meanFlux y) z a -
          flatCurrent (X.θ (intVec z) • X.meanFlux (intVec z)) a) ≤
        ENNReal.ofReal (c₃ * Θ ^ 2 / U) * Sig := by
      refine le_trans ?_ (mul_le_mul_right le3 _)
      rw [← et, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg h3 (sq_nonneg _)) hU.le)]
      refine ENNReal.ofReal_le_ofReal (T3.trans_eq ?_)
      rw [hc₃, hk]
      ring
    have P4 : ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (c₄ * Θ ^ 2 / U) * Sig := by
      have le4 : S1 + S3 ≤ Sig := add_le_add (le_add_right le_rfl) le_rfl
      refine le_trans ?_ (mul_le_mul_right le4 _)
      rw [← eg, ← et, ← ENNReal.ofReal_add hg0 ht0,
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg h4 (sq_nonneg _)) hU.le)]
      exact ENNReal.ofReal_le_ofReal T4
    have esum : X.cellError z R =
        X.termPot none (intVec z) ^ 2 * vecNormSq (vecGrad X.θ (intVec z)) +
        currentNormSq (fun a : Terminal d n => faceFlux (X.termField none) z a) +
        currentNormSq (fun a : Terminal d n => faceFlux (fun y => X.θ y • X.meanFlux y) z a -
          flatCurrent (X.θ (intVec z) • X.meanFlux (intVec z)) a) + R ^ 2 := by
      simp [CutData.cellError]
    have hcn : ∀ f : Terminal d n → ℝ, 0 ≤ currentNormSq f := fun f =>
      Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le
    have n1 : 0 ≤ X.termPot none (intVec z) ^ 2 * vecNormSq (vecGrad X.θ (intVec z)) :=
      mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    rw [esum, ENNReal.ofReal_add (add_nonneg (add_nonneg n1 (hcn _)) (hcn _)) (sq_nonneg _),
      ENNReal.ofReal_add (add_nonneg n1 (hcn _)) (hcn _), ENNReal.ofReal_add n1 (hcn _)]
    refine (add_le_add (add_le_add (add_le_add P1 P2) P3) P4).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    refine mul_le_mul_left ?_ _
    have q : ∀ c : ℝ, 0 ≤ c → 0 ≤ c * Θ ^ 2 / U := fun c hc =>
      div_nonneg (mul_nonneg hc (sq_nonneg _)) hU.le
    rw [← ENNReal.ofReal_add (q _ hd0) (q _ (by positivity)),
      ← ENNReal.ofReal_add (add_nonneg (q _ hd0) (q _ (by positivity))) (q _ h3),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (q _ hd0) (q _ (by positivity))) (q _ h3))
        (q _ h4)]
    have e : d * Θ ^ 2 / U + 4 * d * Θ ^ 2 / U + c₃ * Θ ^ 2 / U + c₄ * Θ ^ 2 / U =
        (5 * d + c₃ + c₄) * Θ ^ 2 / U := by ring
    rw [e]
    exact hco _ (by linarith)
  · have hPd : Differentiable ℝ X.meanPot := by
      rw [h.meanPot_eq]
      exact (contDiff_mean h.adm.bump_χ (posDef_smul_one hl).det_pos.ne'
        (lipschitz_Φ X).continuous.locallyIntegrable).differentiable (by simp)
    have hA : ∀ y ∈ closedCell d, ∀ i,
        |fderiv ℝ X.meanPot (intVec z + y) (Pi.single i 1)| ≤ √(k * t) := by
      intro y hy i
      have e : fderiv ℝ X.meanPot (intVec z + y) (Pi.single i 1) =
          vecGrad X.meanPot (intVec z + y) i := rfl
      rw [e, h.gradMean_apply hMP hd]
      exact Real.abs_le_sqrt (hPF y hy i)
    have h1 := h.areaNormSq_voltage_le z (Real.sqrt_nonneg _) hA hPd
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hk0 ht0)] at h1
    set o := oscVar X.a X.v z with ho
    have ho0 : 0 ≤ o := Finset.sum_nonneg fun a _ =>
      mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
    rw [← eg, ← et, ← ENNReal.ofReal_add ho0 hg0, ← ENNReal.ofReal_add (add_nonneg ho0 hg0) ht0,
      ← ENNReal.ofReal_mul hC0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : 1 ≤ r ^ 2 := one_le_pow₀ h.one_le_r
    have hUr : 0 < U * r ^ 2 := mul_pos hU (pow_pos hr 2)
    have hlr : l ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hl.le h.l_le_r 2
    have key : 3 * Θ ^ 2 * (o + 2 * d * (X.Φ (intVec z) - X.meanPot (intVec z)) ^ 2 +
        2 * d * (d ^ 2 * (k * t))) ≤ r ^ 2 * (c₅ * Θ ^ 2 * (o + g + t)) := by
      have a1 : (X.Φ (intVec z) - X.meanPot (intVec z)) ^ 2 ≤ r ^ 2 * g :=
        hpot.trans (mul_le_mul_of_nonneg_right hlr hg0)
      have a2 : o ≤ r ^ 2 * o := le_mul_of_one_le_left ho0 hr1
      have a3 : t ≤ r ^ 2 * t := le_mul_of_one_le_left ht0 hr1
      have a4 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 2 * d)
      have a5 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 2 * d ^ 3 * k)
      have e1 : 2 * d * (d ^ 2 * (k * t)) = 2 * d ^ 3 * k * t := by ring
      have a6 : o + 2 * d * (X.Φ (intVec z) - X.meanPot (intVec z)) ^ 2 +
          2 * d * (d ^ 2 * (k * t)) ≤
          r ^ 2 * ((1 + 2 * d + 2 * d ^ 3 * k) * (o + g + t)) := by
        have p : 0 ≤ r ^ 2 * (2 * d * (o + t) + (1 + 2 * d ^ 3 * k) * g + 2 * d ^ 3 * k * o + t)
          := by
          have : 0 ≤ 2 * (d : ℝ) ^ 3 * k := by positivity
          positivity
        rw [e1]
        linear_combination a2 + a4 + a5 + p
      have := mul_le_mul_of_nonneg_left a6 (by positivity : (0 : ℝ) ≤ 3 * Θ ^ 2)
      refine this.trans_eq ?_
      rw [hc₅]
      ring
    have hc5 : c₅ ≤ C := by linarith
    rw [inv_mul_le_iff₀ hUr]
    refine h1.trans (key.trans ?_)
    have e : U * r ^ 2 * (C * Θ ^ 2 / U * (o + g + t)) =
        r ^ 2 * (C * Θ ^ 2 * (o + g + t)) := by
      field_simp
    rw [e]
    gcongr
  · rw [← et, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : vecNormSq (vecGrad X.meanPot (intVec z)) ≤ d * (k * t) := by
      refine vecNormSq_le_of_sq_le fun i => ?_
      have := hPF 0 h0c i
      rw [add_zero] at this
      rwa [h.gradMean_apply hMP hd]
    have a2 : vecNormSq (X.meanFlux (intVec z)) ≤ d * (k * t) := by
      refine vecNormSq_le_of_sq_le fun i => ?_
      have := hPJ 0 h0c i
      rw [add_zero] at this
      rwa [h.meanFlux_apply]
    have a3 : c₆ * t ≤ C * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    have e4 : c₆ * t = d * (k * t) + d * (k * t) := by rw [hc₆]; ring
    linarith

end HDHC.K9
