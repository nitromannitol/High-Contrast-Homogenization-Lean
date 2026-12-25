module

public import HDHC.Proofs.Compact.StartFirstMoment.Terms
public import HDHC.Proofs.Compact.TrialCost

/-!
# The trial of the starting case in one sample

Helpers for node C12: the local minimum is bounded by the cost of the correction of C10 with one
mean, a sum over the cells near the support of the cutoff.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K9

variable {d n : ℕ} {S : Type}

/-- The local minimum against a correction whose terms live on the cells of `T`. -/
theorem localMin_le_sum (F : Level d n S) (x : Sample d S) (θ : Vec d → ℝ) (b : BlockVec d)
    (r : ℝ) (x₀ : Vec d) (Γ : ℝ) (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ)
    (hcor : IsCorrection (cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))) y h)
    (T : Set (Fin d → ℤ))
    (hzero : ∀ z ∉ T, cellVolt y z = 0 ∧ h z = 0 ∧ θ (intVec z) = 0)
    (h0 : ∀ z : Fin d → ℤ, unitPrice F.U (F.field x z)
      (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) (flatCurrent (0 : Vec d)) = 0)
    (Q : (Fin d → ℤ) → ℝ≥0∞)
    (hQ : ∀ z ∈ T, loadPrice F x (fun p => θ p • b) y h z +
      ENNReal.ofReal (F.U * r ^ 2)⁻¹ * ENNReal.ofReal (areaNormSq (cellVolt y z)) ≤ Q z) :
    localMin F x r x₀ θ b Γ ≤ (volume (ellipsoid x₀ (r • F.A)))⁻¹ * ∑' z : T, Q z := by
  refine (localMin_le F x r x₀ θ b hcor).trans (mul_le_mul_right ?_ _)
  rw [loadCost, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, tsum_subtype T Q]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
    exact hQ z hz
  · obtain ⟨h1, h2, h3⟩ := hzero z hz
    have hv : cellFlatVolt (0 : Vec d) + cellVolt y z =
        (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) := by
      rw [h1, add_zero]
    have hw : flatCurrent (0 : Vec d) + h z =
        (flatCurrent (0 : Vec d) : Terminal d n → ℝ) := by
      rw [h2, add_zero]
    have ha : areaNormSq (cellVolt y z) = 0 := by
      rw [h1]
      simp [areaNormSq]
    rw [Set.indicator_of_notMem hz, loadPrice, h3, zero_smul, Prod.fst_zero, Prod.snd_zero,
      hv, hw, h0, ha]
    simp

/-- The load `-θ (PF, PJ)` at flat price. -/
theorem unitPrice_load_le (X : CutData d n 0) {U : ℝ} {A : CellMap d n} {W Θ : ℝ} (hW : 0 ≤ W)
    (h : ∀ p q : Vec d, unitPrice U A (cellFlatVolt p) (flatCurrent q) ≤
      W * (vecNormSq p + vecNormSq q)) (z : Vec d) (hθ : |X.θ z| ≤ Θ) :
    unitPrice U A (cellFlatVolt (X.load none z).1) (flatCurrent (X.load none z).2) ≤
      W * Θ ^ 2 * (vecNormSq (vecGrad X.meanPot z) + vecNormSq (X.meanFlux z)) := by
  have hsm : ∀ (t : ℝ) (v : Vec d), vecNormSq (t • v) = t ^ 2 * vecNormSq v := fun t v => by
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e1 : (X.load none z).1 = (-X.θ z) • vecGrad X.meanPot z := rfl
  have e2 : (X.load none z).2 = (-X.θ z) • X.meanFlux z := rfl
  have h2 : X.θ z ^ 2 ≤ Θ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have hn : 0 ≤ vecNormSq (vecGrad X.meanPot z) + vecNormSq (X.meanFlux z) :=
    add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  refine (h _ _).trans ?_
  rw [e1, e2, hsm, hsm, neg_sq, ← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hn) hW

/-- The terms of one cell against the majorant. -/
theorem cell_term_le {first second α γ w seg face box var zero : ℝ≥0∞} {err area load o : ℝ≥0∞}
    (hw : 1 ≤ w) (herr : err ≤ α * (seg + face + box)) (harea : area ≤ α * (o + seg + box))
    (ho : o ≤ var) (hload : load ≤ γ * (w * zero)) :
    first + second + w * err + area + load ≤
      first + second + α * (w * seg + w * face + w * box + w * var + w * seg + w * box) +
        γ * (w * zero) := by
  have h1 : w * err ≤ α * (w * seg + w * face + w * box) := by
    refine (mul_le_mul_right herr w).trans_eq ?_
    ring
  have h2 : area ≤ α * (w * var + w * seg + w * box) := by
    refine harea.trans (mul_le_mul_right ?_ α)
    exact add_le_add (add_le_add (ho.trans (le_mul_of_one_le_left' hw))
      (le_mul_of_one_le_left' hw)) (le_mul_of_one_le_left' hw)
  refine (add_le_add (add_le_add (add_le_add_right h1 _) h2) hload).trans_eq ?_
  ring

/-- The majorant keeps a uniform bound of the weighted mean of the variables of the cells. -/
theorem lintegral_mul_majorant_le [MeasurableSpace S] (F : Level d n S) (ρ : Vec d → ℝ)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) {Q : Measure (Sample d S)}
    {h : Sample d S → ℝ≥0∞} (hh : Measurable h)
    (hm : ∀ w, Measurable (cellVar F ρ b u₁ u₂ w)) {B : ℝ≥0∞}
    (hB : ∀ w, ∫⁻ x, h x * cellVar F ρ b u₁ u₂ w x ∂Q ≤ B) (p : Vec d) :
    ∫⁻ x, h x * majorant F ρ b u₁ u₂ x p ∂Q ≤ (1 + 5 ^ d) * 5 ^ d * B := by
  have e : ∀ x, h x * majorant F ρ b u₁ u₂ x p = (1 + 5 ^ d) *
      ∑ w ∈ latticeBox 2 (cellOf p), h x * cellVar F ρ b u₁ u₂ w x := fun x => by
    rw [majorant, mul_left_comm, Finset.mul_sum]
  simp only [e]
  have hmw : ∀ w, Measurable fun x => h x * cellVar F ρ b u₁ u₂ w x := fun w => hh.mul (hm w)
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun w _ => hmw w),
    lintegral_finsetSum _ fun w _ => hmw w]
  refine (mul_le_mul_right (Finset.sum_le_sum fun w _ => hB w) _).trans_eq ?_
  rw [Finset.sum_const, card_latticeBox_two, nsmul_eq_mul, mul_assoc]
  push_cast
  rfl

/-- The moment of the box average of a sum of variables over the cells nearby. -/
theorem lqNorm_boxAvg_sum_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q]
    (V : (Fin d → ℤ) → Ω → ℝ≥0∞) (hm : ∀ w, Measurable (V w)) (G : Ω → Vec d → ℝ≥0∞)
    (hG : ∀ x p, G x p = (1 + 5 ^ d) * ∑ w ∈ latticeBox 2 (cellOf p), V w x)
    (hmG : Measurable fun q : Ω × Vec d => G q.1 q.2) {q : ℝ} (hq : 1 ≤ q) {l : ℝ}
    (hl : 0 < l) {A : ℝ≥0∞} (hA : ∀ w, lqNorm q (V w) Q ≤ A) (z : Vec d) :
    lqNorm q (fun x => boxAvg l (G x) z) Q ≤ (1 + 5 ^ d) * 5 ^ d * A := by
  have := isProbabilityMeasure_boxMeasure (d := d) hl
  have hGp : ∀ p, lqNorm q (fun x => G x p) Q ≤ (1 + 5 ^ d) * 5 ^ d * A := by
    intro p
    have e : (fun x => G x p) = fun x => (1 + 5 ^ d) * ∑ w ∈ latticeBox 2 (cellOf p), V w x :=
      funext fun x => hG x p
    have hc : (1 + 5 ^ d : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩
    rw [e, LocalMin.lqNorm_const_mul (by linarith) hc, mul_assoc]
    refine mul_le_mul_right ((LocalMin.lqNorm_sum_le hq _ fun w _ => hm w).trans
      ((Finset.sum_le_sum fun w _ => hA w).trans_eq ?_)) _
    rw [Finset.sum_const, card_latticeBox_two, nsmul_eq_mul]
    push_cast
    rfl
  have hmb : Measurable (Function.uncurry fun (x : Ω) (w : Vec d) => G x (z - w)) := by
    have h1 : Measurable fun q : Ω × Vec d => (q.1, z - q.2) :=
      measurable_fst.prodMk (measurable_const.sub measurable_snd)
    exact hmG.comp h1
  exact lqNorm_average_le (Q := Q) (ν := boxMeasure d l) hq (G := fun x w => G x (z - w)) hmb
    fun w => hGp _

/-- The expected value of the majorant of one cell. -/
theorem lintegral_cellMajorant_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {p₁ p₂ S₆ Z : Ω → ℝ≥0∞} {α γ : ℝ≥0∞} (m₁ : AEMeasurable p₁ Q) (m₂ : AEMeasurable p₂ Q)
    (m₆ : Measurable S₆) (mZ : Measurable Z) :
    ∫⁻ x, p₁ x + p₂ x + α * S₆ x + γ * Z x ∂Q =
      ∫⁻ x, p₁ x ∂Q + ∫⁻ x, p₂ x ∂Q + α * ∫⁻ x, S₆ x ∂Q + γ * ∫⁻ x, Z x ∂Q := by
  have a12 : AEMeasurable (fun x => p₁ x + p₂ x) Q := m₁.add m₂
  have a6 : AEMeasurable (fun x => p₁ x + p₂ x + α * S₆ x) Q :=
    a12.add (m₆.const_mul α).aemeasurable
  rw [lintegral_add_left' a6, lintegral_add_left' a12, lintegral_add_left' m₁,
    lintegral_const_mul _ m₆, lintegral_const_mul _ mZ]

/-- The six terms of `S₆`. -/
theorem lintegral_six_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ f₆ : Ω → ℝ≥0∞} (m₁ : Measurable f₁) (m₂ : Measurable f₂)
    (m₃ : Measurable f₃) (m₄ : Measurable f₄) (m₅ : Measurable f₅) {c B : ℝ≥0∞}
    (i₁ : ∫⁻ x, f₁ x ∂Q ≤ B) (i₂ : ∫⁻ x, f₂ x ∂Q ≤ c * B) (i₃ : ∫⁻ x, f₃ x ∂Q ≤ B)
    (i₄ : ∫⁻ x, f₄ x ∂Q ≤ B) (i₅ : ∫⁻ x, f₅ x ∂Q ≤ B) (i₆ : ∫⁻ x, f₆ x ∂Q ≤ B) :
    ∫⁻ x, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x ∂Q ≤ (c + 5) * B := by
  have a2 : Measurable fun x => f₁ x + f₂ x := m₁.add m₂
  have a3 : Measurable fun x => f₁ x + f₂ x + f₃ x := a2.add m₃
  have a4 : Measurable fun x => f₁ x + f₂ x + f₃ x + f₄ x := a3.add m₄
  have a5 : Measurable fun x => f₁ x + f₂ x + f₃ x + f₄ x + f₅ x := a4.add m₅
  rw [lintegral_add_left a5, lintegral_add_left a4, lintegral_add_left a3,
    lintegral_add_left a2, lintegral_add_left m₁]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add i₁ i₂) i₃) i₄) i₅)
    i₆).trans_eq ?_
  ring

end HDHC.K9
