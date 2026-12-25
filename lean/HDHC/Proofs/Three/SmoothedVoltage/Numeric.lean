module

public import HDHC.Proofs.Three.SmoothedVoltage.Sample
public import HDHC.Proofs.Three.SmoothedVoltage.Region

/-!
# The constants of the smoothing

`SmoothedVoltage.Stmt` (node AC17; Theorem `th:ac17`, steps 2, 3, 5 and the mass of step 7): the
probability of the exceptional sets, the box in which the weights are controlled, and the powers of
`2K` and `T` in the two bounds.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace HDHC.H10

open CompactK2 CompactK10

variable {d n : ℕ}

/-- The good event from three exceptional sets and an almost sure property. -/
theorem exists_good {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {P₁ P₂ P₄ : Ω → Prop}
    {B : Set Ω} {b₁ b₂ b₃ : ℝ≥0∞} (h₁ : Q {x | ¬ P₁ x} ≤ b₁) (h₂ : Q {x | ¬ P₂ x} ≤ b₂)
    (h₃ : Q B ≤ b₃) (h₄ : ∀ᵐ x ∂Q, P₄ x) :
    ∃ good : Set Ω, MeasurableSet good ∧ Q goodᶜ ≤ b₁ + b₂ + b₃ ∧
      ∀ x ∈ good, P₁ x ∧ P₂ x ∧ x ∉ B ∧ P₄ x := by
  set bad := {x | ¬ P₁ x} ∪ {x | ¬ P₂ x} ∪ B ∪ {x | ¬ P₄ x} with hbad
  refine ⟨(toMeasurable Q bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun x hx => ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    have h0 : Q {x | ¬ P₄ x} = 0 := h₄
    refine (measure_union_le _ _).trans ?_
    rw [h0, add_zero]
    refine (measure_union_le _ _).trans (add_le_add ?_ h₃)
    exact (measure_union_le _ _).trans (add_le_add h₁ h₂)
  · have h : x ∉ bad := fun h => hx (subset_toMeasurable Q bad h)
    simp only [hbad, mem_union, not_or] at h
    exact ⟨not_not.1 h.1.1.1, not_not.1 h.1.1.2, h.1.2, not_not.1 h.2⟩

/-- The three probabilities against `(2K)^C T^{-w}`. -/
theorem prob_le {b U M w₀ t T C14 C15 cW q C : ℝ} (hb : 2 ≤ b) (hU : 1 ≤ U) (hM : 0 ≤ M)
    (hw : 0 ≤ w₀) (hUt : U ≤ t) (hT : T = (b * U) ^ M) (hT1 : 1 ≤ T) (hq : w₀ ≤ q)
    (h14 : 0 ≤ C14) (h15 : 0 ≤ C15) (hC : C14 + C15 + |cW| + M * w₀ + 2 ≤ C) :
    ENNReal.ofReal (b ^ C14 * t ^ (-(M * w₀))) + ENNReal.ofReal (b ^ C15 * t ^ (-(M * w₀))) +
      ENNReal.ofReal (b ^ cW * T ^ (-q)) ≤ ENNReal.ofReal (b ^ C * T ^ (-w₀)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hU0 : 0 < U := by linarith
  have ht0 : 0 < t := by linarith
  have hT0 : 0 < T := by linarith
  have hMw : 0 ≤ M * w₀ := mul_nonneg hM hw
  set Cm : ℝ := C14 + C15 + |cW| + M * w₀ with hCm
  have h1 : t ^ (-(M * w₀)) ≤ b ^ (M * w₀) * T ^ (-w₀) := by
    have e : b ^ (M * w₀) * T ^ (-w₀) = U ^ (-(M * w₀)) := by
      rw [hT, ← Real.rpow_mul (by positivity), Real.mul_rpow hb0.le hU0.le, ← mul_assoc,
        ← Real.rpow_add hb0]
      rw [show M * w₀ + M * -w₀ = 0 by ring, Real.rpow_zero, one_mul]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hU0 hUt (by linarith)
  have hterm : ∀ a : ℝ, a + M * w₀ ≤ Cm → b ^ a * t ^ (-(M * w₀)) ≤ b ^ Cm * T ^ (-w₀) := by
    intro a ha
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hb0.le _)).trans ?_
    rw [← mul_assoc, ← Real.rpow_add hb0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb1 ha)
      (Real.rpow_nonneg hT0.le _)
  have h2 := hterm C14 (by rw [hCm]; linarith [abs_nonneg cW])
  have h3 := hterm C15 (by rw [hCm]; linarith [abs_nonneg cW])
  have h4 : b ^ cW * T ^ (-q) ≤ b ^ Cm * T ^ (-w₀) := by
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb1 ?_)
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) (Real.rpow_nonneg hT0.le _)
      (Real.rpow_nonneg hb0.le _)
    rw [hCm]
    linarith [le_abs_self cW]
  have h0 : ∀ a c : ℝ, 0 ≤ b ^ a * t ^ c := fun a c =>
    mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg ht0.le _)
  have h0' : 0 ≤ b ^ cW * T ^ (-q) :=
    mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hT0.le _)
  rw [← ENNReal.ofReal_add (h0 _ _) (h0 _ _), ← ENNReal.ofReal_add (add_nonneg (h0 _ _) (h0 _ _))
    h0']
  refine ENNReal.ofReal_le_ofReal ((add_le_add (add_le_add h2 h3) h4).trans ?_)
  have h5 : (4 : ℝ) ≤ b ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have h6 : b ^ (2 : ℝ) * b ^ Cm ≤ b ^ C := by
    rw [← Real.rpow_add hb0]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  have h7 : 0 ≤ b ^ Cm := Real.rpow_nonneg hb0.le _
  have h8 : 3 * b ^ Cm ≤ b ^ C :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) h7) h6
  have h9 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hT0.le (-w₀))
  linarith

/-- The number of cells of the box in which the weights are controlled. -/
theorem card_region {d k R : ℕ} {T K M' q N : ℝ} (hT : 2 ≤ T) (hK : 1 ≤ K) (hM' : 0 ≤ M')
    (hq : 0 ≤ q) (hR : (R : ℝ) ≤ T ^ M' + (3 + d) * N + k + 4) (hN : N ≤ T ^ q)
    (z : Fin d → ℤ) :
    ((latticeBox R z).card : ℝ) ≤
      (2 * K * T) ^ (max 1 (d * (M' + q + 2 * (d + k) + 17))) := by
  set Q : ℝ := M' + q + 2 * (d + k) + 17 with hQ
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 : (2 * R + 1 : ℝ) ≤ T ^ Q := by
    set W := T ^ (M' + q) with hW
    have hW1 : 1 ≤ W := Real.one_le_rpow hT1 (by linarith)
    have h2 : T ^ M' ≤ W := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have h3 : T ^ q ≤ W := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have h4 : (2 * R + 1 : ℝ) ≤ (2 * d + 2 * k + 17) * W := by
      have h5 : (3 + d : ℝ) * N ≤ (3 + d) * W :=
        mul_le_mul_of_nonneg_left (hN.trans h3) (by positivity)
      have h6 : (2 * k + 9 : ℝ) ≤ (2 * k + 9) * W :=
        le_mul_of_one_le_right (by positivity) hW1
      nlinarith
    have h7 : (2 * d + 2 * k + 17 : ℝ) ≤ T ^ (2 * (d + k) + 17 : ℝ) := by
      refine le_trans ?_ (self_le_rpow (b := T) (by positivity) hT)
      exact le_of_eq (by ring)
    refine h4.trans ((mul_le_mul_of_nonneg_right h7 (by positivity)).trans_eq ?_)
    rw [hW, ← Real.rpow_add hT0, hQ]
    congr 1
    ring
  have h2 : T ≤ 2 * K * T := le_mul_of_one_le_left hT0.le (by linarith)
  rw [WalkW7.card_latticeBox]
  push_cast
  calc (2 * (R : ℝ) + 1) ^ d ≤ (T ^ Q) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    _ = T ^ (d * Q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, mul_comm]
    _ ≤ (2 * K * T) ^ (d * Q) :=
        Real.rpow_le_rpow hT0.le h2 (mul_nonneg (Nat.cast_nonneg d) hQ0)
    _ ≤ (2 * K * T) ^ (max 1 (d * Q)) :=
        Real.rpow_le_rpow_of_exponent_le (hT1.trans h2) (le_max_right _ _)

/-- The radius of the ball that contains the region of C14 and C15. -/
theorem radius_lt {d : ℕ} {X M M' q a N : ℝ} (hX : 2 ≤ X) (hd : 1 ≤ d) (hM : 0 ≤ M)
    (hM' : 0 ≤ M') (hq : 0 ≤ q) (ha : 0 ≤ a) (hN : N ≤ X ^ q) :
    d * ((X ^ M) ^ M' + a * N) < X ^ (q + M * M' + d * a + d + 2) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set W := X ^ (q + M * M') with hW
  have hMM : 0 ≤ M * M' := mul_nonneg hM hM'
  have hW1 : 1 ≤ W := Real.one_le_rpow hX1 (by linarith)
  have h2 : (X ^ M) ^ M' ≤ W := by
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h3 : N ≤ W := hN.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have h4 : d * ((X ^ M) ^ M' + a * N) ≤ (d * a + d) * W := by
    have h5 := mul_le_mul_of_nonneg_left h3 ha
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h5) (Nat.cast_nonneg (α := ℝ) d)
    refine h6.trans_eq ?_
    ring
  have h7 : (d * a + d : ℝ) ≤ X ^ (d * a + d : ℝ) := self_le_rpow (by positivity) hX
  have h8 : X ^ (d * a + d : ℝ) * W < X ^ (q + M * M' + d * a + d + 2) := by
    rw [hW, ← Real.rpow_add hX0]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  exact (h4.trans (mul_le_mul_of_nonneg_right h7 (by positivity))).trans_lt h8

/-- The loss of the interpolation and of the area oscillation. -/
theorem loss_sq {cI cA h : ℝ} (hcI : 0 ≤ cI) (hcA : 0 ≤ cA) (hh : 1 ≤ h) :
    (cI * h ^ cI + 2 * √(cA * h ^ cA)) ^ 2 ≤ (cI + 2 * √cA) ^ 2 * h ^ (2 * cI + cA) := by
  have hh0 : 0 < h := by linarith
  have h1 : √(cA * h ^ cA) = √cA * h ^ (cA / 2) := by
    rw [Real.sqrt_mul hcA, Real.sqrt_eq_rpow (h ^ cA), ← Real.rpow_mul hh0.le]
    congr 2
    ring
  have h2 : h ^ cI ≤ h ^ (cI + cA / 2) :=
    Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  have h3 : h ^ (cA / 2) ≤ h ^ (cI + cA / 2) :=
    Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  have h4 : cI * h ^ cI + 2 * √(cA * h ^ cA) ≤ (cI + 2 * √cA) * h ^ (cI + cA / 2) := by
    rw [h1, add_mul, mul_assoc 2]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hcI)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
        zero_le_two)
  have h5 : 0 ≤ cI * h ^ cI + 2 * √(cA * h ^ cA) :=
    add_nonneg (mul_nonneg hcI (Real.rpow_nonneg hh0.le _))
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ h5 h4 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (h ^ _), ← Real.rpow_mul hh0.le]
  congr 2
  push_cast
  ring


/-- The absolute constant of the oscillation. -/
noncomputable def oscQ (d : ℕ) (C₁ C₂ cI cA Nd : ℝ) : ℝ :=
  3 * (144 * d ^ 8 * (1 + C₁ + C₂) ^ 2) *
    (supConst d * 3 ^ d + (cI + 2 * √cA) ^ 2 * 5 ^ d + 3 ^ d) * ((Nd + 2) * (3 ^ d + 1))

theorem oscQ_nonneg (d : ℕ) {C₁ C₂ cI cA Nd : ℝ} (h : 0 ≤ Nd) : 0 ≤ oscQ d C₁ C₂ cI cA Nd := by
  have h1 := supConst_nonneg d
  have h2 : (0 : ℝ) ≤ d ^ 8 := pow_nonneg (Nat.cast_nonneg d) _
  have h3 : (0 : ℝ) ≤ 3 ^ d := pow_nonneg zero_le_three _
  have h4 : (0 : ℝ) ≤ 5 ^ d := pow_nonneg (by norm_num) _
  unfold oscQ
  refine mul_nonneg (mul_nonneg (mul_nonneg zero_le_three
    (mul_nonneg (mul_nonneg (by norm_num) h2) (sq_nonneg _))) ?_)
    (mul_nonneg (by linarith) (by linarith))
  exact add_nonneg (add_nonneg (mul_nonneg h1 h3) (mul_nonneg (sq_nonneg _) h4)) h3

theorem massConst_nonneg (d : ℕ) {Cm : ℝ} (h : 0 ≤ Cm) : 0 ≤ massConst d Cm := by
  unfold massConst
  exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two h) (pow_nonneg zero_le_three _))
    (div_nonneg (Nat.cast_nonneg d) zero_le_two)

/-- The exponent of the interpolation loss. -/
theorem exists_eta {δ cI cA c₁ : ℝ} (hδ : 0 < δ) (hcI : 0 ≤ cI) (hcA : 0 ≤ cA) (hc₁ : 0 ≤ c₁) :
    ∃ η : ℝ, 0 < η ∧ η * (2 * cI + cA + c₁) ≤ δ / 2 := by
  have hden : 0 < 2 * (2 * cI + cA + c₁ + 1) := by linarith
  refine ⟨δ / (2 * (2 * cI + cA + c₁ + 1)), div_pos hδ hden, ?_⟩
  have h1 : δ / (2 * (2 * cI + cA + c₁ + 1)) * (2 * (2 * cI + cA + c₁ + 1)) = δ :=
    div_mul_cancel₀ δ hden.ne'
  have h2 := (div_pos hδ hden).le
  linarith

/-- The bound of the oscillation as powers of `2K` and `T`. -/
theorem osc_num {d : ℕ} {K T δ t h cI cA c₁ η C₁ C₂ κlev C14 C15 C Nd U r P : ℝ} (hK : 1 < K)
    (hT1 : 1 ≤ T) (hδ : 0 < δ) (ht0 : 0 < t) (htT : t ≤ T) (hh : h = T ^ η) (hh1 : 1 ≤ h)
    (hcI : 0 ≤ cI) (hcA : 0 ≤ cA) (hc₁ : 0 ≤ c₁) (hη : 0 ≤ η)
    (hηle : η * (2 * cI + cA + c₁) ≤ δ / 2) (hC14 : 0 ≤ C14) (hC15 : 0 ≤ C15) (hNd : 0 ≤ Nd)
    (hU : 0 < U) (hr : 0 < r) (hUS : U ≤ r ^ 2) (hP : 0 ≤ P)
    (hC : oscQ d C₁ C₂ cI cA Nd + 6 * κlev + C14 + C15 ≤ C) :
    oscConst d ((2 * K) ^ κlev) C₁ C₂ (cI * h ^ cI) (√(cA * h ^ cA)) *
      (Nd * ((2 * K) ^ C14 * t ^ (δ / 2) * U * ((1 + 3 ^ d) * P)) / r ^ 2 + P +
        (2 * K) ^ C15 * t ^ (δ / 2) * (r ^ 2 * U) * ((1 + 3 ^ d) * P) / r ^ 4) ≤
      (2 * K) ^ C * T ^ δ * P := by
  have h2K : 2 ≤ 2 * K := by linarith
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hT0 : 0 < T := by linarith
  have hh0 : 0 < h := by linarith
  set H : ℝ := (1 + 3 ^ d) * P with hH
  have hH0 : 0 ≤ H := mul_nonneg (by positivity) hP
  set B14 : ℝ := (2 * K) ^ C14 * t ^ (δ / 2) * U * H with hB14
  set B15 : ℝ := (2 * K) ^ C15 * t ^ (δ / 2) * (r ^ 2 * U) * H with hB15
  have hB140 : 0 ≤ B14 := by
    rw [hB14]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg ht0.le _)) hU.le) hH0
  have hB150 : 0 ≤ B15 := by
    rw [hB15]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg ht0.le _)) (mul_nonneg (sq_nonneg _) hU.le)) hH0
  set Q0 : ℝ := 3 * (144 * d ^ 8 * (1 + C₁ + C₂) ^ 2) *
    (supConst d * 3 ^ d + (cI + 2 * √cA) ^ 2 * 5 ^ d + 3 ^ d) with hQ0
  have hQ00 : 0 ≤ Q0 := by
    have := supConst_nonneg d
    rw [hQ0]
    positivity
  have hQeq : oscQ d C₁ C₂ cI cA Nd = Q0 * ((Nd + 2) * (3 ^ d + 1)) := rfl
  set Qc : ℝ := Q0 * ((Nd + 2) * (3 ^ d + 1)) with hQc
  have hQc0 : 0 ≤ Qc := by rw [hQc]; positivity
  rw [hQeq] at hC
  have hsum1 : Nd * B14 / r ^ 2 + P + B15 / r ^ 4 ≤
      ((Nd + 2) * (3 ^ d + 1)) * ((2 * K) ^ (C14 + C15) * T ^ (δ / 2) * P) := by
    set τ : ℝ := T ^ (δ / 2) with hτ
    have hτ1 : 1 ≤ τ := Real.one_le_rpow hT1 (half_pos hδ).le
    have htτ : t ^ (δ / 2) ≤ τ := Real.rpow_le_rpow ht0.le htT (half_pos hδ).le
    set Y : ℝ := (2 * K) ^ (C14 + C15) * τ with hY
    have hbig : 1 ≤ (2 * K) ^ (C14 + C15) := Real.one_le_rpow h2K1 (add_nonneg hC14 hC15)
    have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hbig hτ1
    have hY14 : (2 * K) ^ C14 * t ^ (δ / 2) ≤ Y :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)) htτ
        (Real.rpow_nonneg ht0.le _) (by positivity)
    have hY15 : (2 * K) ^ C15 * t ^ (δ / 2) ≤ Y :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)) htτ
        (Real.rpow_nonneg ht0.le _) (by positivity)
    have hYH : 0 ≤ Y * H := mul_nonneg (by linarith) hH0
    have h1 : B14 / r ^ 2 ≤ Y * H := by
      rw [div_le_iff₀ (by positivity), hB14]
      have h2 := mul_le_mul hY14 hUS hU.le (by linarith : 0 ≤ Y)
      refine (mul_le_mul_of_nonneg_right h2 hH0).trans_eq ?_
      ring
    have h3 : B15 / r ^ 4 ≤ Y * H := by
      rw [div_le_iff₀ (by positivity), hB15]
      have h4 : r ^ 2 * U ≤ r ^ 4 := by
        rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hUS (sq_nonneg _)
      have h2 := mul_le_mul hY15 h4 (mul_nonneg (sq_nonneg _) hU.le) (by linarith : 0 ≤ Y)
      refine (mul_le_mul_of_nonneg_right h2 hH0).trans_eq ?_
      ring
    have h5 : P ≤ Y * H := by
      have h6 : P ≤ H := by
        rw [hH]
        exact le_mul_of_one_le_left hP (le_add_of_nonneg_right (by positivity))
      exact h6.trans (le_mul_of_one_le_left hH0 hY1)
    have h7 : Nd * B14 / r ^ 2 ≤ Nd * (Y * H) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 hNd
    have e : ((Nd + 2) * (3 ^ d + 1)) * ((2 * K) ^ (C14 + C15) * τ * P) =
        Nd * (Y * H) + Y * H + Y * H := by
      rw [hY, hH]
      ring
    rw [e]
    exact add_le_add (add_le_add h7 h5) h3
  have hosc : oscConst d ((2 * K) ^ κlev) C₁ C₂ (cI * h ^ cI) (√(cA * h ^ cA)) ≤
      Q0 * ((2 * K) ^ (6 * κlev) * h ^ (2 * cI + cA)) := by
    have h1 := loss_sq hcI hcA hh1
    have hh2 : 1 ≤ h ^ (2 * cI + cA) := Real.one_le_rpow hh1 (by positivity)
    have h2 : supConst d * 3 ^ d + (cI * h ^ cI + 2 * √(cA * h ^ cA)) ^ 2 * 5 ^ d + 3 ^ d ≤
        (supConst d * 3 ^ d + (cI + 2 * √cA) ^ 2 * 5 ^ d + 3 ^ d) * h ^ (2 * cI + cA) := by
      have h3 : 0 ≤ supConst d * 3 ^ d := mul_nonneg (supConst_nonneg d) (by positivity)
      have h4 := le_mul_of_one_le_right h3 hh2
      have h5 := le_mul_of_one_le_right (show (0 : ℝ) ≤ 3 ^ d by positivity) hh2
      have h6 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 5 ^ d by positivity)
      linarith
    have h7 : cellConst d ((2 * K) ^ κlev) C₁ C₂ ^ 2 =
        (144 * d ^ 8 * (1 + C₁ + C₂) ^ 2) * (2 * K) ^ (6 * κlev) := by
      have e : (2 * K) ^ (6 * κlev) = ((2 * K) ^ κlev) ^ 6 := by
        rw [← Real.rpow_natCast ((2 * K) ^ κlev), ← Real.rpow_mul h2K0.le, mul_comm κlev]
        norm_num
      rw [e, cellConst]
      ring
    unfold oscConst
    rw [h7, hQ0]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    ring
  have hX14 : 0 ≤ Nd * B14 / r ^ 2 + P + B15 / r ^ 4 :=
    add_nonneg (add_nonneg (div_nonneg (mul_nonneg hNd hB140) (sq_nonneg _)) hP)
      (div_nonneg hB150 (by positivity))
  have hZ0 : 0 ≤ Q0 * ((2 * K) ^ (6 * κlev) * h ^ (2 * cI + cA)) :=
    mul_nonneg hQ00 (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hh0.le _))
  refine (mul_le_mul hosc hsum1 hX14 hZ0).trans ?_
  have hhT : h ^ (2 * cI + cA) * T ^ (δ / 2) ≤ T ^ δ := by
    rw [hh, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
    have h1 : η * (2 * cI + cA) ≤ η * (2 * cI + cA + c₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hη
    linarith
  have hKK : Qc * ((2 * K) ^ (6 * κlev) * (2 * K) ^ (C14 + C15)) ≤ (2 * K) ^ C := by
    have h1 : Qc ≤ (2 * K) ^ Qc := self_le_rpow hQc0 h2K
    refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg h2K0.le _))).trans ?_
    rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
    linarith
  have e : Q0 * ((2 * K) ^ (6 * κlev) * h ^ (2 * cI + cA)) *
        (((Nd + 2) * (3 ^ d + 1)) * ((2 * K) ^ (C14 + C15) * T ^ (δ / 2) * P)) =
      Qc * ((2 * K) ^ (6 * κlev) * (2 * K) ^ (C14 + C15)) *
        (h ^ (2 * cI + cA) * T ^ (δ / 2)) * P := by
    rw [hQc]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hKK hhT
    (mul_nonneg (Real.rpow_nonneg hh0.le _) (Real.rpow_nonneg hT0.le _))
    (Real.rpow_nonneg h2K0.le _)) hP

end HDHC.H10
