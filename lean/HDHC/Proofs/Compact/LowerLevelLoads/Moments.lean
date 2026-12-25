module

public import HDHC.Proofs.Compact.LowerLevelLoads.Pointwise

/-!
# Counts, norms and constants for the loads of a lower level

Helper of `LowerLevelLoads.Stmt` (node C3a): the number of cells on which the maximum of the weights
is taken, Hölder's inequality for the product of this maximum and the cost at the lower level, and
the collection of the constants into one loss.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

/-! ## Cells -/

variable {d : ℕ}

/-- The boxes around the cells that meet the ellipsoid of radius `Γ`. -/
theorem card_box_cells_le {L : Mat d} (hL : HasRadiusGE L 1) {Γ : ℝ} (hΓ : 0 < Γ) (x₁ : Vec d)
    (k : ℕ) (Z : Finset (Fin d → ℤ)) (hZ : ∀ z ∈ Z, z ∈ cellsMeeting (ellipsoid x₁ (Γ • L))) :
    ((Z.biUnion (latticeBox k)).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * k + 1 : ℝ) ^ d * (Γ + √d) ^ d) *
        volume (ellipsoid (0 : Vec d) L) := by
  have h1 := card_cells_le hL hΓ x₁ Z hZ
  have h2 := card_biUnion_latticeBox_le k Z
  have h3 : ((Z.biUnion (latticeBox k)).card : ℝ≥0∞) ≤
      (Z.card : ℝ≥0∞) * ENNReal.ofReal ((2 * k + 1 : ℝ) ^ d) := by
    have e : ENNReal.ofReal ((2 * k + 1 : ℝ) ^ d) = (((2 * k + 1) ^ d : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      push_cast
      rfl
    rw [e, ← Nat.cast_mul]
    exact Nat.cast_le.2 h2
  refine h3.trans ((mul_le_mul' h1 le_rfl).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (pow_nonneg (by positivity) _)]
  ring

/-- The constant `(2k+1)^d (Γ + √d)^d` is at most `(2k+1)^d (1 + √d)^d Γ^d` for `Γ ≥ 1`. -/
theorem box_const_le {Γ n₀ : ℝ} (hΓ : 1 ≤ Γ) (hn : 0 ≤ n₀) :
    n₀ * (Γ + √d) ^ d ≤ n₀ * (1 + √d) ^ d * Γ ^ d := by
  have h : Γ + √d ≤ (1 + √d) * Γ := by nlinarith [Real.sqrt_nonneg (d : ℝ)]
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (zero_le_one.trans hΓ) (Real.sqrt_nonneg _)) h _) hn

/-- The count of cells is polynomial in `2 K U`. -/
theorem card_box_cells_le_rpow {L : Mat d} (hL : HasRadiusGE L 1) {K U G e₁ p b : ℝ}
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hG : 0 ≤ G) (x₁ : Vec d) (k : ℕ) (Z : Finset (Fin d → ℤ))
    (hZ : ∀ z ∈ Z, z ∈ cellsMeeting (ellipsoid x₁ ((2 * K) ^ G • L)))
    (hop : opNorm L ≤ (2 * K) ^ e₁ * U ^ p)
    (hb1 : (2 * k + 1 : ℝ) ^ d * (1 + √d) ^ d * 2 ^ d + d * G + d * e₁ ≤ b)
    (hb2 : (d : ℝ) * p ≤ b) :
    ((Z.biUnion (latticeBox k)).card : ℝ) ≤ (2 * K * U) ^ b := by
  set Γ := (2 * K) ^ G with hΓdef
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hΓ : 1 ≤ Γ := Real.one_le_rpow h2K1 hG
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  set n₀ : ℝ := (2 * k + 1 : ℝ) ^ d with hn₀
  have hn : 0 ≤ n₀ := pow_nonneg (by positivity) _
  set cabs : ℝ := n₀ * (1 + √d) ^ d * 2 ^ d with hcabs
  have hcabs0 : 0 ≤ cabs :=
    mul_nonneg (mul_nonneg hn (pow_nonneg (by positivity) _)) (by positivity)
  have h0 : 0 ≤ opNorm L := norm_nonneg _
  have hKA0 : 0 ≤ n₀ * (Γ + √d) ^ d :=
    mul_nonneg hn (pow_nonneg (add_nonneg (zero_le_one.trans hΓ) (Real.sqrt_nonneg _)) _)
  have h2 : ((Z.biUnion (latticeBox k)).card : ℝ) ≤
      n₀ * (Γ + √d) ^ d * (2 * opNorm L) ^ d := by
    have h3 := (card_box_cells_le hL (lt_of_lt_of_le one_pos hΓ) x₁ k Z hZ).trans
      (mul_le_mul' le_rfl (volume_ellipsoid_le_opNorm L))
    rw [← hn₀, ← ENNReal.ofReal_mul hKA0, ← ENNReal.ofReal_natCast] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKA0 (pow_nonneg (by positivity) _))).1 h3
  have h4 : n₀ * (Γ + √d) ^ d ≤ n₀ * (1 + √d) ^ d * (2 * K) ^ (d * G) := by
    have h6 : Γ ^ d = (2 * K) ^ (d * G) := by
      rw [hΓdef, mul_comm (d : ℝ), Real.rpow_mul h2K0.le, Real.rpow_natCast]
    rw [← h6]
    exact box_const_le hΓ hn
  have h7 : (2 * opNorm L) ^ d ≤ 2 ^ d * ((2 * K) ^ (d * e₁) * U ^ (d * p)) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ h0 hop d).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast h2K0.le, ← Real.rpow_mul_natCast hU0,
      mul_comm e₁, mul_comm p]
  have h8 : cabs ≤ (2 * K) ^ cabs := CompactK2.le_two_mul_rpow hK hcabs0
  have hr : ∀ t : ℝ, 0 ≤ (2 * K) ^ t := fun t => Real.rpow_nonneg h2K0.le t
  refine h2.trans ((mul_le_mul h4 h7 (pow_nonneg (by positivity) _)
    (mul_nonneg (mul_nonneg hn (pow_nonneg (by positivity) _)) (hr _))).trans ?_)
  have e : n₀ * (1 + √d) ^ d * (2 * K) ^ (d * G) *
      (2 ^ d * ((2 * K) ^ (d * e₁) * U ^ (d * p))) =
      cabs * ((2 * K) ^ (d * G) * (2 * K) ^ (d * e₁)) * U ^ (d * p) := by
    rw [hcabs]
    ring
  rw [e, Real.mul_rpow h2K0.le hU0]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hU hb2) (Real.rpow_nonneg hU0 _) (hr _)
  refine (mul_le_mul_of_nonneg_right h8 (mul_nonneg (hr _) (hr _))).trans ?_
  rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
  exact Real.rpow_le_rpow_of_exponent_le h2K1 (by linarith)

/-! ## Norms -/

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

private theorem lqNorm_mul_le_two {q : ℝ} (hq : 0 < q) {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    lqNorm q (fun x => f x * g x) Q ≤ lqNorm (2 * q) f Q * lqNorm (2 * q) g Q := by
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q h22 (hf.pow_const q).aemeasurable
    (hg.pow_const q).aemeasurable
  have hpow : ∀ F : Ω → ℝ≥0∞, (fun x => (F x ^ q) ^ (2 : ℝ)) = fun x => F x ^ (2 * q) := by
    intro F
    funext x
    rw [← ENNReal.rpow_mul, mul_comm]
  simp only [Pi.mul_apply, hpow] at h
  unfold lqNorm
  have e : (fun x => (f x * g x) ^ q) = fun x => f x ^ q * g x ^ q := by
    funext x
    exact ENNReal.mul_rpow_of_nonneg _ _ hq.le
  rw [e]
  refine (ENNReal.rpow_le_rpow h (by positivity : (0 : ℝ) ≤ 1 / q)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  have e2 : 1 / (2 : ℝ) * (1 / q) = 1 / (2 * q) := by ring
  rw [e2]

private theorem lqNorm_add_const_le [IsProbabilityMeasure Q] {q : ℝ} (hq : 1 ≤ q)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (a : ℝ≥0∞) :
    lqNorm q (fun x => f x + a) Q ≤ lqNorm q f Q + a := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  refine (ENNReal.lintegral_Lp_add_le hf.aemeasurable aemeasurable_const hq).trans
    (add_le_add le_rfl (le_of_eq ?_))
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
    ENNReal.rpow_one]

/-- The norm of a variable that is bounded by `C Y (W + k)`. -/
theorem lqNorm_le_of_product [IsProbabilityMeasure Q] {q : ℝ} (hq : 1 ≤ q)
    {X Y W : Ω → ℝ≥0∞} (hY : Measurable Y) (hW : Measurable W) {C a b k : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hX : ∀ᵐ x ∂Q, X x ≤ ENNReal.ofReal C * (Y x * (W x + ENNReal.ofReal k)))
    (hYb : lqNorm (2 * q) Y Q ≤ ENNReal.ofReal a) (hWb : lqNorm (2 * q) W Q ≤ ENNReal.ofReal b) :
    lqNorm q X Q ≤ ENNReal.ofReal (C * a * (b + k)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have h2q : 1 ≤ 2 * q := by linarith
  refine (CompactK2.lqNorm_mono_ae hq0.le hX).trans ?_
  rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
  have h1 := lqNorm_mul_le_two (Q := Q) hq0 hY (hW.add_const (ENNReal.ofReal k))
  have h2 := (lqNorm_add_const_le (Q := Q) h2q hW (ENNReal.ofReal k)).trans (add_le_add hWb le_rfl)
  refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' hYb h2))).trans_eq ?_
  rw [← ENNReal.ofReal_add hb hk, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hC, ← mul_assoc]

/-! ## Constants -/

/-- The constant of the pointwise bound, times the count of cells, in one power of `2K`. -/
theorem const_mul_card_le {K G A κ Λ n₀ cpm cup N4 C₁ Γ KA : ℝ} (hK : 1 ≤ K) (hG : 0 ≤ G)
    (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hn : 0 ≤ n₀) (hcpm : 0 ≤ cpm) (hcup : 0 ≤ cup)
    (hN4 : 0 ≤ N4) (hΓ : Γ = (2 * K) ^ G) (hKA0 : 0 ≤ KA) (hKA : KA = n₀ * (Γ + √d) ^ d) :
    N4 * C₁ ^ 2 * (Λ + n₀ * cpm * (2 * K) ^ A * (2 * Λ + 1 + 4 * cup * (2 * K) ^ κ)) *
        (1 + KA) ≤
      (N4 * C₁ ^ 2 * (Λ + n₀ * cpm * (2 * Λ + 1 + 4 * cup)) * (1 + n₀ * (1 + √d) ^ d)) *
        (2 * K) ^ (A + κ + d * G) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  set τ := (2 * K) ^ A with hτ
  set κ₂ := (2 * K) ^ κ with hκ₂
  have hτ1 : 1 ≤ τ := Real.one_le_rpow h2K1 hA
  have hκ₂1 : 1 ≤ κ₂ := Real.one_le_rpow h2K1 hκ
  have hΓ1 : 1 ≤ Γ := hΓ ▸ Real.one_le_rpow h2K1 hG
  have h1 : Λ + n₀ * cpm * τ * (2 * Λ + 1 + 4 * cup * κ₂) ≤
      (Λ + n₀ * cpm * (2 * Λ + 1 + 4 * cup)) * (τ * κ₂) := by
    have h2 : 1 ≤ τ * κ₂ := one_le_mul_of_one_le_of_one_le hτ1 hκ₂1
    have h3 : 2 * Λ + 1 + 4 * cup * κ₂ ≤ (2 * Λ + 1 + 4 * cup) * κ₂ := by
      have := le_mul_of_one_le_right (show 0 ≤ 2 * Λ + 1 by positivity) hκ₂1
      linarith
    have h4 : n₀ * cpm * τ * (2 * Λ + 1 + 4 * cup * κ₂) ≤
        n₀ * cpm * (2 * Λ + 1 + 4 * cup) * (τ * κ₂) := by
      refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hn hcpm)
        (zero_le_one.trans hτ1))).trans_eq ?_
      ring
    have h5 := le_mul_of_one_le_right hΛ h2
    rw [add_mul]
    exact add_le_add h5 h4
  have h6 : 1 + KA ≤ (1 + n₀ * (1 + √d) ^ d) * (2 * K) ^ (d * G) := by
    have h8 : Γ ^ d = (2 * K) ^ (d * G) := by
      rw [hΓ, mul_comm (d : ℝ), Real.rpow_mul h2K0.le, Real.rpow_natCast]
    have h9 : KA ≤ n₀ * (1 + √d) ^ d * (2 * K) ^ (d * G) := by
      rw [hKA, ← h8]
      exact box_const_le hΓ1 hn
    have h10 : 1 ≤ (2 * K) ^ (d * G) := Real.one_le_rpow h2K1 (mul_nonneg (Nat.cast_nonneg _) hG)
    rw [add_mul, one_mul]
    exact add_le_add h10 h9
  have h11 : 0 ≤ Λ + n₀ * cpm * (2 * Λ + 1 + 4 * cup) :=
    add_nonneg hΛ (mul_nonneg (mul_nonneg hn hcpm) (by positivity))
  have h12 : 0 ≤ N4 * C₁ ^ 2 := mul_nonneg hN4 (sq_nonneg _)
  have h13 : 0 ≤ τ * κ₂ := mul_nonneg (zero_le_one.trans hτ1) (zero_le_one.trans hκ₂1)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 h12) h6 (by linarith)
    (mul_nonneg h12 (mul_nonneg h11 h13))).trans_eq ?_
  rw [Real.rpow_add h2K0, Real.rpow_add h2K0, ← hτ, ← hκ₂]
  ring

/-- The real inequality that collects the constants and the losses. -/
theorem collect_constants {K U WU δ cL cc A κ g M0 Const KA C₁ f N4 : ℝ} (hK : 1 ≤ K)
    (hU : 1 ≤ U) (hWU0 : 0 ≤ WU) (hWU : WU ≤ U) (hδ : 0 < δ) (hf : 1 ≤ f) (hC₁ : 1 ≤ C₁)
    (hKA : 0 ≤ KA) (hConst : 0 ≤ Const) (hN4 : 0 ≤ N4) (hM0 : 1 ≤ M0)
    (hbound : N4 * C₁ ^ 2 * Const * (1 + KA) ≤ M0 * (2 * K) ^ (A + κ + g)) :
    N4 * (Const * ((2 * K) ^ cL * U ^ (δ / 2)) *
        ((2 * K) ^ cc * WU ^ (δ / 2) * (C₁ * f) ^ 2 + KA)) ≤
      (2 * K) ^ (cL + max cc 0 + A + κ + g + Real.logb 2 M0) * U ^ δ * f ^ 2 := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  set u := U ^ (δ / 2) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hU (by positivity)
  have huu : u * u = U ^ δ := by
    rw [hu, ← Real.rpow_add (lt_of_lt_of_le one_pos hU), add_halves]
  set X := (2 * K) ^ max cc 0 with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow h2K1 (le_max_right _ _)
  set c2 := (C₁ * f) ^ 2 with hc2
  have hc21 : 1 ≤ c2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₁ hf)
  have h1 : (2 * K) ^ cc * WU ^ (δ / 2) * c2 ≤ X * u * c2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
      (Real.rpow_le_rpow hWU0 hWU (by positivity)) (Real.rpow_nonneg hWU0 _)
      (zero_le_one.trans hX1)) (zero_le_one.trans hc21)
  have h2 : (2 * K) ^ cc * WU ^ (δ / 2) * c2 + KA ≤ (1 + KA) * (X * u * c2) := by
    have h3 : 1 ≤ X * u * c2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hX1 hu1) hc21
    have h4 := le_mul_of_one_le_right hKA h3
    linarith
  have hL0 : 0 ≤ (2 * K) ^ cL := Real.rpow_nonneg h2K0.le _
  have hlog : M0 ≤ (2 * K) ^ Real.logb 2 M0 := by
    have h0 : (0 : ℝ) ≤ Real.logb 2 M0 := Real.logb_nonneg one_lt_two hM0
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow zero_le_two h2K h0)
    exact (Real.rpow_logb two_pos (by norm_num) (lt_of_lt_of_le one_pos hM0)).symm
  calc N4 * (Const * ((2 * K) ^ cL * u) * ((2 * K) ^ cc * WU ^ (δ / 2) * c2 + KA))
      ≤ N4 * (Const * ((2 * K) ^ cL * u) * ((1 + KA) * (X * u * c2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ?_) hN4
        exact mul_nonneg hConst (mul_nonneg hL0 (zero_le_one.trans hu1))
    _ = (N4 * C₁ ^ 2 * Const * (1 + KA)) * ((2 * K) ^ cL * X * (u * u) * f ^ 2) := by
        rw [hc2]
        ring
    _ ≤ ((2 * K) ^ Real.logb 2 M0 * (2 * K) ^ (A + κ + g)) *
          ((2 * K) ^ cL * X * (u * u) * f ^ 2) := by
        refine mul_le_mul_of_nonneg_right (hbound.trans (mul_le_mul_of_nonneg_right hlog
          (Real.rpow_nonneg h2K0.le _))) ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg hL0 (zero_le_one.trans hX1))
          (mul_self_nonneg u)) (sq_nonneg _)
    _ = (2 * K) ^ (cL + max cc 0 + A + κ + g + Real.logb 2 M0) * U ^ δ * f ^ 2 := by
        rw [huu, hX]
        simp only [Real.rpow_add h2K0]
        ring

end HDHC.LoadK6
