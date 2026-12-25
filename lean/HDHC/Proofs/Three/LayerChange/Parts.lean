module

public import HDHC.Proofs.Three.LayerChange.Sum

/-!
# Numbers of the three regions

Helper for node AC19c.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

variable {d : ℕ}

/-- The number of lattice points near the data. -/
theorem near_card {O : Mat d} (hO : Oᵀ * O = 1) (x₀ : Vec d) {ev R step : Fin d → ℝ}
    {P T G δ₀ ρ r : ℝ} {kE J : ℕ} (hd : 1 ≤ d) (hP : 1 ≤ P) (hT : 1 ≤ T) (hG : 0 ≤ G)
    (hδ₀ : 0 ≤ δ₀) (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hev : ∀ i, 0 ≤ ev i)
    (hra : ∀ i, 10 * d ≤ r * ev i)
    (hstep : ∀ i, step i = P ^ G * T ^ (δ₀ / 2) * ρ * ev i)
    (hR : ∀ i, R i = (d : ℝ) * kE + J * step i + r * ev i + 2 * d) (Z : Finset (Fin d → ℤ))
    (hZ : ∀ z ∈ Z, ∀ i, |(Oᵀ *ᵥ (intVec z - x₀)) i| ≤ R i) :
    (Z.card : ℝ) ≤ ((2 * (kE + J + 2) : ℕ) : ℝ) ^ d * P ^ (G * d) * T ^ ((d : ℝ) * δ₀ / 2) *
      (ρ ^ d * ∏ i, ev i) := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ0 : 0 ≤ ρ := hr.trans hrρ
  obtain ⟨g, hg⟩ : ∃ x : ℝ, x = P ^ G * T ^ (δ₀ / 2) := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := hg ▸ one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hP hG)
    (Real.one_le_rpow hT (by linarith))
  have hsx : ∀ i, step i = g * (ρ * ev i) := fun i => by
    rw [hstep, hg]
    ring
  have hR0 : ∀ i, 0 ≤ R i := fun i => by
    rw [hR, hsx]
    have h1 := hev i
    have h2 : 0 ≤ g := by linarith
    positivity
  have h1 := card_frame_le hO x₀ hR0 Z hZ
  have h2 : ∀ i, 2 * (R i + d) ≤ ((2 * (kE + J + 2) : ℕ) : ℝ) * g * (ρ * ev i) := by
    intro i
    have hx : 10 * d ≤ ρ * ev i := (hra i).trans (mul_le_mul_of_nonneg_right hrρ (hev i))
    have hx0 : 0 ≤ ρ * ev i := mul_nonneg hρ0 (hev i)
    have hrx : r * ev i ≤ ρ * ev i := mul_le_mul_of_nonneg_right hrρ (hev i)
    have hgx : ρ * ev i ≤ g * (ρ * ev i) := le_mul_of_one_le_left hx0 hg1
    have hkx : (d : ℝ) * kE ≤ kE * (g * (ρ * ev i)) := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith
    have h3 : R i + d ≤ ((kE : ℝ) + J + 2) * (g * (ρ * ev i)) := by
      rw [hR, hsx]
      nlinarith only [hkx, hrx, hgx, hx, hd']
    have h4 : ((2 * (kE + J + 2) : ℕ) : ℝ) * g * (ρ * ev i) =
        2 * (((kE : ℝ) + J + 2) * (g * (ρ * ev i))) := by
      push_cast
      ring
    rw [h4]
    linarith
  refine h1.trans ((Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => h2 i)).trans (le_of_eq ?_))
  · have := hR0 i
    positivity
  have h5 : g ^ d = P ^ (G * d) * T ^ ((d : ℝ) * δ₀ / 2) := by
    rw [hg, mul_pow, ← Real.rpow_natCast (P ^ G), ← Real.rpow_natCast (T ^ (δ₀ / 2)),
      ← Real.rpow_mul hP0.le, ← Real.rpow_mul hT0.le]
    congr 2
    ring
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, h5]
  ring

/-- The fourth root of the probability of the bad event. -/
theorem bad_measure {α : Type*} [MeasurableSpace α] (μ : Measure α) {B : Set α}
    {P U T t M C qm : ℝ} (hP : 1 ≤ P) (hU : 1 ≤ U) (ht : 0 < t) (hUt : U ≤ t) (hM : 0 ≤ M)
    (hqm : 0 ≤ qm) (hT : T = (P * U) ^ M)
    (h : μ B ≤ ENNReal.ofReal (P ^ C * t ^ (-(4 * M * qm)))) :
    μ B ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (P ^ (C / 4 + M * qm) * T ^ (-qm)) := by
  have hP0 : 0 < P := by linarith
  have hU0 : 0 < U := by linarith
  have hT0 : 0 < T := hT ▸ Real.rpow_pos_of_pos (mul_pos hP0 hU0) _
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hP0.le _)
    (Real.rpow_nonneg ht.le _)) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (P ^ C * t ^ (-(4 * M * qm))) ^ (1 / 4 : ℝ) = P ^ (C / 4) * t ^ (-(M * qm)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hP0.le _) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul hP0.le, ← Real.rpow_mul ht.le]
    congr 2 <;> ring
  have h3 : t ^ (-(M * qm)) ≤ P ^ (M * qm) * T ^ (-qm) := by
    have hMq : 0 ≤ M * qm := mul_nonneg hM hqm
    have h4 : T ^ qm ≤ P ^ (M * qm) * t ^ (M * qm) := by
      rw [hT, ← Real.rpow_mul (mul_nonneg hP0.le hU0.le), ← Real.mul_rpow hP0.le ht.le]
      exact Real.rpow_le_rpow (mul_nonneg hP0.le hU0.le)
        (mul_le_mul_of_nonneg_left hUt hP0.le) hMq
    rw [Real.rpow_neg ht.le, Real.rpow_neg hT0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hT0 _), inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht _),
      mul_comm (t ^ (M * qm))]
    exact h4
  rw [h2, Real.rpow_add hP0, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hP0.le _)

/-- The bound for one cost in the middle region. -/
theorem mid_numbers {P T Vl C17 M qm δ₀ δL cL cz c4 cm Fc X : ℝ} {J : ℕ} (hP : 1 ≤ P)
    (hT : 1 ≤ T) (hVl : 1 ≤ Vl) (hC17 : 0 ≤ C17) (hM : 0 ≤ M) (hqm : 0 ≤ qm) (hδL : δL ≤ 1)
    (hJ : qm ≤ 3 * δ₀ / 8 * J) (hc4 : 0 ≤ c4)
    (hcm : cm = C17 * J + C17 / 4 + M * qm + cL + cz)
    (hFc : Fc = P ^ C17 * T ^ (-(3 * δ₀ / 8)))
    (hX : X = (P ^ cL * T ^ δL) * (P ^ cz * T ^ δL * Vl⁻¹)) :
    Fc ^ J * c4 * X + P ^ (C17 / 4 + M * qm) * T ^ (-qm) * X ≤
      (c4 + 1) * P ^ cm * T ^ (2 - qm) := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hVl0 : 0 < Vl := by linarith
  have hVli : 0 ≤ Vl⁻¹ := inv_nonneg.2 hVl0.le
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hXle : X ≤ P ^ (cL + cz) * T ^ (2 : ℝ) := by
    have h3 : T ^ δL ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT hδL
    have h4 : Vl⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hVl
    have e1 : P ^ (cL + cz) * T ^ (2 : ℝ) =
        (P ^ cL * T ^ (1 : ℝ)) * (P ^ cz * T ^ (1 : ℝ) * 1) := by
      rw [Real.rpow_add hP0, show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hT0]
      ring
    rw [hX, e1]
    gcongr
  have key : ∀ u : ℝ, u + (cL + cz) ≤ cm → (P ^ u * T ^ (-qm)) * X ≤ P ^ cm * T ^ (2 - qm) := by
    intro u hu
    refine (mul_le_mul_of_nonneg_left hXle (mul_nonneg (Real.rpow_nonneg hP0.le _)
      (Real.rpow_nonneg hT0.le _))).trans ?_
    have e2 : T ^ (-qm) * T ^ (2 : ℝ) = T ^ (2 - qm) := by
      rw [← Real.rpow_add hT0]
      ring_nf
    have e3 : (P ^ u * T ^ (-qm)) * (P ^ (cL + cz) * T ^ (2 : ℝ)) =
        P ^ (u + (cL + cz)) * T ^ (2 - qm) := by
      rw [← e2, Real.rpow_add hP0 u]
      ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP hu)
      (Real.rpow_nonneg hT0.le _)
  have h1 : Fc ^ J * X ≤ P ^ cm * T ^ (2 - qm) := by
    have hFJ : Fc ^ J ≤ P ^ (C17 * J) * T ^ (-qm) := by
      rw [hFc, mul_pow, ← Real.rpow_natCast (P ^ C17), ← Real.rpow_natCast (T ^ _),
        ← Real.rpow_mul hP0.le, ← Real.rpow_mul hT0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT ?_)
        (Real.rpow_nonneg hP0.le _)
      linarith
    refine (mul_le_mul_of_nonneg_right hFJ hX0).trans (key _ ?_)
    have h7 : 0 ≤ M * qm := mul_nonneg hM hqm
    rw [hcm]
    linarith
  have h2 : P ^ (C17 / 4 + M * qm) * T ^ (-qm) * X ≤ P ^ cm * T ^ (2 - qm) := by
    refine key _ ?_
    have h7 : 0 ≤ C17 * J := mul_nonneg hC17 (Nat.cast_nonneg _)
    rw [hcm]
    linarith
  have h3 : Fc ^ J * c4 * X ≤ c4 * (P ^ cm * T ^ (2 - qm)) := by
    rw [mul_right_comm, mul_comm c4]
    exact mul_le_mul_of_nonneg_right h1 hc4
  exact (add_le_add h3 h2).trans (le_of_eq (by ring))

/-- The sum of the square roots over the middle region. -/
theorem mid_sum {ι : Type*} (N : Finset ι) (f : ι → ℝ≥0∞) {N2 Bd Kc P T K1 qm cm : ℝ}
    (hN2 : 0 ≤ N2) (hKc : 0 ≤ Kc) (hP : 1 ≤ P) (hT : 1 ≤ T) (hcm : 0 ≤ cm)
    (hqm : qm = 2 * d * K1 + 2) (hBd : Bd = Kc * P ^ cm * T ^ (2 - qm))
    (hcard : (N.card : ℝ) ≤ N2 ^ d * T ^ (K1 * d)) (hf : ∀ z ∈ N, f z ≤ ENNReal.ofReal Bd) :
    ∑ z ∈ N, f z ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√(N2 ^ (2 * d) * Kc) * P ^ cm) := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have hBd0 : 0 ≤ Bd := by
    rw [hBd]
    positivity
  obtain ⟨Nm, hNm⟩ : ∃ x : ℝ, x = N2 ^ d * T ^ (K1 * d) := ⟨_, rfl⟩
  have hNm0 : 0 ≤ Nm := by
    rw [hNm]
    exact mul_nonneg (pow_nonneg hN2 _) (Real.rpow_nonneg hT0.le _)
  have h1 : ∑ z ∈ N, f z ≤ (N.card : ℝ≥0∞) * ENNReal.ofReal Bd := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hf
  have h2 : (N.card : ℝ≥0∞) * ∑ z ∈ N, f z ≤ ENNReal.ofReal (Nm * (Nm * Bd)) := by
    have h3 : (N.card : ℝ≥0∞) ≤ ENNReal.ofReal Nm := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hNm ▸ hcard)
    refine (mul_le_mul' h3 (h1.trans (mul_le_mul_left h3 _))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hNm0, ← ENNReal.ofReal_mul hNm0]
  have h4 : Nm * (Nm * Bd) = (N2 ^ (2 * d) * Kc) * P ^ cm := by
    have h5 : T ^ (K1 * d) * T ^ (K1 * d) * T ^ (2 - qm) = 1 := by
      rw [← Real.rpow_add hT0, ← Real.rpow_add hT0,
        show K1 * d + K1 * d + (2 - qm) = 0 by rw [hqm]; ring, Real.rpow_zero]
    have e1 : Nm * (Nm * Bd) = (N2 ^ (2 * d) * Kc) * P ^ cm *
        (T ^ (K1 * d) * T ^ (K1 * d) * T ^ (2 - qm)) := by
      rw [hNm, hBd, two_mul, pow_add]
      ring
    rw [e1, h5, mul_one]
  refine (sum_rpow_half_le _ _).trans ((rpow_half_le_sqrt
    (h2.trans (ENNReal.ofReal_le_ofReal h4.le))).trans (ENNReal.ofReal_le_ofReal ?_))
  have h6 : 1 ≤ P ^ cm := Real.one_le_rpow hP hcm
  rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hN2 _) hKc)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (zero_le_one.trans h6)]
  exact le_self_pow₀ h6 two_ne_zero

/-- The boxes of the middle region lie in the ball of `LocalMeasurement`. -/
theorem radius_numbers {P U T t M KR G q K1 D : ℝ} {kE J N0 N1 : ℕ} (hd : 1 ≤ d) (hP : 1 ≤ P)
    (hU : 1 ≤ U) (hUt : U ≤ t) (hM : 0 ≤ M) (hT : T = (P * U) ^ M) (hT2 : 2 ≤ T) (hPT : P ≤ T)
    (hG : 0 ≤ G) (hq : 0 ≤ q) (hK1 : 0 ≤ K1) (hD0 : 0 ≤ D) (hD : D ≤ T ^ K1 + 1 + N0)
    (hN1 : N1 = d * d * kE + d * J + N0 + 3) (hKR : KR = N1 + G + q + 2 + K1)
    (hNP : (N1 : ℝ) ≤ P ^ (N1 : ℝ)) :
    (d : ℝ) * (d * ((d : ℝ) * kE + J * T ^ (G + q + 2)) + (D + 1)) ^ 2 <
      ((P * t) ^ (M * (KR + d))) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hU0 : 0 < U := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hKR0 : 0 ≤ KR := by
    have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hX : 1 ≤ T ^ (G + q + 2 + K1) := Real.one_le_rpow hT1 (by linarith)
  have hX1 : T ^ (G + q + 2) ≤ T ^ (G + q + 2 + K1) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hX2 : T ^ K1 ≤ T ^ (G + q + 2 + K1) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have h2 : d * ((d : ℝ) * kE + J * T ^ (G + q + 2)) + (D + 1) ≤ N1 * T ^ (G + q + 2 + K1) := by
    have e1 : (N1 : ℝ) = d * d * kE + d * J + N0 + 3 := by
      rw [hN1]
      push_cast
      ring
    have h3 : (d : ℝ) * d * kE ≤ d * d * kE * T ^ (G + q + 2 + K1) :=
      le_mul_of_one_le_right (by positivity) hX
    have h4 : (d : ℝ) * J * T ^ (G + q + 2) ≤ d * J * T ^ (G + q + 2 + K1) :=
      mul_le_mul_of_nonneg_left hX1 (by positivity)
    have h5 : ((N0 : ℝ) + 2) ≤ (N0 + 2) * T ^ (G + q + 2 + K1) :=
      le_mul_of_one_le_right (by positivity) hX
    rw [e1]
    linarith
  have h6 : (N1 : ℝ) * T ^ (G + q + 2 + K1) ≤ T ^ KR := by
    have h7 : (N1 : ℝ) ≤ T ^ (N1 : ℝ) :=
      hNP.trans (Real.rpow_le_rpow hP0.le hPT (Nat.cast_nonneg _))
    have e2 : T ^ KR = T ^ (N1 : ℝ) * T ^ (G + q + 2 + K1) := by
      rw [hKR, ← Real.rpow_add hT0]
      ring_nf
    rw [e2]
    exact mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hT0.le _)
  have h8 : 0 ≤ d * ((d : ℝ) * kE + J * T ^ (G + q + 2)) + (D + 1) := by
    have : 0 ≤ T ^ (G + q + 2) := Real.rpow_nonneg hT0.le _
    positivity
  have h9 := pow_le_pow_left₀ h8 (h2.trans h6) 2
  have h3 : T ^ (KR + d) ≤ (P * t) ^ (M * (KR + d)) := by
    rw [hT, ← Real.rpow_mul (mul_nonneg hP0.le hU0.le)]
    exact Real.rpow_le_rpow (mul_nonneg hP0.le hU0.le) (mul_le_mul_of_nonneg_left hUt hP0.le)
      (mul_nonneg hM (add_nonneg hKR0 hd0))
  refine (mul_le_mul_of_nonneg_left h9 hd0).trans_lt
    (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) h3 2))
  rw [Real.rpow_add hT0 KR, mul_pow, mul_comm ((T ^ KR) ^ 2)]
  refine mul_lt_mul_of_pos_right ?_ (pow_pos (Real.rpow_pos_of_pos hT0 _) 2)
  rw [Real.rpow_natCast]
  have h4 : (d : ℝ) < T ^ d := lt_of_lt_of_le (by exact_mod_cast Nat.lt_two_pow_self)
    (pow_le_pow_left₀ zero_le_two hT2 d)
  exact h4.trans_le (le_self_pow₀ (one_le_pow₀ hT1) two_ne_zero)

/-- The bound of one step of C17a. -/
theorem step_le {P T t C δ₀ : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (ht : 0 ≤ t) (htT : t ≤ T)
    (hδ₀ : 0 ≤ δ₀) :
    P ^ C * t ^ (δ₀ / 8) * (T ^ (δ₀ / 2))⁻¹ ≤ P ^ C * T ^ (-(3 * δ₀ / 8)) := by
  have e1 : T ^ (-(3 * δ₀ / 8)) = T ^ (δ₀ / 8) * (T ^ (δ₀ / 2))⁻¹ := by
    rw [← Real.rpow_neg hT.le, ← Real.rpow_add hT]
    ring_nf
  rw [e1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht htT (by linarith)) (Real.rpow_nonneg hP _))
    (inv_nonneg.2 (Real.rpow_nonneg hT.le _))

/-- The last step of the near box is polynomial in `T`. -/
theorem step_up {P T G δ₀ ρ a q : ℝ} (hP : 0 ≤ P) (hT : 1 ≤ T) (hPT : P ≤ T) (hG : 0 ≤ G)
    (hδ₀ : δ₀ ≤ 1) (hρ : 0 ≤ ρ) (hρT : ρ ≤ T) (ha : 0 ≤ a) (haT : a ≤ T ^ q) :
    P ^ G * T ^ (δ₀ / 2) * ρ * a ≤ T ^ (G + q + 2) := by
  have hT0 : 0 < T := by linarith
  have e1 : T ^ (G + q + 2) = T ^ G * T * T * T ^ q := by
    rw [Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_two]
    ring
  have h1 : T ^ (δ₀ / 2) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT (by linarith)).trans_eq (Real.rpow_one _)
  rw [e1]
  have h2 : 0 ≤ T ^ G := Real.rpow_nonneg hT0.le _
  refine mul_le_mul (mul_le_mul (mul_le_mul (Real.rpow_le_rpow hP hPT hG) h1
    (Real.rpow_nonneg hT0.le _) h2) hρT hρ (mul_nonneg h2 hT0.le)) haT ha ?_
  exact mul_nonneg (mul_nonneg h2 hT0.le) hT0.le

/-- A point of a lattice box about the integer part of `x₀` is near `x₀`. -/
theorem abs_sub_le_of_mem {x₀ : Vec d} {z z₀ : Fin d → ℤ} {D : ℕ}
    (hz₀ : z₀ = fun i => ⌊x₀ i⌋) (hz : z ∈ latticeBox D z₀) (i : Fin d) :
    |(intVec z - x₀) i| ≤ D + 1 := by
  have h1 := (W8.mem_latticeBox.1 hz) i
  have h2 : |((z i : ℝ)) - (z₀ i : ℝ)| ≤ (D : ℝ) := by exact_mod_cast h1
  have h3 : (z₀ i : ℝ) ≤ x₀ i := by rw [hz₀]; exact Int.floor_le _
  have h4 : x₀ i < (z₀ i : ℝ) + 1 := by rw [hz₀]; exact Int.lt_floor_add_one _
  have h5 := abs_le.1 h2
  change |(z i : ℝ) - x₀ i| ≤ D + 1
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]

/-- The lengths in the far region. -/
theorem far_lengths {T Cb κ U r t cA K1 : ℝ} {L D kE N0 : ℕ} (hT : 2 ≤ T) (hCb : 0 ≤ Cb)
    (hκ : 0 ≤ κ) (hκT : κ ≤ T ^ Cb) (hU : 1 ≤ U) (hr : 1 ≤ r) (hle : U * r ^ 2 ≤ t)
    (htT : t ≤ T) (hK1 : K1 = Cb + 5) (hN0 : N0 = 2 * (kE + 4) + 2 * ⌈cA⌉₊)
    (hD : D = ⌈T ^ K1⌉₊ + N0) (hL : D < L) :
    cA ≤ (L : ℝ) / 2 ∧ 2 * (kE + 1 + (⌈κ * √U * r⌉₊ + 2)) ≤ L := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hU0 : 0 ≤ U := by linarith
  refine ⟨?_, ?_⟩
  · have h2 : (⌈cA⌉₊ : ℝ) * 2 ≤ L := by
      exact_mod_cast (show ⌈cA⌉₊ * 2 ≤ L by omega)
    have h3 := Nat.le_ceil cA
    linarith
  have h2 : κ * √U * r ≤ T ^ (Cb + 1) := by
    have h3 : √U * r ≤ T := by
      have h4 : (√U * r) ^ 2 ≤ T := by
        rw [mul_pow, Real.sq_sqrt hU0]
        exact hle.trans htT
      exact (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hU) hr)
        two_ne_zero).trans h4
    rw [mul_assoc, Real.rpow_add hT0, Real.rpow_one]
    exact mul_le_mul hκT h3 (mul_nonneg (Real.sqrt_nonneg _) hr0) (Real.rpow_nonneg hT0.le _)
  have h5 : 4 * T ^ (Cb + 1) ≤ T ^ K1 := by
    have h6 : (4 : ℝ) ≤ T ^ (4 : ℝ) := by
      have h7 : (4 : ℝ) ≤ T ^ 2 := by nlinarith only [hT]
      refine h7.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have e1 : T ^ K1 = T ^ (4 : ℝ) * T ^ (Cb + 1) := by
      rw [← Real.rpow_add hT0, hK1]
      ring_nf
    rw [e1]
    exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hT0.le _)
  have h8 : (⌈κ * √U * r⌉₊ : ℝ) ≤ T ^ (Cb + 1) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ κ * √U * r from
      mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) hr0)
    linarith
  have h9 : 1 ≤ T ^ (Cb + 1) := Real.one_le_rpow hT1 (by linarith)
  have h10 : (2 * (kE + 1 + (⌈κ * √U * r⌉₊ + 2)) : ℝ) ≤ L := by
    have hDL : (D : ℝ) ≤ L := by exact_mod_cast hL.le
    have h11 : (D : ℝ) = (⌈T ^ K1⌉₊ : ℝ) + (N0 : ℝ) := by rw [hD]; push_cast; ring
    have h12 := Nat.le_ceil (T ^ K1)
    have h13 : (N0 : ℝ) = 2 * (kE + 4) + 2 * (⌈cA⌉₊ : ℝ) := by
      rw [hN0]
      push_cast
      ring
    have h14 : (0 : ℝ) ≤ ⌈cA⌉₊ := Nat.cast_nonneg _
    linarith
  exact_mod_cast h10

/-- The number of the far region. -/
theorem sqrt_far_numbers {P T Vl cA c4 Ls cz cw δL δ : ℝ} (hP : 1 ≤ P) (hT : 1 ≤ T) (hVl : 1 ≤ Vl)
    (hcA : 0 ≤ cA * c4) (hLs : 0 ≤ Ls) (hδL : 0 ≤ δL) (hδ : δL ≤ δ)
    (hcz : 0 ≤ cz) :
    √(cA * c4 * (P ^ |cw| * (P ^ cz * T ^ δL * Vl⁻¹))) * Ls ≤
      √(cA * c4) * Ls * P ^ (|cw| + cz) * T ^ δ := by
  have hP0 : 0 < P := by linarith
  have hT0 : 0 < T := by linarith
  have h5 : 1 ≤ P ^ (|cw| + cz) * T ^ δ := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hP (add_nonneg (abs_nonneg _) hcz))
    (Real.one_le_rpow hT (hδL.trans hδ))
  have hVli : Vl⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hVl
  have h1 : P ^ |cw| * (P ^ cz * T ^ δL * Vl⁻¹) ≤ (P ^ (|cw| + cz) * T ^ δ) ^ 2 := by
    refine le_trans ?_ (le_self_pow₀ h5 two_ne_zero)
    have e2 : P ^ (|cw| + cz) * T ^ δ = P ^ |cw| * (P ^ cz * T ^ δ * 1) := by
      rw [Real.rpow_add hP0]
      ring
    have h2 : 0 ≤ P ^ cz := Real.rpow_nonneg hP0.le _
    have h3 : 0 ≤ Vl⁻¹ := inv_nonneg.2 (by linarith)
    rw [e2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT hδ) h2) hVli h3
      (mul_nonneg h2 (Real.rpow_nonneg hT0.le _))) (Real.rpow_nonneg hP0.le _)
  have h6 : √(P ^ |cw| * (P ^ cz * T ^ δL * Vl⁻¹)) ≤ P ^ (|cw| + cz) * T ^ δ := by
    rw [Real.sqrt_le_left (zero_le_one.trans h5)]
    exact h1
  rw [Real.sqrt_mul hcA]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _))
    hLs).trans (le_of_eq (by ring))

end HDHC.H5
