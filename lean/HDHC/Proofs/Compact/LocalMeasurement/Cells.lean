module

public import HDHC.Proofs.Compact.LocalMeasurement.Jet
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Proofs.Walk.IsotropicOscillation.Geometry
public import HDHC.Defs.Network.Facts

/-!
# The estimates on one cell

Helper of `LocalMeasurement.Stmt`. Pairings of `𝖠_C v` against a cutoff factor, against a general
voltage and against a load, from the bounds (4.2) of a regular cell map.
-/

@[expose] public section

open Matrix

namespace HDHC.K11

variable {d n : ℕ} {B : CellMap d n}

/-! ## Pairings of a network map -/

theorem energy_eq_dot (B : CellMap d n) (q : Terminal d n → ℝ) : energy B q = q ⬝ᵥ (B *ᵥ q) :=
  pairing_eq_dotProduct B q q

theorem mulVec_sub_const (hn : IsNetwork B) (q : Terminal d n → ℝ) (c : ℝ) :
    B *ᵥ (q - fun _ => c) = B *ᵥ q := by
  rw [mulVec_sub]
  have h : B *ᵥ (fun _ => c) = 0 := by
    funext x
    simp only [mulVec, dotProduct, ← Finset.sum_mul, hn.row_sum, zero_mul, Pi.zero_apply]
  rw [h, sub_zero]

theorem isZeroTotal_mulVec (hn : IsNetwork B) (q : Terminal d n → ℝ) : IsZeroTotal (B *ᵥ q) := by
  unfold IsZeroTotal
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Finset.sum_mul, hn.col_sum, zero_mul]

theorem energy_sub_const (hn : IsNetwork B) (q : Terminal d n → ℝ) (c : ℝ) :
    energy B (q - fun _ => c) = energy B q := by
  rw [energy_eq_dot, energy_eq_dot, mulVec_sub_const hn, sub_dotProduct]
  have h : (fun _ => c) ⬝ᵥ (B *ᵥ q) = 0 := by
    have h1 := isZeroTotal_mulVec hn q
    unfold IsZeroTotal at h1
    simp only [dotProduct, ← Finset.mul_sum, h1, mul_zero]
  rw [h, sub_zero]

theorem price_self (hn : IsNetwork B) (q : Terminal d n → ℝ) :
    price B q (B *ᵥ q) = 2 * energy B q := by
  have h : symPart B *ᵥ q = B *ᵥ q - antiPart B *ᵥ q := by
    rw [symPart, antiPart, smul_mulVec, smul_mulVec, add_mulVec, sub_mulVec]
    module
  rw [PriceN2.price_eq_of_solution hn h, two_mul]

theorem price_zero_zero (hn : IsNetwork B) : price B 0 0 = 0 := by
  have h : symPart B *ᵥ (0 : Terminal d n → ℝ) = 0 - antiPart B *ᵥ 0 := by
    rw [mulVec_zero, mulVec_zero, sub_zero]
  rw [PriceN2.price_eq_of_solution hn h]
  simp [energy_eq_dot]

/-- Cauchy-Schwarz for the symmetric part. -/
theorem sq_dot_symPart_le (hn : IsNetwork B) (u w : Terminal d n → ℝ) :
    (u ⬝ᵥ (symPart B *ᵥ w)) ^ 2 ≤ energy B u * energy B w := by
  have hq : ∀ x : ℝ, 0 ≤ energy B u * (x * x) + 2 * (u ⬝ᵥ (symPart B *ᵥ w)) * x +
      energy B w := by
    intro x
    have h1 := hn.energy_nonneg (x • u + w)
    rw [PriceN2.energy_add, PriceN2.energy_smul_vec, smul_dotProduct,
      smul_eq_mul] at h1
    linear_combination h1
  have h3 := discrim_le_zero hq
  rw [discrim] at h3
  nlinarith

theorem dot_antiPart_eq_commutator (ℓ w : Terminal d n → ℝ) :
    (ℓ * w) ⬝ᵥ (antiPart B *ᵥ w) = -(1 / 2) * (commutator B ℓ w ⬝ᵥ w) := by
  have h1 : commutator B ℓ w ⬝ᵥ w = w ⬝ᵥ (B *ᵥ (ℓ * w)) - (ℓ * w) ⬝ᵥ (B *ᵥ w) := by
    rw [commutator, sub_dotProduct, dotProduct_comm (B *ᵥ (ℓ * w))]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply]
    ring
  have h2 : (ℓ * w) ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (B *ᵥ (ℓ * w)) := by
    rw [mulVec_transpose, dotProduct_comm (ℓ * w), ← dotProduct_mulVec]
  rw [h1, antiPart, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, h2, smul_eq_mul]
  ring

/-! ## The four estimates -/

/-- The first error of the test with `η v`: a Lipschitz factor against `v` minus its mean. -/
theorem abs_cutoff_pairing_le (hn : IsNetwork B) {U M c b : ℝ} (hB : HasCellBounds U c M B)
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hc : c ≤ M) (hb : 0 ≤ b) (q ℓ : Terminal d n → ℝ)
    (hℓ : HasLipBound ℓ b) (hℓs : ∀ a, |ℓ a| ≤ b * d) :
    |(ℓ * (q - fun _ => areaMean q)) ⬝ᵥ (B *ᵥ q)| ≤ (d + 4) * M ^ 2 * b * √U * energy B q := by
  set w : Terminal d n → ℝ := q - fun _ => areaMean q with hw
  have hEw : energy B w = energy B q := energy_sub_const hn q _
  have hBw : B *ᵥ w = B *ᵥ q := mulVec_sub_const hn q _
  set E := energy B q with hE
  have hE0 : 0 ≤ E := hn.energy_nonneg q
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hsU : 0 ≤ √U := Real.sqrt_nonneg U
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hw2 : areaNormSq w ≤ M * U * E := hB.mean q
  have hw0 : 0 ≤ areaNormSq w := areaNormSq_nonneg w
  -- the split into the symmetric and the skew part
  have hsplit : B = symPart B + antiPart B := by
    rw [symPart, antiPart]
    module
  have h1 : (ℓ * w) ⬝ᵥ (B *ᵥ q) =
      (ℓ * w) ⬝ᵥ (symPart B *ᵥ w) - 1 / 2 * (commutator B ℓ w ⬝ᵥ w) := by
    rw [← hBw]
    conv_lhs => rw [hsplit]
    rw [add_mulVec, dotProduct_add, dot_antiPart_eq_commutator]
    ring
  -- the symmetric part
  have h2 : energy B (ℓ * w) ≤ (b * √U * M * (d + 2)) ^ 2 * E := by
    have h3 := hB.product ℓ w b (b * d) hb hℓ hℓs
    rw [hEw] at h3
    have h4 : c * (b * d) ^ 2 * E ≤ M * (b * d) ^ 2 * (U * E) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (le_mul_of_one_le_left hE0 hU) hE0
        (mul_nonneg hM0 (sq_nonneg _))
    have h5 : M * b ^ 2 * (U * E + areaNormSq w) ≤ M * b ^ 2 * (U * E + M * (U * E)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_assoc M U E]) (mul_nonneg hM0 (sq_nonneg _))
    have h6 : M * (b * d) ^ 2 * (U * E) + M * b ^ 2 * (U * E + M * (U * E)) =
        (b ^ 2 * U * E) * (M * d ^ 2 + M + M ^ 2) := by ring
    have h7 : M * (d : ℝ) ^ 2 + M + M ^ 2 ≤ M ^ 2 * (d + 2) ^ 2 := by
      have h8 : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
      have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg (d : ℝ))
      have h10 : 0 ≤ M ^ 2 * (d : ℝ) := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg d)
      nlinarith
    have h11 : (b * √U * M * (d + 2)) ^ 2 * E = (b ^ 2 * U * E) * (M ^ 2 * (d + 2) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hU0]
      ring
    rw [h11]
    refine h3.trans ((add_le_add h4 h5).trans (h6.le.trans ?_))
    exact mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg (sq_nonneg _) hU0) hE0)
  have h12 : |(ℓ * w) ⬝ᵥ (symPart B *ᵥ w)| ≤ b * √U * M * (d + 2) * E := by
    have h13 := sq_dot_symPart_le hn (ℓ * w) w
    rw [hEw] at h13
    refine abs_le_of_sq_le_sq (h13.trans ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_right h2 hE0).trans_eq ?_
    ring
  -- the skew part
  have h14 : |commutator B ℓ w ⬝ᵥ w| ≤ 3 * M ^ 2 * b * √U * E := by
    have h15 := hB.comm ℓ w w b hb hℓ
    rw [hEw] at h15
    have h16 : √(U * E * E) = √U * E := by
      rw [mul_assoc, Real.sqrt_mul hU0, Real.sqrt_mul_self hE0]
    have h17 : √(areaNormSq w) * √E ≤ M * (√U * E) := by
      have h18 : √(areaNormSq w) ≤ √M * √U * √E := by
        rw [← Real.sqrt_mul hM0, ← Real.sqrt_mul (mul_nonneg hM0 hU0)]
        exact Real.sqrt_le_sqrt hw2
      have h19 : √M ≤ M := by
        rw [Real.sqrt_le_left hM0]
        exact le_self_pow₀ hM two_ne_zero
      calc √(areaNormSq w) * √E ≤ √M * √U * √E * √E :=
            mul_le_mul_of_nonneg_right h18 (Real.sqrt_nonneg _)
        _ = √M * (√U * E) := by
            rw [mul_assoc (√M * √U), Real.mul_self_sqrt hE0, mul_assoc]
        _ ≤ M * (√U * E) := mul_le_mul_of_nonneg_right h19 (mul_nonneg hsU hE0)
    refine h15.trans ?_
    rw [h16]
    have h20 : √U * E ≤ M * (√U * E) := le_mul_of_one_le_left (mul_nonneg hsU hE0) hM
    calc M * b * (√U * E + √(areaNormSq w) * √E + √(areaNormSq w) * √E)
        ≤ M * b * (M * (√U * E) + M * (√U * E) + M * (√U * E)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add h20 h17) h17) (mul_nonneg hM0 hb)
      _ = 3 * M ^ 2 * b * √U * E := by ring
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h21 : b * √U * M * (d + 2) * E ≤ (d + 2) * M ^ 2 * b * √U * E := by
    have h22 : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
    have h23 : 0 ≤ b * √U * (d + 2) * E := by positivity
    have h24 := mul_le_mul_of_nonneg_left h22 h23
    linear_combination h24
  have h25 : 0 ≤ M ^ 2 * b * √U * E := by positivity
  linarith [h12.trans h21]

/-- The pairing of `𝖠_C v` with a voltage of Lipschitz constant `b`, by the price (2.4), (4.2). -/
theorem abs_voltage_pairing_le (hn : IsNetwork B) (hi : IsIrreducible B) {U M c b : ℝ}
    (hB : HasCellBounds U c M B) (hM : 0 ≤ M) (hb : 0 ≤ b) (q g : Terminal d n → ℝ)
    (hg : HasLipBound g b) : |g ⬝ᵥ (B *ᵥ q)| ≤ √(2 * M) * b * √(energy B q) := by
  have h0 : IsZeroTotal (0 : Terminal d n → ℝ) := by simp [IsZeroTotal]
  have h1 := PriceN2.sq_pairPairing_le hn hi q g (isZeroTotal_mulVec hn q) h0
  have h2 : pairPairing q (B *ᵥ q) g 0 = g ⬝ᵥ (B *ᵥ q) := by
    rw [pairPairing, dotProduct_zero, zero_add, dotProduct_comm]
  rw [h2, price_self hn] at h1
  have h3 := hB.voltage g b hb hg
  have hE0 : 0 ≤ energy B q := hn.energy_nonneg q
  have h4 : √(2 * M) * b * √(energy B q) = √(2 * energy B q * (M * b ^ 2)) := by
    rw [show 2 * energy B q * (M * b ^ 2) = (2 * M) * b ^ 2 * energy B q by ring,
      Real.sqrt_mul (mul_nonneg (mul_nonneg zero_le_two hM) (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg zero_le_two hM), Real.sqrt_sq hb]
  rw [h4]
  exact Real.abs_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hE0)))

theorem sq_areaMean_le_mass (hd : 1 ≤ d) (q m : Terminal d n → ℝ)
    (hm : ∀ a, contactArea d n ≤ m a) : areaMean q ^ 2 ≤ ∑ a, m a * q a ^ 2 := by
  refine (W9.sq_areaMean_le hd q).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hm a) (sq_nonneg _)

/-- The pair `X_v = (v, √U 𝖠 v)` against a pair `(f, h)`. -/
theorem abs_pairPairing_le (hn : IsNetwork B) (hi : IsIrreducible B) {U : ℝ} (hU : 0 < U)
    (q f h : Terminal d n → ℝ) (hh : IsZeroTotal h) :
    |q ⬝ᵥ h + √U * (f ⬝ᵥ (B *ᵥ q))| ≤ √U * √(2 * energy B q * unitPrice U B f h) := by
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  have hh' : IsZeroTotal ((√U)⁻¹ • h) := PriceN2.isZeroTotal_smul hh _
  have h1 := PriceN2.sq_pairPairing_le hn hi q f (isZeroTotal_mulVec hn q) hh'
  rw [price_self hn] at h1
  have h2 : q ⬝ᵥ h + √U * (f ⬝ᵥ (B *ᵥ q)) =
      √U * pairPairing q (B *ᵥ q) f ((√U)⁻¹ • h) := by
    rw [pairPairing, dotProduct_smul, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hsU.ne',
      one_mul, dotProduct_comm (B *ᵥ q)]
  rw [h2, abs_mul, abs_of_pos hsU]
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt h1) hsU.le

/-! ## Flat data -/

theorem hasLipBound_cellFlatVolt (a : Vec d) :
    HasLipBound (cellFlatVolt (n := n) a) (elen a) := by
  intro x y
  have h : cellFlatVolt a x - cellFlatVolt a y = a ⬝ᵥ (x.point - y.point) := by
    rw [cellFlatVolt, cellFlatVolt, vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_sub]
  rw [h, eucDist, ← elen_eq_sqrt]
  exact abs_dotProduct_le_elen _ _

theorem currentNormSq_flatCurrent_le (q : Vec d) :
    currentNormSq (flatCurrent (n := n) q) ≤ 2 * d * elen q ^ 2 := by
  have hω : 0 < contactArea d n := contactArea_pos d n
  have h : ∀ x : Terminal d n, ‖flatCurrent q x‖ ^ 2 / contactArea d n ≤
      contactArea d n * elen q ^ 2 := by
    intro x
    have h1 : |vecDot q x.normal| ≤ elen q := by
      rw [vecDot_eq_dotProduct, Terminal.normal, dotProduct_single]
      have h2 : |x.sign| = 1 := by
        unfold Terminal.sign
        split_ifs <;> simp
      rw [abs_mul, h2, mul_one]
      exact abs_apply_le_elen _ _
    rw [div_le_iff₀ hω, flatCurrent, norm_mul, mul_pow, Real.norm_of_nonneg hω.le,
      Real.norm_eq_abs]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← Finset.sum_mul, sum_contactArea]

end HDHC.K11
