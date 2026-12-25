module

public import HDHC.Proofs.Compact.LocalMeasurement.Jet
public import HDHC.Proofs.Compact.LocalMeasurement.Skew
import HDHC.Proofs.Compact.EllipsoidStartSet.Geometry

/-!
# Constants

Helper of `EllipsoidStartSet.Stmt`. A contact outside the set of starts is far from the data, and
the two contributions to the sum have the required decay.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.C17b

open K11

variable {d n : ℕ}

/-- A contact outside the set of starts is far from the data, in the norm of the frame. -/
theorem far_of_not_mem {Λ t κ b G δ U C b' R0 : ℝ} {I : ℕ} (hΛ : 2 ≤ Λ) (ht : 1 ≤ t)
    (hd : 1 ≤ d) (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hG : 0 ≤ G)
    (hU : 0 < U) (hUt : U ≤ t) {A : Mat d} (hA : IsUnit A.det)
    (hAup : ∀ u : Vec d, elen (A *ᵥ u) ≤ Λ ^ (κ / 2) * √U * elen u) {y : Contact d n}
    {x₀ : Vec d} (hC : C = κ / 2 + b + G + 6 * d ^ 2 + 3) (hR : R0 = Λ ^ C * t ^ δ * √(t / U))
    (hb'0 : 0 ≤ b') (hthC : Λ ^ (C + κ / 2) ≤ t) (hdI : (d : ℝ) * I ≤ t ^ (δ / 2))
    (hnot : (∃ w : Vec d, vecNormSq w < 1 ∧ y.point = x₀ + (R0 • A) *ᵥ w) →
      ‖y.point - x₀‖ ≤ Λ ^ b' * t ^ 2 → False) :
    4 * d * Λ ^ (κ / 2) + d * (d * Λ ^ (κ / 2) + I * (Λ ^ G * t ^ (δ / 2) * √(t / U))) +
      Λ ^ b * √(t / U) < elen (A⁻¹ *ᵥ (y.point - x₀)) := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLpos : ∀ p : ℝ, 0 < Λ ^ p := fun p => Real.rpow_pos_of_pos hΛ0 p
  have hLp : ∀ p q : ℝ, p ≤ q → Λ ^ p ≤ Λ ^ q := fun p q h =>
    Real.rpow_le_rpow_of_exponent_le hΛ1 h
  have hLadd : ∀ p q : ℝ, Λ ^ p * Λ ^ q = Λ ^ (p + q) := fun p q => (Real.rpow_add hΛ0 p q).symm
  set k : ℝ := Λ ^ (κ / 2) with hk
  have hk0 : 0 ≤ k := (hLpos _).le
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  set a0 : ℝ := √(t / U) with ha0
  have ha01 : 1 ≤ a0 := by
    rw [ha0, Real.one_le_sqrt, one_le_div hU]
    exact hUt
  have ha00 : 0 ≤ a0 := Real.sqrt_nonneg _
  have ha0U : a0 * √U = √t := by
    rw [ha0, Real.sqrt_div' _ hU.le, div_mul_cancel₀ _ hsU.ne']
  have helen1 : ∀ w : Vec d, vecNormSq w < 1 → elen w ≤ 1 := by
    intro w hw
    have h1 : elen w ^ 2 < 1 := by rwa [elen_sq]
    nlinarith only [h1, elen_nonneg w]
  have htd : 1 ≤ t ^ δ := Real.one_le_rpow ht hδ0.le
  have hR00 : 0 < R0 := by
    rw [hR]
    exact mul_pos (mul_pos (hLpos _) (Real.rpow_pos_of_pos ht0 _)) (zero_lt_one.trans_le ha01)
  have hfar : R0 ≤ elen (A⁻¹ *ᵥ (y.point - x₀)) := by
    by_contra hcon
    rw [not_le] at hcon
    set v : Vec d := R0⁻¹ • (A⁻¹ *ᵥ (y.point - x₀)) with hv
    have hv1 : vecNormSq v < 1 := by
      rw [← elen_sq, hv, elen_smul, abs_of_pos (inv_pos.2 hR00)]
      refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 hR00.le) (elen_nonneg _)) ?_ two_ne_zero
      rwa [inv_mul_lt_iff₀ hR00, mul_one]
    have hv2 : y.point = x₀ + (R0 • A) *ᵥ v := by
      rw [hv, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hR00.ne', one_smul,
        mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec, add_sub_cancel]
    refine hnot ⟨v, hv1, hv2⟩ ?_
    have h1 : ‖y.point - x₀‖ ≤ Λ ^ (C + κ / 2) * t ^ (δ + 1 / 2) := by
      have h2 : y.point - x₀ = R0 • (A *ᵥ v) := by
        rw [hv2, add_sub_cancel_left, smul_mulVec]
      refine (norm_le_elen _).trans ?_
      rw [h2, elen_smul, abs_of_pos hR00]
      have h3 : elen (A *ᵥ v) ≤ k * √U :=
        (hAup v).trans (mul_le_of_le_one_right (mul_nonneg hk0 (Real.sqrt_nonneg _))
          (helen1 v hv1))
      refine (mul_le_mul_of_nonneg_left h3 hR00.le).trans_eq ?_
      rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow, ← ha0U, hR, hk, ← hLadd]
      ring
    refine h1.trans ?_
    have h4 : Λ ^ (C + κ / 2) * t ^ (δ + 1 / 2) ≤ t ^ 2 := by
      have h5 : t * t ^ (δ + 1 / 2) ≤ t ^ 2 := by
        have h6 : t * t ^ (δ + 1 / 2) = t ^ (1 + (δ + 1 / 2)) := by
          rw [Real.rpow_add ht0 1, Real.rpow_one]
        rw [h6, show t ^ 2 = t ^ ((2 : ℕ) : ℝ) from (Real.rpow_natCast t 2).symm]
        refine Real.rpow_le_rpow_of_exponent_le ht ?_
        push_cast
        linarith only [hδ4]
      exact (mul_le_mul_of_nonneg_right hthC (Real.rpow_nonneg ht0.le _)).trans h5
    exact h4.trans (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hΛ1 hb'0))
  refine lt_of_lt_of_le ?_ hfar
  have hsum : 4 * d * k + d * (d * k + I * (Λ ^ G * t ^ (δ / 2) * a0)) + Λ ^ b * a0 ≤
      (5 * d ^ 2 * k + Λ ^ b + Λ ^ G) * (t ^ δ * a0) := by
    have hdd : (d : ℝ) ≤ d ^ 2 := le_self_pow₀ (by exact_mod_cast hd) two_ne_zero
    have hta : 1 ≤ t ^ δ * a0 := one_le_mul_of_one_le_of_one_le htd ha01
    have e1 : 4 * d * k + d * (d * k) ≤ (5 * d ^ 2 * k) * (t ^ δ * a0) := by
      have h1 := mul_le_mul_of_nonneg_left hdd (show 0 ≤ 4 * k by positivity)
      have h2 : 4 * d * k + d * (d * k) ≤ 5 * d ^ 2 * k := by linear_combination h1
      exact h2.trans (le_mul_of_one_le_right (by positivity) hta)
    have e2 : (d : ℝ) * (I * (Λ ^ G * t ^ (δ / 2) * a0)) ≤ Λ ^ G * (t ^ δ * a0) := by
      have h1 : t ^ (δ / 2) * t ^ (δ / 2) = t ^ δ := by
        rw [← Real.rpow_add ht0, add_halves]
      have h2 := mul_le_mul_of_nonneg_right hdI
        (mul_nonneg (mul_nonneg (hLpos G).le (Real.rpow_nonneg ht0.le (δ / 2))) ha00)
      refine le_trans (le_of_eq ?_) (h2.trans_eq ?_)
      · ring
      · rw [← h1]
        ring
    have e3 : Λ ^ b * a0 ≤ Λ ^ b * (t ^ δ * a0) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha00 htd) (hLpos _).le
    linear_combination e1 + e2 + e3
  have hfin : 5 * d ^ 2 * k + Λ ^ b + Λ ^ G < Λ ^ C := by
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = κ / 2 + b + G + 6 * d ^ 2 := ⟨_, rfl⟩
    have hCY : C = Y + 3 := by rw [hC, hY]
    have hd2 : (0 : ℝ) ≤ d ^ 2 := sq_nonneg _
    have h1 : 5 * (d : ℝ) ^ 2 * k ≤ Λ ^ Y := by
      have h2 : 5 * (d : ℝ) ^ 2 ≤ Λ ^ (6 * (d : ℝ) ^ 2) := by
        have h3 := nat_le_rpow hΛ (6 * d ^ 2)
        push_cast at h3
        exact le_trans (by linarith only [hd2]) h3
      refine (mul_le_mul_of_nonneg_right h2 hk0).trans ?_
      rw [hk, hLadd]
      exact hLp _ _ (by linarith only [hb, hG, hY])
    have h5 : Λ ^ b ≤ Λ ^ Y := hLp _ _ (by linarith only [hκ, hG, hY, hd2])
    have h6 : Λ ^ G ≤ Λ ^ Y := hLp _ _ (by linarith only [hκ, hb, hY, hd2])
    have h7 : 3 * Λ ^ Y < Λ ^ C := by
      rw [hCY, ← hLadd, mul_comm (Λ ^ Y)]
      refine mul_lt_mul_of_pos_right ?_ (hLpos _)
      have h8 := two_pow_le_rpow hΛ 3
      norm_num at h8 ⊢
      linarith only [h8]
    linarith only [h1, h5, h6, h7]
  refine lt_of_le_of_lt hsum ?_
  rw [hR, mul_assoc (Λ ^ C)]
  exact mul_lt_mul_of_pos_right hfin
    (mul_pos (Real.rpow_pos_of_pos ht0 _) (zero_lt_one.trans_le ha01))

/-- The good set and the bad set give the required decay. -/
theorem final_bound {Λ t δ B p p11 p21 b' C7 D0 q coef : ℝ} {I : ℕ} (hΛ : 2 ≤ Λ) (ht : 1 ≤ t)
    (hB : 0 ≤ B) (hI : p + 3 * d + 1 ≤ 3 * δ * I / 8)
    (hC7 : 0 ≤ C7) (hp11 : 0 ≤ p11) (hp21 : 0 ≤ p21) (hb' : 0 ≤ b') (N : ℕ)
    (hN : (N : ℝ) ≤ Λ ^ (4 * d + b' * d) * t ^ (3 * d))
    (hq : q = Λ ^ C7 * t ^ (δ / 8) * D0⁻¹) (hD : D0 = t ^ (δ / 2))
    (hcoef : coef = (N + 1) * q ^ I * 3) :
    ENNReal.ofReal coef * ENNReal.ofReal (Λ ^ p11 * t * B) +
        ENNReal.ofReal (Λ ^ C7 * t ^ (-(2 * (p + 1)))) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Λ ^ p21 * t * B) ≤
      ENNReal.ofReal (Λ ^ (4 * d + b' * d + 2 + C7 * I + p11 + C7 + p21 + 2) * t ^ (-p) * B) := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLpos : ∀ x : ℝ, 0 < Λ ^ x := fun x => Real.rpow_pos_of_pos hΛ0 x
  have hTpos : ∀ x : ℝ, 0 < t ^ x := fun x => Real.rpow_pos_of_pos ht0 x
  have hLp : ∀ x y : ℝ, x ≤ y → Λ ^ x ≤ Λ ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hΛ1 h
  have hLadd : ∀ x y : ℝ, Λ ^ x * Λ ^ y = Λ ^ (x + y) := fun x y => (Real.rpow_add hΛ0 x y).symm
  have hTadd : ∀ x y : ℝ, t ^ x * t ^ y = t ^ (x + y) := fun x y => (Real.rpow_add ht0 x y).symm
  have hq' : q = Λ ^ C7 * t ^ (-(3 * δ / 8)) := by
    rw [hq, hD, ← Real.rpow_neg ht0.le, mul_assoc, hTadd]
    ring_nf
  have hq0 : 0 ≤ q := by
    rw [hq']
    exact (mul_pos (hLpos _) (hTpos _)).le
  have hqI : q ^ I ≤ Λ ^ (C7 * I) * t ^ (-(p + 3 * d + 1)) := by
    rw [hq', mul_pow, ← Real.rpow_natCast (Λ ^ C7), ← Real.rpow_mul hΛ0.le,
      ← Real.rpow_natCast (t ^ (-(3 * δ / 8))), ← Real.rpow_mul ht0.le]
    refine mul_le_mul_of_nonneg_left ?_ (hLpos _).le
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    linear_combination hI
  set X0 : ℝ := 4 * d + b' * d with hX0
  have hX00 : 0 ≤ X0 := by positivity
  have hN1 : (N : ℝ) + 1 ≤ 2 * (Λ ^ X0 * t ^ (3 * d)) := by
    have h1 : 1 ≤ Λ ^ X0 * t ^ (3 * d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hΛ1 hX00) (one_le_pow₀ ht)
    linarith only [hN, h1]
  have ht3d : (t : ℝ) ^ (3 * d) = t ^ (3 * (d : ℝ)) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hco : coef ≤ 6 * (Λ ^ (X0 + C7 * I) * t ^ (-(p + 1))) := by
    rw [hcoef]
    have h1 := mul_le_mul hN1 hqI (pow_nonneg hq0 _)
      (mul_nonneg zero_le_two (mul_nonneg (hLpos _).le (pow_nonneg ht0.le _)))
    refine (mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
    have h2 : t ^ (3 * (d : ℝ)) * t ^ (-(p + 3 * d + 1)) = t ^ (-(p + 1)) := by
      rw [hTadd]
      ring_nf
    rw [ht3d, ← h2, ← hLadd X0]
    ring
  have hcoef0 : 0 ≤ coef := by
    rw [hcoef]
    have := pow_nonneg hq0 I
    positivity
  have hhalf : ENNReal.ofReal (Λ ^ C7 * t ^ (-(2 * (p + 1)))) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Λ ^ (C7 / 2) * t ^ (-(p + 1))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_pos (hLpos _) (hTpos _)).le (by norm_num),
      Real.mul_rpow (hLpos _).le (hTpos _).le, ← Real.rpow_mul hΛ0.le, ← Real.rpow_mul ht0.le]
    ring_nf
  have htt : t ^ (-(p + 1)) * t = t ^ (-p) := by
    conv_lhs => arg 2; rw [← Real.rpow_one t]
    rw [hTadd]
    ring_nf
  have h1 : coef * (Λ ^ p11 * t * B) ≤ 6 * (Λ ^ (X0 + C7 * I + p11) * t ^ (-p) * B) := by
    refine (mul_le_mul_of_nonneg_right hco
      (mul_nonneg (mul_nonneg (hLpos _).le ht0.le) hB)).trans_eq ?_
    rw [← hLadd (X0 + C7 * I) p11, ← htt]
    ring
  have h2 : Λ ^ (C7 / 2) * t ^ (-(p + 1)) * (Λ ^ p21 * t * B) =
      Λ ^ (C7 / 2 + p21) * t ^ (-p) * B := by
    rw [← hLadd (C7 / 2) p21, ← htt]
    ring
  rw [hhalf, ← ENNReal.ofReal_mul hcoef0,
    ← ENNReal.ofReal_mul (mul_pos (hLpos _) (hTpos _)).le,
    ← ENNReal.ofReal_add (mul_nonneg hcoef0 (mul_nonneg (mul_nonneg (hLpos _).le ht0.le) hB))
      (mul_nonneg (mul_pos (hLpos _) (hTpos _)).le
        (mul_nonneg (mul_nonneg (hLpos _).le ht0.le) hB))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h2]
  set Z : ℝ := 4 * d + b' * d + 2 + C7 * I + p11 + C7 + p21 + 2 with hZ
  set W : ℝ := X0 + C7 * I + p11 + C7 + p21 with hW
  have hCI : 0 ≤ C7 * I := mul_nonneg hC7 (Nat.cast_nonneg _)
  have e1 : Λ ^ (X0 + C7 * I + p11) ≤ Λ ^ W := hLp _ _ (by linarith only [hC7, hp21, hW])
  have e2 : Λ ^ (C7 / 2 + p21) ≤ Λ ^ W :=
    hLp _ _ (by linarith only [hC7, hp11, hX00, hCI, hW])
  have e3 : 7 * Λ ^ W ≤ Λ ^ Z := by
    have h3 : Z = W + 4 := by rw [hZ, hW, hX0]; ring
    rw [h3, ← hLadd W 4, mul_comm (Λ ^ W)]
    refine mul_le_mul_of_nonneg_right ?_ (hLpos _).le
    have h4 := two_pow_le_rpow hΛ 4
    norm_num at h4 ⊢
    linarith only [h4]
  have hTB : 0 ≤ t ^ (-p) * B := mul_nonneg (hTpos _).le hB
  have f1 := mul_le_mul_of_nonneg_right e1 hTB
  have f2 := mul_le_mul_of_nonneg_right e2 hTB
  have f3 := mul_le_mul_of_nonneg_right e3 hTB
  linear_combination h1 + 6 * f1 + f2 + f3

end HDHC.C17b
