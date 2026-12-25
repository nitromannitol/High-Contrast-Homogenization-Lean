module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Proofs.Compact.LocalMeasurement.Jet
public import HDHC.Proofs.Compact.LocalMeasurement.Skew
import HDHC.Proofs.Compact.EllipsoidStartSet.Sample

/-!
# Boxes about a far cell

Helper of `EllipsoidStartSet.Stmt`. The boxes about a cell in range lie in the large ball; a box
about a far contact contains no data and no neighbour of data; the number of cells in range.
-/

public section

open Matrix MeasureTheory

namespace HDHC.C17b

open K11

variable {d n : ℕ}

/-- `k ≤ Λ^k` for `Λ ≥ 2`. -/
theorem nat_le_rpow {Λ : ℝ} (hΛ : 2 ≤ Λ) (k : ℕ) : (k : ℝ) ≤ Λ ^ (k : ℝ) := by
  have h1 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [Real.rpow_natCast]
  exact h1.trans (pow_le_pow_left₀ zero_le_two hΛ _)

theorem two_pow_le_rpow {Λ : ℝ} (hΛ : 2 ≤ Λ) (k : ℕ) : (2 : ℝ) ^ k ≤ Λ ^ (k : ℝ) := by
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ zero_le_two hΛ _

theorem sqrt_natCast_le (d : ℕ) (hd : 1 ≤ d) : √(d : ℝ) ≤ d := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
  exact le_self_pow₀ (by exact_mod_cast hd) two_ne_zero

/-- A box about a cell in range lies in the ball of radius `(Λt)^{Y+5}`. -/
theorem box_subset_ball {Λ t b' G Y : ℝ} (hΛ : 2 ≤ Λ) (ht : 1 ≤ t) (hd : 1 ≤ d)
    {O : Mat d} (hO : Oᵀ * O = 1) {z : Fin d → ℤ} {x₀ : Vec d} {r : Fin d → ℝ} (I : ℕ)
    (hr : ∀ ν, r ν ≤ (d + I * Λ ^ G) * t) (hz : ‖intVec z - x₀‖ ≤ Λ ^ b' * t ^ 3 + 1)
    (hbY : b' + d ≤ Y) (hdd : (d : ℝ) ^ 2 ≤ Y) (hYI : d * I + G ≤ Y) :
    frameBox O (intVec z) r ⊆ ellipsoid x₀ ((Λ * t) ^ (Y + 5) • 1) := by
  intro q hq
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLpos : ∀ p : ℝ, 0 < Λ ^ p := fun p => Real.rpow_pos_of_pos hΛ0 p
  have hLp : ∀ p q : ℝ, p ≤ q → Λ ^ p ≤ Λ ^ q := fun p q h =>
    Real.rpow_le_rpow_of_exponent_le hΛ1 h
  have hLadd : ∀ p q : ℝ, Λ ^ p * Λ ^ q = Λ ^ (p + q) := fun p q => (Real.rpow_add hΛ0 p q).symm
  have hsqd := sqrt_natCast_le d hd
  have hY0 : 0 ≤ Y := (sq_nonneg _).trans hdd
  have hΛt : 0 < (Λ * t) ^ (Y + 5) := Real.rpow_pos_of_pos (mul_pos hΛ0 ht0) _
  set X : ℝ := (d + I * Λ ^ G) * t with hX
  have hX0 : 0 ≤ X := by
    have := (hLpos G).le
    positivity
  have h6 : elen (q - intVec z) ≤ d * X := by
    have hOt : Oᵀᵀ * Oᵀ = 1 := by
      rw [transpose_transpose]
      exact mul_eq_one_comm.1 hO
    rw [← elen_orthogonal_mulVec hOt]
    exact (elen_le_of_abs_le hX0 fun ν => (hq ν).trans (hr ν)).trans
      (mul_le_mul_of_nonneg_right hsqd hX0)
  have h7 : elen (intVec z - x₀) ≤ d * (Λ ^ b' * t ^ 3 + 1) :=
    (elen_le_sqrt_mul_norm _).trans (mul_le_mul hsqd hz (norm_nonneg _) hdr)
  have h10 : elen (q - x₀) ≤ d * X + d * (Λ ^ b' * t ^ 3 + 1) := by
    rw [show q - x₀ = (q - intVec z) + (intVec z - x₀) by abel]
    exact (elen_add_le _ _).trans (add_le_add h6 h7)
  have ht3 : t ≤ t ^ 3 := le_self_pow₀ ht (by norm_num)
  have ht31 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have hdd' : (d : ℝ) * d ≤ Λ ^ Y := by
    have h11 := nat_le_rpow hΛ (d * d)
    push_cast at h11
    exact h11.trans (hLp _ _ (by rw [← sq]; exact hdd))
  have hdd1 : (d : ℝ) ≤ Λ ^ Y := le_trans (by exact_mod_cast Nat.le_mul_self d) hdd'
  have hdI : (d : ℝ) * I * Λ ^ G ≤ Λ ^ Y := by
    have h11 := nat_le_rpow hΛ (d * I)
    push_cast at h11
    refine (mul_le_mul_of_nonneg_right h11 (hLpos _).le).trans ?_
    rw [hLadd]
    exact hLp _ _ hYI
  have h12 : d * X + d * (Λ ^ b' * t ^ 3 + 1) ≤ 4 * (Λ ^ Y * t ^ 3) := by
    have e1 : d * X = (d * d) * t + (d * I * Λ ^ G) * t := by
      rw [hX]
      ring
    have e2 : (d * d) * t ≤ Λ ^ Y * t ^ 3 := mul_le_mul hdd' ht3 ht0.le (hLpos _).le
    have e3 : (d * I * Λ ^ G) * t ≤ Λ ^ Y * t ^ 3 := mul_le_mul hdI ht3 ht0.le (hLpos _).le
    have e5 : (d : ℝ) * Λ ^ b' ≤ Λ ^ Y := by
      refine (mul_le_mul_of_nonneg_right (nat_le_rpow hΛ d) (hLpos _).le).trans ?_
      rw [hLadd, add_comm]
      exact hLp _ _ hbY
    have e6 : (d : ℝ) ≤ Λ ^ Y * t ^ 3 := le_trans hdd1 (le_mul_of_one_le_right (hLpos _).le ht31)
    have e7 : (d : ℝ) * (Λ ^ b' * t ^ 3) ≤ Λ ^ Y * t ^ 3 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right e5 (pow_nonneg ht0.le _)
    rw [e1, mul_add, mul_one]
    linear_combination e2 + e3 + e6 + e7
  have h15 : 4 * (Λ ^ Y * t ^ 3) < (Λ * t) ^ (Y + 5) := by
    rw [Real.mul_rpow hΛ0.le ht0.le, ← mul_assoc]
    have h17 : t ^ 3 ≤ t ^ (Y + 5) := by
      rw [show t ^ 3 = t ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast t 3).symm]
      refine Real.rpow_le_rpow_of_exponent_le ht ?_
      push_cast
      linarith only [hY0]
    have h19 : 4 * Λ ^ Y < Λ ^ (Y + 5) := by
      rw [← hLadd, mul_comm (Λ ^ Y)]
      refine mul_lt_mul_of_pos_right ?_ (hLpos _)
      have h20 := two_pow_le_rpow hΛ 5
      norm_num at h20 ⊢
      linarith only [h20]
    exact mul_lt_mul h19 h17 (pow_pos ht0 _) (hLpos _).le
  have h9 : elen (q - x₀) < (Λ * t) ^ (Y + 5) := lt_of_le_of_lt (h10.trans h12) h15
  refine ⟨((Λ * t) ^ (Y + 5))⁻¹ • (q - x₀), ?_, ?_⟩
  · rw [← elen_sq, elen_smul, abs_of_pos (inv_pos.2 hΛt)]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 hΛt.le) (elen_nonneg _)) ?_ two_ne_zero
    rw [inv_mul_lt_iff₀ hΛt, mul_one]
    exact h9
  · rw [smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hΛt.ne', one_smul, add_sub_cancel]

/-- A contact is close, in the norm of the frame, to data near a box about its cell. -/
theorem elen_inv_le_of_near (hd : 1 ≤ d) {A O : Mat d} {av : Fin d → ℝ}
    (hE : IsEigenbasis A O av) (hA : IsUnit A.det) {k g s : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hinv : ∀ u : Vec d, elen (A⁻¹ *ᵥ u) ≤ k * elen u) (hav : ∀ ν, 0 < av ν ∧ 1 ≤ k * av ν)
    {I i : ℕ} (hi : i ≤ I) {x₀ : Vec d} (y : Contact d n) (z' z'' : Fin d → ℤ)
    (hz' : z' ∈ cellsMeeting (frameBox O (intVec y.1) fun ν => d + i * (g * av ν)))
    (hzz : ∀ j, |z'' j - z' j| ≤ 1) (hs : elen (A⁻¹ *ᵥ (intVec z'' - x₀)) ≤ s) :
    elen (A⁻¹ *ᵥ (y.point - x₀)) ≤ 4 * d * k + d * (d * k + I * g) + s := by
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsqd := sqrt_natCast_le d hd
  obtain ⟨yq, hyq, hq⟩ := hz'
  set q : Vec d := intVec z' + yq with hqdef
  have hsplit : y.point - x₀ = (y.point - intVec y.1) + (intVec y.1 - q) +
      (q - intVec z'') + (intVec z'' - x₀) := by abel
  have hnear : ∀ u : Vec d, elen u ≤ 2 * d → elen (A⁻¹ *ᵥ u) ≤ k * (2 * d) :=
    fun u hu => (hinv u).trans (mul_le_mul_of_nonneg_left hu hk)
  have p1 : elen (A⁻¹ *ᵥ (y.point - intVec y.1)) ≤ k * (2 * d) := by
    refine hnear _ ?_
    have h1 : y.point - intVec y.1 = (topTerminal y.2).point := by
      have h2 : y.point = intVec y.1 + (topTerminal y.2).point := rfl
      rw [h2, add_sub_cancel_left]
    rw [h1]
    refine (elen_le_of_mem_closedCell (point_mem_closedCell _)).trans ?_
    linarith only [hdr]
  have p3 : elen (A⁻¹ *ᵥ (q - intVec z'')) ≤ k * (2 * d) := by
    refine hnear _ ?_
    have h1 : ∀ j, |(q - intVec z'') j| ≤ 2 := by
      intro j
      have h2 := abs_le.1 (hyq j)
      have h3 : |((z' j : ℝ) - z'' j)| ≤ 1 := by
        have h4 := hzz j
        rw [abs_sub_comm] at h4
        exact_mod_cast h4
      have h5 := abs_le.1 h3
      rw [hqdef]
      simp only [Pi.sub_apply, Pi.add_apply, intVec]
      rw [abs_le]
      constructor <;> linarith only [h2.1, h2.2, h5.1, h5.2]
    refine (elen_le_of_abs_le zero_le_two h1).trans ?_
    have := mul_le_mul_of_nonneg_right hsqd zero_le_two
    linarith only [this]
  have p2 : elen (A⁻¹ *ᵥ (intVec y.1 - q)) ≤ d * (d * k + I * g) := by
    have h0 : 0 ≤ (d : ℝ) * k + I * g := by positivity
    have h1 : ∀ ν, |(Oᵀ *ᵥ (q - intVec y.1)) ν| ≤ av ν * (d * k + I * g) := by
      intro ν
      refine (hq ν).trans ?_
      have h2 : (i : ℝ) * (g * av ν) ≤ I * (g * av ν) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (mul_nonneg hg (hav ν).1.le)
      have h3 : (d : ℝ) ≤ d * (k * av ν) := le_mul_of_one_le_right hdr (hav ν).2
      linear_combination h2 + h3
    have h4 := elen_inv_le hE (fun i => (hav i).1) hA (q - intVec y.1) h0 h1
    rw [← neg_sub, mulVec_neg, elen_neg]
    exact h4.trans (mul_le_mul_of_nonneg_right hsqd h0)
  rw [hsplit, mulVec_add, mulVec_add, mulVec_add]
  refine le_trans ((elen_add_le _ _).trans (add_le_add ((elen_add_le _ _).trans
    (add_le_add ((elen_add_le _ _).trans (add_le_add p1 p2)) p3)) hs)) (le_of_eq ?_)
  ring

/-- The cells of the contacts within distance `R` of `x₀`. -/
theorem exists_range (x₀ : Vec d) {R : ℝ} (hR : 1 ≤ R) :
    ∃ Zr : Finset (Fin d → ℤ), (∀ y : Contact d n, ‖y.point - x₀‖ ≤ R →
      y.1 ∈ Zr ∧ ‖intVec y.1 - x₀‖ ≤ R + 1) ∧ (Zr.card : ℝ) ≤ (16 * R) ^ d := by
  refine ⟨Finset.Icc (fun i => ⌊x₀ i⌋ - ⌈R⌉ - 2) (fun i => ⌊x₀ i⌋ + ⌈R⌉ + 2), ?_, ?_⟩
  · intro y hy
    have hoff := point_mem_closedCell (topTerminal y.2)
    have hyp : y.point = intVec y.1 + (topTerminal y.2).point := rfl
    have h1 : ∀ i, |(y.1 i : ℝ) - x₀ i| ≤ R + 1 / 2 := by
      intro i
      have h2 := (norm_le_pi_norm (y.point - x₀) i).trans hy
      rw [Pi.sub_apply, Real.norm_eq_abs, hyp, Pi.add_apply] at h2
      have h3 := abs_le.1 h2
      have h4 := abs_le.1 (hoff i)
      simp only [intVec] at h3
      rw [abs_le]
      constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2]
    have hc := Int.le_ceil R
    refine ⟨Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · have h2 := (abs_le.1 (h1 i)).1
      have h3 := Int.floor_le (x₀ i)
      have h4 : ((⌊x₀ i⌋ - ⌈R⌉ - 2 : ℤ) : ℝ) ≤ (y.1 i : ℝ) := by
        push_cast
        linarith only [h2, h3, hc]
      exact_mod_cast h4
    · have h2 := (abs_le.1 (h1 i)).2
      have h3 := Int.lt_floor_add_one (x₀ i)
      have h4 : (y.1 i : ℝ) ≤ ((⌊x₀ i⌋ + ⌈R⌉ + 2 : ℤ) : ℝ) := by
        push_cast
        linarith only [h2, h3, hc]
      exact_mod_cast h4
    · refine (pi_norm_le_iff_of_nonneg (by linarith only [hR])).2 fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      simp only [intVec]
      exact (h1 i).trans (by linarith only)
  · have h1 : ∀ i : Fin d, (Finset.Icc (⌊x₀ i⌋ - ⌈R⌉ - 2) (⌊x₀ i⌋ + ⌈R⌉ + 2)).card =
        (2 * ⌈R⌉ + 5).toNat := fun i => by
      rw [Int.card_Icc]
      congr 1
      ring
    have h3 : (((2 * ⌈R⌉ + 5).toNat : ℕ) : ℝ) ≤ 16 * R := by
      have h4 : 0 ≤ 2 * ⌈R⌉ + 5 := by
        have : 0 ≤ ⌈R⌉ := Int.ceil_nonneg (zero_le_one.trans hR)
        omega
      have h5 : (((2 * ⌈R⌉ + 5).toNat : ℕ) : ℝ) = 2 * (⌈R⌉ : ℝ) + 5 := by
        have h6 : (((2 * ⌈R⌉ + 5).toNat : ℕ) : ℤ) = 2 * ⌈R⌉ + 5 := Int.toNat_of_nonneg h4
        exact_mod_cast h6
      have h7 := Int.ceil_lt_add_one R
      rw [h5]
      linarith only [h7, hR]
    rw [Pi.card_Icc, Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 d

end HDHC.C17b
