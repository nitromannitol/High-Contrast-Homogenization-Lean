module

public import HDHC.Statements.Walk.IterationNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The iteration for real numbers

Proof of `IterationNumbers.Stmt`:
-/

public section

namespace HDHC

namespace W9

/-- `Σ_{l ≤ j} r^{j - l} ≤ (1 - r)⁻¹`. -/
theorem sum_pow_sub_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (j : ℕ) :
    ∑ l ∈ Finset.range (j + 1), r ^ (j - l) ≤ (1 - r)⁻¹ := by
  have h := Finset.sum_range_reflect (fun k => r ^ k) (j + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, Finset.range_eq_Ico]
  refine (geom_sum_Ico_le_of_lt_one (m := 0) h0 h1).trans_eq ?_
  rw [pow_zero, one_div]

/-- One step of the bootstrap: from the bound for `V_l` to the bound for `x_j`. -/
theorem boot_step {x V : ℕ → ℝ} {t A : ℝ} (ht : t < 1) (hA : 0 ≤ A) (j : ℕ)
    (hx : 0 ≤ x j) (hsum : √(x j) ≤
      ∑ l ∈ Finset.range (j + 1), 2 ^ (-((j : ℝ) - l) / 2) * √(V l))
    (hV : ∀ l ≤ j, V l ≤ A * 2 ^ (-(t * l))) :
    x j ≤ (1 - 2 ^ (-(1 - t) / 2)) ^ (-2 : ℤ) * A * 2 ^ (-(t * j)) := by
  set r : ℝ := 2 ^ (-(1 - t) / 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set c : ℝ := √A * 2 ^ (-(t * j) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq : ∀ y : ℝ, √((2 : ℝ) ^ y) = 2 ^ (y / 2) := fun y => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h1 : √(x j) ≤ c * (1 - r)⁻¹ := by
    refine hsum.trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun l => c * r ^ (j - l)) fun l hl => ?_) ?_
    · have hlj : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have h2 : √(V l) ≤ √A * 2 ^ (-(t * l) / 2) := by
        refine (Real.sqrt_le_sqrt (hV l hlj)).trans_eq ?_
        rw [Real.sqrt_mul hA, hsq]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      rw [hc, hr, ← Real.rpow_natCast (2 ^ (-(1 - t) / 2)), ← Real.rpow_mul (by norm_num),
        Nat.cast_sub hlj, mul_left_comm, mul_assoc (√A), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      ring_nf
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pow_sub_le hr0 hr1 j) hc0
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt hx] at h3
  refine h3.trans_eq ?_
  have h4 : (2 : ℝ) ^ (-(t * j) / 2) * 2 ^ (-(t * j) / 2) = 2 ^ (-(t * j)) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  rw [hc, zpow_neg, zpow_ofNat, mul_pow, mul_pow, Real.sq_sqrt hA, inv_pow,
    sq (2 ^ (-(t * j) / 2) : ℝ), h4]
  ring

theorem one_le_bootConst (s η : ℕ → ℝ) : ∀ i, 1 ≤ bootConst s η i
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

/-- The closing inequality: the maximum of the energies is controlled by the first one. -/
theorem boot_close {N E q : ℝ} (hE : 0 ≤ E) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : N ^ 2 ≤ (E + q * N / 8) ^ 2 + (1 - q) ^ 2 / 8 * N ^ 2) : N ≤ 4 / 3 * E := by
  by_contra hc
  rw [not_le] at hc
  have hN0 : 0 < N := lt_of_le_of_lt (by positivity) hc
  have h1 : (E + q * N / 8) ^ 2 ≤ ((3 / 4 + q / 8) * N) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith
  have h2 : (3 / 4 + q / 8) ^ 2 + (1 - q) ^ 2 / 8 < 1 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hq1)]
  have h3 := mul_lt_mul_of_pos_right h2 (pow_pos hN0 2)
  nlinarith

end W9

open W9 in
theorem IterationNumbers.proof : IterationNumbers.Stmt := by
  intro n s η x V D e N E₀ hs hsmall hη hE0 hpos hsum hD hmax hxe hboot J
  have hmono : ∀ i j, i ≤ j → j ≤ n → s i ≤ s j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (by omega)).trans (hs.lt_succ _ (by omega)).le
  have hlt : ∀ i ≤ n, s i < 1 := fun i hi => (hmono i n hi le_rfl).trans_lt hs.lt_one
  have hsn : 0 < s n := by
    have h1 := hs.lt_succ 0 hs.pos
    rw [hs.zero] at h1
    exact h1.trans_le (hmono 1 n hs.pos le_rfl)
  have hN2 : 0 ≤ N J ^ 2 := sq_nonneg _
  have hxN : ∀ j ≤ J, x j ≤ N J ^ 2 := fun j hj => (hxe j).1.trans ((hmax J).1 j hj)
  -- one step of the bootstrap
  have hstep : ∀ i < n, (∀ j ≤ J, x j ≤ bootConst s η i * 2 ^ (-(s i * j)) * N J ^ 2) →
      ∀ j ≤ J, x j ≤ bootFactor s i * η i * bootConst s η i *
        (2 ^ (-(s (i + 1) * j)) * N J ^ 2) := by
    intro i hi ih j hj
    have hM := one_le_bootConst s η i
    have hA : 0 ≤ bootConst s η i * η i * N J ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (hη i)) hN2
    have hV := hboot i hi J _ hM ih
    have h1 := boot_step (t := s (i + 1)) (hlt (i + 1) hi) hA j (hpos j).1 (hsum j)
      (fun l hl => (hV l (hl.trans hj)).trans_eq (by ring))
    refine h1.trans_eq ?_
    rw [bootFactor]
    ring
  have hind : ∀ i < n, ∀ j ≤ J, x j ≤ bootConst s η i * 2 ^ (-(s i * j)) * N J ^ 2 := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      simpa [bootConst, hs.zero] using hxN j hj
    | succ i ih =>
      intro hi j hj
      refine (hstep i (by omega) (ih (by omega)) j hj).trans ?_
      rw [mul_assoc (bootConst s η (i + 1))]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hN2)
  have hdecay : ∀ j ≤ J, x j ≤ bootTarget (s n) * 2 ^ (-(s n * j)) * N J ^ 2 := by
    intro j hj
    have hn1 : n - 1 < n := Nat.sub_lt hs.pos one_pos
    have h1 := hstep (n - 1) hn1 (hind (n - 1) hn1) j hj
    rw [Nat.sub_add_cancel hs.pos] at h1
    refine h1.trans ?_
    rw [mul_assoc (bootTarget (s n))]
    exact mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by positivity) hN2)
  refine ⟨hdecay, ?_⟩
  set q : ℝ := 2 ^ (-(s n) / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hNJ : 0 ≤ N J := (hpos J).2.2.2
  have hϑ : bootTarget (s n) = (1 - q) ^ 2 / 8 := by rw [bootTarget, hq]
  -- the increments
  have hDle : ∀ i, 1 ≤ i → i ≤ J → √(D i) ≤ (1 - q) / 8 * q ^ i * N J := by
    intro i hi1 hiJ
    have h2 : (2 : ℝ) ^ (-(s n * i)) = (q ^ i) ^ 2 := by
      rw [hq, ← pow_mul, ← Real.rpow_natCast (2 ^ (-(s n) / 2)), ← Real.rpow_mul (by norm_num)]
      push_cast
      ring_nf
    have h1 : D i ≤ ((1 - q) / 8 * q ^ i * N J) ^ 2 := by
      refine (hD i hi1).trans ?_
      have h3 := hdecay i hiJ
      rw [hϑ, h2] at h3
      linear_combination h3 / 8
    have h4 : 0 ≤ (1 - q) / 8 := by linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hsumD : ∀ j ≤ J, ∑ i ∈ Finset.Icc 1 j, √(D i) ≤ q * N J / 8 := by
    intro j hj
    have h1 : ∑ i ∈ Finset.Icc 1 j, q ^ i ≤ q / (1 - q) := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      refine (geom_sum_Ico_le_of_lt_one (m := 1) hq0 hq1).trans_eq ?_
      rw [pow_one]
    refine (Finset.sum_le_sum (g := fun i => (1 - q) / 8 * N J * q ^ i) fun i hi => ?_).trans ?_
    · rw [Finset.mem_Icc] at hi
      exact (hDle i hi.1 (hi.2.trans hj)).trans_eq (by ring)
    · rw [← Finset.mul_sum]
      have h4 : 0 ≤ (1 - q) / 8 := by linarith
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg h4 hNJ)).trans_eq ?_
      have h5 : (1 - q) ≠ 0 := by linarith
      field_simp
  obtain ⟨j, hj, hej⟩ := (hmax J).2
  refine boot_close (Real.sqrt_nonneg _) hq0 hq1.le ?_
  rw [← hej]
  refine (hxe j).2.trans (add_le_add ?_ ?_)
  · have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 j, √(D i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) h0)
      (add_le_add le_rfl (hsumD j hj)) 2
  · have h1 := hdecay j hj
    rw [hϑ] at h1
    rw [hej]
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ?_) ?_)
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.2 (mul_nonneg hsn.le (Nat.cast_nonneg _)))
    · exact hN2

end HDHC
