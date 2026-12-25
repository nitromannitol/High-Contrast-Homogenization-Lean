module

public import HDHC.Proofs.Compact.GeneralLoads.Fourier
public import HDHC.Defs.Walk.Space
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summability on `ℤ^d` and the decay of Fourier coefficients

Helper of `GeneralLoads.Stmt`: the series `Σ_n (1 + |n|)^{-s}` for `s ≥ d + 1`, the weighted
Parseval inequality, and the decay of one coefficient of a function of class `C^h`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

variable {d : ℕ}

private theorem tsum_pi_prod (g : ℤ → ℝ≥0∞) (d : ℕ) :
    ∑' n : Fin d → ℤ, ∏ i, g (n i) = (∑' m, g m) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).tsum_eq fun n => ∏ i, g (n i),
      ENNReal.tsum_prod', pow_succ', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [← ih, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => by simp [Fin.consEquiv, Fin.prod_univ_succ]

private theorem summable_int_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun m : ℤ => ((1 + (m.natAbs : ℝ)) ^ p)⁻¹ := by
  have h : Summable fun k : ℕ => ((1 + (k : ℝ)) ^ p)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hp)
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using this
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

theorem natAbs_le_latticeSize (n : Fin d → ℤ) (i : Fin d) : (n i).natAbs ≤ latticeSize n :=
  Finset.le_sup (f := fun i => (n i).natAbs) (Finset.mem_univ i)

/-- The weight `1 + |n|`. -/
noncomputable def freqSize (n : Fin d → ℤ) : ℝ := 1 + (latticeSize n : ℝ)

theorem one_le_freqSize (n : Fin d → ℤ) : 1 ≤ freqSize n :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem freqSize_pos (n : Fin d → ℤ) : 0 < freqSize n :=
  lt_of_lt_of_le one_pos (one_le_freqSize n)

theorem tsum_freqSize_ne_top (hd : 1 ≤ d) {s : ℕ} (hs : d + 1 ≤ s) :
    ∑' n : Fin d → ℤ, ENNReal.ofReal ((freqSize n ^ s)⁻¹) ≠ ∞ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set p : ℝ := 1 + (d : ℝ)⁻¹ with hp
  have hp1 : 1 < p := lt_add_of_pos_right _ (inv_pos.2 hd0)
  set g : ℤ → ℝ≥0∞ := fun m => ENNReal.ofReal (((1 + (m.natAbs : ℝ)) ^ p)⁻¹) with hg
  have hgt : ∑' m, g m ≠ ∞ := (summable_int_rpow hp1).tsum_ofReal_ne_top
  have h : ∀ n : Fin d → ℤ, ENNReal.ofReal ((freqSize n ^ s)⁻¹) ≤ ∏ i, g (n i) := by
    intro n
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, Finset.prod_inv_distrib]
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_)
    have h1 : ∏ i, (1 + ((n i).natAbs : ℝ)) ^ p ≤ ∏ _i : Fin d, freqSize n ^ p := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      exact add_le_add le_rfl (by exact_mod_cast natAbs_le_latticeSize n i)
    refine h1.trans ?_
    have h2 : (freqSize n ^ p) ^ d = freqSize n ^ (d + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (freqSize_pos n).le, ← Real.rpow_natCast]
      congr 1
      rw [hp]
      push_cast
      field_simp
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2]
    exact pow_le_pow_right₀ (one_le_freqSize n) hs
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [tsum_pi_prod g d]
  exact ENNReal.pow_ne_top hgt

theorem summable_freqSize (hd : 1 ≤ d) {s : ℕ} (hs : d + 1 ≤ s) :
    Summable fun n : Fin d → ℤ => (freqSize n ^ s)⁻¹ := by
  refine (ENNReal.summable_toReal (tsum_freqSize_ne_top hd hs)).congr fun n => ?_
  exact ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (freqSize_pos n).le _))

private theorem exists_natAbs_eq (hd : 1 ≤ d) (n : Fin d → ℤ) :
    ∃ j, latticeSize n = (n j).natAbs := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => (n i).natAbs
  exact ⟨j, hj⟩

private theorem freqSize_pow_le (hd : 1 ≤ d) (n : Fin d → ℤ) (k : ℕ) :
    ∃ j, freqSize n ^ k ≤ 2 ^ k * (1 + |(n j : ℝ)| ^ k) := by
  obtain ⟨j, hj⟩ := exists_natAbs_eq hd n
  have h : (latticeSize n : ℝ) = |(n j : ℝ)| := by
    rw [hj, Nat.cast_natAbs, Int.cast_abs]
  refine ⟨j, ?_⟩
  rw [freqSize, h]
  refine (add_pow_le zero_le_one (abs_nonneg _) k).trans ?_
  rw [one_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) (by positivity)

/-- The sum of the squares of the two coefficients. -/
noncomputable def coefSq (f : Vec d → ℝ) (n : Fin d → ℤ) : ℝ :=
  fourierCoef f true n ^ 2 + fourierCoef f false n ^ 2

theorem coefSq_nonneg (f : Vec d → ℝ) (n : Fin d → ℤ) : 0 ≤ coefSq f n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sq_fourierCoef_le_coefSq (f : Vec d → ℝ) (i : Bool) (n : Fin d → ℤ) :
    fourierCoef f i n ^ 2 ≤ coefSq f n := by
  cases i
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

private theorem pow_mul_coefSq_le {f : Vec d → ℝ} (hf : IsNear f) {m : ℕ} (hm : ContDiff ℝ m f)
    (j : Fin d) (n : Fin d → ℤ) :
    |(n j : ℝ)| ^ (2 * m) * coefSq f n ≤ coefSq (dirDeriv j m f) n := by
  rw [coefSq, coefSq, sq_fourierCoef_dirDeriv hf hm j n]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h : (Real.pi * (n j : ℝ)) ^ (2 * m) = |Real.pi * (n j : ℝ)| ^ (2 * m) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [h, abs_mul, abs_of_pos Real.pi_pos]
  refine pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) ?_) _
  exact le_trans (by norm_num) Real.two_le_pi

/-- **The weighted Parseval inequality.** -/
theorem tsum_weight_coefSq (hd : 1 ≤ d) {f : Vec d → ℝ} (hf : IsNear f) {h : ℕ}
    (hm : ContDiff ℝ h f) :
    (Summable fun n => freqSize n ^ (2 * h) * coefSq f n) ∧
      ∑' n, freqSize n ^ (2 * h) * coefSq f n ≤
        4 ^ h * ((2 : ℝ) ^ d)⁻¹ *
          ((∫ ξ, f ξ ^ 2) + ∑ j, ∫ ξ, dirDeriv j h f ξ ^ 2) := by
  have h0 : HasSum (coefSq f) (((2 : ℝ) ^ d)⁻¹ * ∫ ξ, f ξ ^ 2) := hasSum_sq_fourierCoef hf
  have h1 : ∀ j, HasSum (coefSq (dirDeriv j h f))
      (((2 : ℝ) ^ d)⁻¹ * ∫ ξ, dirDeriv j h f ξ ^ 2) := fun j =>
    hasSum_sq_fourierCoef (isNear_dirDeriv hf hm j)
  have hB := (h0.add (hasSum_sum (s := Finset.univ) fun j _ => h1 j)).mul_left ((4 : ℝ) ^ h)
  have hle : ∀ n, freqSize n ^ (2 * h) * coefSq f n ≤
      4 ^ h * (coefSq f n + ∑ j, coefSq (dirDeriv j h f) n) := by
    intro n
    obtain ⟨j, hj⟩ := freqSize_pow_le hd n (2 * h)
    have e : (2 : ℝ) ^ (2 * h) = 4 ^ h := by
      rw [pow_mul]
      norm_num
    rw [e] at hj
    refine (mul_le_mul_of_nonneg_right hj (coefSq_nonneg _ _)).trans ?_
    rw [mul_assoc, add_mul, one_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    exact (pow_mul_coefSq_le hf hm j n).trans (Finset.single_le_sum
      (f := fun j => coefSq (dirDeriv j h f) n) (fun _ _ => coefSq_nonneg _ _)
      (Finset.mem_univ j))
  have hs : Summable fun n => freqSize n ^ (2 * h) * coefSq f n :=
    hB.summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (freqSize_pos n).le _) (coefSq_nonneg _ _)) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hB.summable).trans_eq ?_⟩
  rw [hB.tsum_eq, ← Finset.mul_sum]
  ring

/-- **The decay of one coefficient.** -/
theorem freqSize_pow_mul_abs_fourierCoef_le (hd : 1 ≤ d) {f : Vec d → ℝ} (hf : IsNear f) {h : ℕ}
    (hm : ContDiff ℝ h f) (i : Bool) (n : Fin d → ℤ) :
    freqSize n ^ h * |fourierCoef f i n| ≤
      2 ^ (h + 1) * ((∫ ξ, |f ξ|) + ∑ j, ∫ ξ, |dirDeriv j h f ξ|) := by
  obtain ⟨j, hj⟩ := freqSize_pow_le hd n h
  have h2 : ((2 : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h0 : ∀ g : Vec d → ℝ, IsNear g → ∀ i, |fourierCoef g i n| ≤ ∫ ξ, |g ξ| := fun g hg i =>
    (abs_fourierCoef_le hg i n).trans
      (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _) h2)
  set g := dirDeriv j h f with hg
  have hgn : IsNear g := isNear_dirDeriv hf hm j
  have h1 : |(n j : ℝ)| ^ h * |fourierCoef f i n| ≤ 2 * ∫ ξ, |g ξ| := by
    have h3 : (|(n j : ℝ)| ^ h * |fourierCoef f i n|) ^ 2 ≤ coefSq g n := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm h]
      exact (mul_le_mul_of_nonneg_left (sq_fourierCoef_le_coefSq f i n)
        (pow_nonneg (abs_nonneg _) _)).trans (pow_mul_coefSq_le hf hm j n)
    have h4 : coefSq g n ≤ (2 * ∫ ξ, |g ξ|) ^ 2 := by
      have a := pow_le_pow_left₀ (abs_nonneg _) (h0 g hgn true) 2
      have b := pow_le_pow_left₀ (abs_nonneg _) (h0 g hgn false) 2
      rw [sq_abs] at a b
      rw [coefSq]
      nlinarith [sq_nonneg (∫ ξ, |g ξ|)]
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _)) (h3.trans h4)
  have h5 : ∫ ξ, |g ξ| ≤ ∑ j, ∫ ξ, |dirDeriv j h f ξ| :=
    Finset.single_le_sum (f := fun j => ∫ ξ, |dirDeriv j h f ξ|)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
  have h6 : (0 : ℝ) ≤ ∫ ξ, |f ξ| := integral_nonneg fun _ => abs_nonneg _
  have h7 : (0 : ℝ) ≤ ∫ ξ, |g ξ| := integral_nonneg fun _ => abs_nonneg _
  refine (mul_le_mul_of_nonneg_right hj (abs_nonneg _)).trans ?_
  rw [pow_succ, mul_assoc, mul_assoc, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := h0 f hf i
  linarith

end HDHC.LoadK6
