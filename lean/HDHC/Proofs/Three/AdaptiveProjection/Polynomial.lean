module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The analytic ingredients of the adaptive projection estimate

Helpers for `AdaptiveProjection.Stmt`: the Taylor remainder of `exp (-y)`, a polynomial kernel on
`[0,1]` which reproduces the value at zero of polynomials of degree at most `m` and has square
integral `(m+1)^2`, the Riemann sum as an integral, and the limit of `(1 - y/n) ^ ⌊n t⌋`.
-/

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped Nat

namespace HDHC.AdaptiveProjection

/-- The Taylor polynomial of `exp (-y)`. -/
noncomputable def taylorExp (m : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range (m + 1), (-y) ^ j / j !

theorem hasDerivAt_taylorExp (m : ℕ) (y : ℝ) :
    HasDerivAt (taylorExp (m + 1)) (-taylorExp m y) y := by
  have h : ∀ n : ℕ, HasDerivAt (taylorExp (n + 1)) (-taylorExp n y) y := by
    intro n
    induction n with
    | zero =>
      have e : taylorExp 1 = fun z => 1 + -z := by
        funext z
        simp [taylorExp, Finset.sum_range_succ]
      rw [e]
      simpa [taylorExp] using (hasDerivAt_neg y).const_add 1
    | succ n ih =>
      have e : taylorExp (n + 2) =
          fun z => taylorExp (n + 1) z + (-z) ^ (n + 2) / (n + 2)! := by
        funext z
        exact Finset.sum_range_succ _ _
      have e' : -taylorExp (n + 1) y =
          -taylorExp n y + (n + 2 : ℕ) * (-y) ^ (n + 1) * (-1) / (n + 2)! := by
        have hs : taylorExp (n + 1) y = taylorExp n y + (-y) ^ (n + 1) / (n + 1)! :=
          Finset.sum_range_succ _ _
        rw [hs, Nat.factorial_succ (n + 1)]
        push_cast
        field_simp
        ring
      rw [e, e']
      exact ih.add (((hasDerivAt_neg y).pow (n + 2)).div_const _)
  exact h m

theorem abs_exp_neg_sub_taylorExp_le (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |Real.exp (-y) - taylorExp m y| ≤ y ^ (m + 1) / (m + 1)! := by
  induction m generalizing y with
  | zero =>
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [taylorExp, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  | succ m ih =>
    have hd : ∀ z, HasDerivAt (fun z => Real.exp (-z) - taylorExp (m + 1) z)
        (-(Real.exp (-z) - taylorExp m z)) z := by
      intro z
      have := ((hasDerivAt_neg z).exp).sub (hasDerivAt_taylorExp m z)
      convert this using 1
      ring
    have hc : Continuous fun z => -(Real.exp (-z) - taylorExp m z) := by
      unfold taylorExp
      fun_prop
    have h0 : taylorExp (m + 1) 0 = 1 := by
      simp [taylorExp, Finset.sum_range_succ']
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
      (fun z _ => hd z) (hc.intervalIntegrable _ _)
    rw [h0, neg_zero, Real.exp_zero, sub_self, sub_zero] at hint
    rw [← hint, ← Real.norm_eq_abs]
    have hb : Continuous fun z : ℝ => z ^ (m + 1) / (m + 1)! := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le hy (.of_forall fun z hz => ?_)
      (hb.intervalIntegrable _ _)).trans_eq ?_
    · rw [norm_neg, Real.norm_eq_abs]
      exact ih hz.1.le
    · rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        Nat.factorial_succ (m + 1)]
      push_cast
      field_simp

/-- The coefficients of the reproducing kernel. -/
theorem exists_kernel_coeff (m : ℕ) : ∃ c : ℕ → ℝ, c 0 = (m + 1) ^ 2 ∧
    ∀ k ≤ m, ∑ j ∈ Finset.range (m + 1), c j / ((k : ℝ) + j + 1) = if k = 0 then 1 else 0 := by
  set s := Finset.range (m + 1) with hs
  let v : ℕ → ℝ := fun j => -((j : ℝ) + 1)
  let Nm : ℝ[X] := ∏ l ∈ Finset.range m, (X - C ((l : ℝ) + 1))
  let d : ℕ → ℝ := fun j => Nm.eval (v j) / ∏ j' ∈ s.erase j, ((j' : ℝ) - j)
  have hinj : Set.InjOn v s := fun a _ b _ h => by
    simpa [v] using h
  have hdeg : Nm.degree < s.card := by
    have : Nm.natDegree = m := by
      simp only [Nm, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [this, hs, Finset.card_range]
    exact_mod_cast Nat.lt_succ_self m
  have key : ∀ k : ℕ, Nm.eval (k : ℝ) / ∏ j ∈ s, ((k : ℝ) + j + 1) =
      ∑ j ∈ s, d j / ((k : ℝ) + j + 1) := by
    intro k
    have hne : ∀ j : ℕ, (k : ℝ) + j + 1 ≠ 0 := fun j => by positivity
    have hD : ∏ j ∈ s, ((k : ℝ) + j + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hne j
    have h := congrArg (eval (k : ℝ)) (Lagrange.eq_interpolate hinj hdeg)
    rw [Lagrange.interpolate_apply, eval_finsetSum] at h
    rw [h, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hb : (Lagrange.basis s v j).eval (k : ℝ) =
        (∏ j' ∈ s.erase j, ((k : ℝ) + j' + 1)) / ∏ j' ∈ s.erase j, ((j' : ℝ) - j) := by
      rw [Lagrange.basis, eval_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j' _ => ?_
      have e1 : v j - v j' = (j' : ℝ) - j := by
        simp only [v]
        ring
      have e2 : (k : ℝ) - v j' = (k : ℝ) + j' + 1 := by
        simp only [v]
        ring
      simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, e1, e2]
      rw [inv_mul_eq_div]
    have hsplit : ∏ j' ∈ s, ((k : ℝ) + j' + 1) =
        ((k : ℝ) + j + 1) * ∏ j' ∈ s.erase j, ((k : ℝ) + j' + 1) :=
      (Finset.mul_prod_erase s (fun j' : ℕ => (k : ℝ) + j' + 1) hj).symm
    have hD' : ∏ j' ∈ s.erase j, ((k : ℝ) + j' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j' _ => hne j'
    rw [eval_mul, eval_C, hb, hsplit]
    simp only [d]
    field_simp
  -- the value at zero
  have hfac : ∀ n : ℕ, ∏ j ∈ Finset.range n, ((j : ℝ) + 1) = n ! := by
    intro n
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  have hN0 : Nm.eval 0 = (-1) ^ m * m ! := by
    simp only [Nm, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
    rw [Finset.prod_neg, Finset.card_range, hfac]
  set κ : ℝ := (-1) ^ m / (m + 1) with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  have hval : Nm.eval 0 / ∏ j ∈ s, ((0 : ℝ) + j + 1) = κ := by
    simp only [zero_add]
    rw [hN0, hs, hfac, hκ, Nat.factorial_succ]
    have : (m ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  refine ⟨fun j => d j / κ, ?_, fun k hk => ?_⟩
  · have h1 : Nm.eval (v 0) = (-1) ^ m * (m + 1)! := by
      have e : ∀ l ∈ Finset.range m, v 0 - ((l : ℝ) + 1) = -((l : ℝ) + 1 + 1) := fun l _ => by
        simp only [v]
        push_cast
        ring
      have hp : ∏ l ∈ Finset.range m, ((l : ℝ) + 1 + 1) = (m + 1)! := by
        rw [← hfac, Finset.prod_range_succ']
        push_cast
        ring
      simp only [Nm, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_congr rfl e, Finset.prod_neg, Finset.card_range, hp]
    have h2 : ∏ j' ∈ s.erase 0, ((j' : ℝ) - (0 : ℕ)) = m ! := by
      have : s.erase 0 = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext j
        cases j <;> simp [hs]
      rw [this, Finset.prod_map, ← hfac]
      exact Finset.prod_congr rfl fun j _ => by simp
    have : (m ! : ℝ) ≠ 0 := by positivity
    have hm1 : ((-1 : ℝ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    simp only [d, h1, h2, hκ, Nat.factorial_succ]
    push_cast
    field_simp
  · have h : ∀ j, d j / κ / ((k : ℝ) + j + 1) = d j / ((k : ℝ) + j + 1) / κ := fun j => by ring
    simp only [h]
    rw [← Finset.sum_div, ← key]
    split_ifs with h0
    · subst h0
      rw [Nat.cast_zero, hval, div_self hκ0]
    · have : Nm.eval (k : ℝ) = 0 := by
        simp only [Nm, eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_range.2 (show k - 1 < m by omega)) ?_
        have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)
        rw [eval_sub, eval_X, eval_C, this, sub_self]
      rw [this, zero_div, zero_div]

/-- **The reproducing kernel.** -/
theorem exists_kernel (m : ℕ) : ∃ K : ℝ → ℝ, Continuous K ∧
    (∀ k ≤ m, ∫ t in (0 : ℝ)..1, K t * t ^ k = if k = 0 then 1 else 0) ∧
    ∫ t in (0 : ℝ)..1, K t ^ 2 = (m + 1) ^ 2 := by
  obtain ⟨c, hc0, hc⟩ := exists_kernel_coeff m
  set s := Finset.range (m + 1) with hs
  let K : ℝ → ℝ := fun t => ∑ j ∈ s, c j * t ^ j
  have hK : Continuous K := by fun_prop
  have hmom : ∀ k ≤ m, ∫ t in (0 : ℝ)..1, K t * t ^ k = if k = 0 then 1 else 0 := by
    intro k hk
    have e : ∀ t : ℝ, K t * t ^ k = ∑ j ∈ s, c j * t ^ (k + j) := by
      intro t
      simp only [K, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hi : ∀ j ∈ s, IntervalIntegrable (fun t : ℝ => c j * t ^ (k + j)) volume 0 1 :=
      fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [e]
    rw [intervalIntegral.integral_finsetSum hi, ← hc k hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, mul_one_div]
    push_cast
    rfl
  refine ⟨K, hK, hmom, ?_⟩
  have e : ∀ t : ℝ, K t ^ 2 = ∑ j ∈ s, c j * (K t * t ^ j) := by
    intro t
    rw [pow_two]
    nth_rewrite 2 [show K t = ∑ j ∈ s, c j * t ^ j from rfl]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ j ∈ s, IntervalIntegrable (fun t : ℝ => c j * (K t * t ^ j)) volume 0 1 :=
    fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [e]
  rw [intervalIntegral.integral_finsetSum hi,
    Finset.sum_eq_single_of_mem 0 (by simp [hs])]
  · rw [intervalIntegral.integral_const_mul, hmom 0 (Nat.zero_le m), ite_eq_left rfl, mul_one,
      hc0]
  · intro j hj hj0
    rw [intervalIntegral.integral_const_mul,
      hmom j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ite_eq_right hj0, mul_zero]

/-- A normalized sum is the integral of a step function. -/
theorem integral_comp_floor (g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..1, g ⌊(n : ℝ) * t⌋₊ = (∑ k ∈ Finset.range n, g k) / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcell : ∀ k : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) (k + 1) → g ⌊t⌋₊ = g k := by
    intro k
    filter_upwards [volume.ae_ne ((k : ℝ) + 1)] with t ht h
    rw [Set.uIoc_of_le (by linarith)] at h
    have h1 : ⌊t⌋₊ = k :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h.1.le)).2 ⟨h.1.le, lt_of_le_of_ne h.2 ht⟩
    rw [h1]
  have hint : ∀ k : ℕ, IntervalIntegrable (fun t => g ⌊t⌋₊) volume (k : ℝ) (k + 1 : ℕ) := by
    intro k
    push_cast
    refine (intervalIntegrable_const (c := g k)).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [hcell k] with t ht h
    exact (ht h).symm
  have hsum : ∫ t in (0 : ℝ)..n, g ⌊t⌋₊ = ∑ k ∈ Finset.range n, g k := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
      (f := fun t => g ⌊t⌋₊) (μ := volume) (n := n) fun k _ => hint k
    rw [Nat.cast_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [intervalIntegral.integral_congr_ae (hcell k), intervalIntegral.integral_const,
      add_sub_cancel_left, one_smul]
  rw [intervalIntegral.integral_comp_mul_left (fun t => g ⌊t⌋₊) hn0.ne', mul_zero, mul_one, hsum,
    smul_eq_mul, inv_mul_eq_div]

theorem tendsto_floor_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  rw [Function.comp_apply, mul_comm]

theorem tendsto_one_sub_div_pow_floor {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Tendsto (fun n : ℕ => (1 - y / n) ^ ⌊(n : ℝ) * t⌋₊) atTop (𝓝 (Real.exp (-(t * y)))) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + -y / n)) atTop (𝓝 (-y)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-y)).comp tendsto_natCast_atTop_atTop
  have h2 := (Real.continuous_exp.tendsto _).comp ((tendsto_floor_div ht).mul h1)
  rw [mul_neg] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max y 0)] with n hn
  have hn0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hpos : 0 < 1 - y / n := sub_pos.2 ((div_lt_one hn0).2 ((le_max_left _ _).trans_lt hn))
  have e : 1 + -y / (n : ℝ) = 1 - y / n := by ring
  rw [Function.comp_apply, e, ← mul_assoc, div_mul_cancel₀ _ hn0.ne', Real.exp_nat_mul,
    Real.exp_log hpos]

end HDHC.AdaptiveProjection
