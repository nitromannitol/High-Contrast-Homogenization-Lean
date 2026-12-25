module

public import HDHC.Defs.Exterior.Cut

/-!
# The powers of `2K` and `U` in the four costs

The inequalities between real numbers that close the four bounds of `SlabCosts`. Here `k` stands
for `2K`.
-/

@[expose] public section

namespace HDHC.ExtG

theorem rpow_mul_le {k U a b c d : ℝ} (hk : 1 ≤ k) (hU : 1 ≤ U) (h1 : a ≤ b) (h2 : c ≤ d) :
    k ^ a * U ^ c ≤ k ^ b * U ^ d :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le hk h1) (Real.rpow_le_rpow_of_exponent_le hU h2)
    (Real.rpow_nonneg (zero_le_one.trans hU) _) (Real.rpow_nonneg (zero_le_one.trans hk) _)

theorem natCast_le_rpow {k : ℝ} (hk : 2 ≤ k) (m : ℕ) : (m : ℝ) ≤ k ^ (m : ℝ) := by
  rw [Real.rpow_natCast]
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact h1.trans (pow_le_pow_left₀ (by norm_num) hk m)

/-- A number at most `m`, times a power of `k`. -/
theorem coef_le {k c e e' : ℝ} (hk : 2 ≤ k) {m : ℕ} (hc : c ≤ m) (h : e ≤ e') :
    c * k ^ e ≤ k ^ ((m : ℝ) + e') := by
  rw [Real.rpow_add (by linarith)]
  exact mul_le_mul (hc.trans (natCast_le_rpow hk m))
    (Real.rpow_le_rpow_of_exponent_le (by linarith) h) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

theorem add_le_rpow_succ {k x y a : ℝ} (hk : 2 ≤ k) (hx : x ≤ k ^ a) (hy : y ≤ k ^ a) :
    x + y ≤ k ^ (a + 1) := by
  rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h0 : 0 ≤ k ^ a := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- The costs of the near cells. -/
theorem num_near_costs {k U A CS cT B δ V V0 : ℝ} {M N : ℕ} (hk : 2 ≤ k) (hU : 1 ≤ U)
    (hB : 0 ≤ B) (hBM : B ≤ M) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ)
    (hratio : V * V0⁻¹ ≤ k ^ CS * U ^ (2 * Exterior.alp + 4 * Exterior.eta))
    (hA : CS + M + |cT| + |B| + 1 ≤ A) :
    V * (B * (k ^ cT * U ^ δ * V0⁻¹) + N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) : ℝ) / V0))) ≤
      k ^ A * U ^ (4 * δ) * U ^ (3 * Exterior.alp) := by
  have h1k : 1 ≤ k := by linarith
  have h0k : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  have hα : Exterior.alp = 1 / 10 ^ 8 := rfl
  have hη : Exterior.eta = 1 / 10 ^ 14 := rfl
  have hk0 : ∀ e : ℝ, 0 ≤ k ^ e := fun e => Real.rpow_nonneg h0k.le e
  have hu0 : ∀ e : ℝ, 0 ≤ U ^ e := fun e => Real.rpow_nonneg hU0.le e
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc1 : B * k ^ cT ≤ k ^ ((M : ℝ) + |cT| + |B|) :=
    (coef_le hk hBM (le_abs_self _)).trans
      (Real.rpow_le_rpow_of_exponent_le h1k (le_add_of_nonneg_right (abs_nonneg _)))
  have hc2 : (N : ℝ) * k ^ B * U ^ (-(1 / 10) : ℝ) ≤ k ^ ((M : ℝ) + |cT| + |B|) := by
    refine (mul_le_of_le_one_right (mul_nonneg hn0 (hk0 _))
      (Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num))).trans ?_
    exact (coef_le hk hNM (le_abs_self _)).trans
      (Real.rpow_le_rpow_of_exponent_le h1k (by linarith [abs_nonneg cT]))
  calc V * (B * (k ^ cT * U ^ δ * V0⁻¹) + N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) : ℝ) / V0)))
      = (V * V0⁻¹) * (B * k ^ cT + N * k ^ B * U ^ (-(1 / 10) : ℝ)) * U ^ δ := by ring
    _ ≤ (k ^ CS * U ^ (2 * Exterior.alp + 4 * Exterior.eta)) *
          k ^ ((M : ℝ) + |cT| + |B| + 1) * U ^ δ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hratio (add_le_rpow_succ hk hc1 hc2)
          (add_nonneg (mul_nonneg hB (hk0 _)) (mul_nonneg (mul_nonneg hn0 (hk0 _)) (hu0 _)))
          (mul_nonneg (hk0 _) (hu0 _))) (hu0 _)
    _ = k ^ (CS + ((M : ℝ) + |cT| + |B| + 1)) *
          U ^ (2 * Exterior.alp + 4 * Exterior.eta + δ) := by
        rw [Real.rpow_add h0k CS, Real.rpow_add hU0 (2 * Exterior.alp + 4 * Exterior.eta)]
        ring
    _ ≤ k ^ A * U ^ (4 * δ + 3 * Exterior.alp) :=
        rpow_mul_le h1k hU (by linarith) (by rw [hη, hα]; linarith)
    _ = k ^ A * U ^ (4 * δ) * U ^ (3 * Exterior.alp) := by rw [Real.rpow_add hU0]; ring

/-- The costs of the far cells. -/
theorem num_far_costs {k U A CS CF B δ V V0 : ℝ} {M N : ℕ} (hk : 2 ≤ k) (hU : 1 ≤ U)
    (hB : 0 ≤ B) (hBM : B ≤ M) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ) (hCF : 0 ≤ CF)
    (hratio : V * V0⁻¹ ≤ k ^ CS * U ^ (2 * Exterior.alp + 4 * Exterior.eta))
    (hA : CS + M + CF + |B| + 1 ≤ A) :
    V * (B * (k ^ CF * U ^ (-(1 : ℝ)) / V0) + N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) : ℝ) / V0))) ≤
      k ^ A * U ^ (4 * δ) * U ^ (-(1 / 10) + 3 * Exterior.alp) := by
  have h1k : 1 ≤ k := by linarith
  have h0k : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  have hα : Exterior.alp = 1 / 10 ^ 8 := rfl
  have hη : Exterior.eta = 1 / 10 ^ 14 := rfl
  have hk0 : ∀ e : ℝ, 0 ≤ k ^ e := fun e => Real.rpow_nonneg h0k.le e
  have hu0 : ∀ e : ℝ, 0 ≤ U ^ e := fun e => Real.rpow_nonneg hU0.le e
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc1 : B * k ^ CF * U ^ (-(1 : ℝ)) ≤ k ^ ((M : ℝ) + CF + |B|) * U ^ (δ - 1 / 10) :=
    mul_le_mul ((coef_le hk hBM le_rfl).trans
      (Real.rpow_le_rpow_of_exponent_le h1k (le_add_of_nonneg_right (abs_nonneg _))))
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (hu0 _) (hk0 _)
  have hc2 : (N : ℝ) * k ^ B * U ^ (δ - 1 / 10) ≤ k ^ ((M : ℝ) + CF + |B|) * U ^ (δ - 1 / 10) :=
    mul_le_mul_of_nonneg_right ((coef_le hk hNM (le_abs_self _)).trans
      (Real.rpow_le_rpow_of_exponent_le h1k (by linarith))) (hu0 _)
  have hsum : B * k ^ CF * U ^ (-(1 : ℝ)) + (N : ℝ) * k ^ B * U ^ (δ - 1 / 10) ≤
      k ^ ((M : ℝ) + CF + |B| + 1) * U ^ (δ - 1 / 10) := by
    refine (add_le_add hc1 hc2).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_rpow_succ hk le_rfl le_rfl) (hu0 _)
  have hsplit : U ^ (δ - 1 / 10) = U ^ δ * U ^ (-(1 / 10) : ℝ) := by
    rw [← Real.rpow_add hU0]; congr 1
  calc V * (B * (k ^ CF * U ^ (-(1 : ℝ)) / V0) + N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) : ℝ) / V0)))
      = (V * V0⁻¹) * (B * k ^ CF * U ^ (-(1 : ℝ)) + (N : ℝ) * k ^ B * U ^ (δ - 1 / 10)) := by
        rw [hsplit]; ring
    _ ≤ (k ^ CS * U ^ (2 * Exterior.alp + 4 * Exterior.eta)) *
          (k ^ ((M : ℝ) + CF + |B| + 1) * U ^ (δ - 1 / 10)) :=
        mul_le_mul hratio hsum
          (add_nonneg (mul_nonneg (mul_nonneg hB (hk0 _)) (hu0 _))
            (mul_nonneg (mul_nonneg hn0 (hk0 _)) (hu0 _)))
          (mul_nonneg (hk0 _) (hu0 _))
    _ = k ^ (CS + ((M : ℝ) + CF + |B| + 1)) *
          U ^ (2 * Exterior.alp + 4 * Exterior.eta + (δ - 1 / 10)) := by
        rw [Real.rpow_add h0k CS, Real.rpow_add hU0 (2 * Exterior.alp + 4 * Exterior.eta)]
        ring
    _ ≤ k ^ A * U ^ (4 * δ + (-(1 / 10) + 3 * Exterior.alp)) :=
        rpow_mul_le h1k hU (by linarith) (by rw [hη, hα]; linarith)
    _ = k ^ A * U ^ (4 * δ) * U ^ (-(1 / 10) + 3 * Exterior.alp) := by
        rw [Real.rpow_add hU0 (4 * δ)]; ring

/-- The energies of the far cells. -/
theorem num_far_energy {k U A cM cE B δ V : ℝ} {M N : ℕ} (hk : 2 ≤ k) (hU : 1 ≤ U)
    (hB : 0 ≤ B) (hBM : B ≤ M) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ) (hV : 0 < V)
    (hA : 2 + |cM| + M + |cE| + |B| + 1 ≤ A) :
    4 * U ^ (6 * Exterior.alp) * (k ^ cM * U ^ δ) *
        (V⁻¹ * (B * (k ^ cE * U ^ δ * (U ^ (12 * Exterior.tau) * V)) +
          N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) + 12 * Exterior.tau) * V)))) ≤
      k ^ A * U ^ (4 * δ) * U ^ (7 * Exterior.alp) := by
  have h1k : 1 ≤ k := by linarith
  have h0k : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  have hα : Exterior.alp = 1 / 10 ^ 8 := rfl
  have hτ : Exterior.tau = Exterior.alp / 1000 := rfl
  have hk0 : ∀ e : ℝ, 0 ≤ k ^ e := fun e => Real.rpow_nonneg h0k.le e
  have hu0 : ∀ e : ℝ, 0 ≤ U ^ e := fun e => Real.rpow_nonneg hU0.le e
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc1 : B * k ^ cE ≤ k ^ ((M : ℝ) + |cE| + |B|) :=
    (coef_le hk hBM (le_abs_self _)).trans
      (Real.rpow_le_rpow_of_exponent_le h1k (le_add_of_nonneg_right (abs_nonneg _)))
  have hc2 : (N : ℝ) * k ^ B * U ^ (-(1 / 10) : ℝ) ≤ k ^ ((M : ℝ) + |cE| + |B|) := by
    refine (mul_le_of_le_one_right (mul_nonneg hn0 (hk0 _))
      (Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num))).trans ?_
    exact (coef_le hk hNM (le_abs_self _)).trans
      (Real.rpow_le_rpow_of_exponent_le h1k (by linarith [abs_nonneg cE]))
  have h4k : (4 : ℝ) ≤ k ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have hsplit : U ^ (-(1 / 10) + 12 * Exterior.tau) =
      U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau) := Real.rpow_add hU0 _ _
  have hcancel : V⁻¹ * V = 1 := inv_mul_cancel₀ hV.ne'
  calc 4 * U ^ (6 * Exterior.alp) * (k ^ cM * U ^ δ) *
          (V⁻¹ * (B * (k ^ cE * U ^ δ * (U ^ (12 * Exterior.tau) * V)) +
            N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) + 12 * Exterior.tau) * V))))
      = (V⁻¹ * V) * (4 * k ^ cM) * (B * k ^ cE + N * k ^ B * U ^ (-(1 / 10) : ℝ)) *
          (U ^ (6 * Exterior.alp) * U ^ δ * U ^ δ * U ^ (12 * Exterior.tau)) := by
        rw [hsplit]; ring
    _ ≤ 1 * k ^ ((2 : ℝ) + |cM|) * k ^ ((M : ℝ) + |cE| + |B| + 1) *
          (U ^ (6 * Exterior.alp) * U ^ δ * U ^ δ * U ^ (12 * Exterior.tau)) := by
        rw [hcancel]
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ?_ zero_le_one)
          (add_le_rpow_succ hk hc1 hc2)
          (add_nonneg (mul_nonneg hB (hk0 _)) (mul_nonneg (mul_nonneg hn0 (hk0 _)) (hu0 _)))
          (mul_nonneg zero_le_one (hk0 _)))
          (mul_nonneg (mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (hu0 _)) (hu0 _))
        rw [Real.rpow_add h0k]
        exact mul_le_mul h4k (Real.rpow_le_rpow_of_exponent_le h1k (le_abs_self _)) (hk0 _)
          (hk0 _)
    _ = k ^ ((2 : ℝ) + |cM| + ((M : ℝ) + |cE| + |B| + 1)) *
          U ^ (6 * Exterior.alp + δ + δ + 12 * Exterior.tau) := by
        rw [one_mul, Real.rpow_add h0k (2 + |cM|), Real.rpow_add hU0 (6 * Exterior.alp + δ + δ),
          Real.rpow_add hU0 (6 * Exterior.alp + δ), Real.rpow_add hU0 (6 * Exterior.alp)]
    _ ≤ k ^ A * U ^ (4 * δ + 7 * Exterior.alp) :=
        rpow_mul_le h1k hU (by linarith) (by rw [hτ, hα]; linarith)
    _ = k ^ A * U ^ (4 * δ) * U ^ (7 * Exterior.alp) := by
        rw [Real.rpow_add hU0 (4 * δ)]; ring

/-- The level `T'` at which the energy of a slab is cut, times the level of the weights. -/
theorem num_main {k U A cP cZ B δ : ℝ} {M N : ℕ} (hk : 2 ≤ k) (hU : 1 ≤ U)
    (hB : 0 ≤ B) (hB1M : B + 1 ≤ M) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ)
    (hA : 1 + M + M + |cP| + |cP| + |cZ| ≤ A) :
    ((B + 1) * N * (k ^ cP * U ^ (2 * (δ / 4))) *
          (k ^ cZ * U ^ (2 * (δ / 4)) * U ^ (-(1 / 40) : ℝ)) +
        (B + 1) * N * (k ^ cP * U ^ (2 * (δ / 4))) *
          (k ^ cZ * U ^ (2 * (δ / 4)) * U ^ (-(1 / 40) : ℝ))) * (k ^ cP * U ^ (2 * (δ / 4))) ≤
      k ^ A * U ^ (4 * δ) * U ^ (-(1 / 50) : ℝ) := by
  have h1k : 1 ≤ k := by linarith
  have h0k : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  have hk0 : ∀ e : ℝ, 0 ≤ k ^ e := fun e => Real.rpow_nonneg h0k.le e
  have hu0 : ∀ e : ℝ, 0 ≤ U ^ e := fun e => Real.rpow_nonneg hU0.le e
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB1 : 0 ≤ B + 1 := by linarith
  set δ₀ : ℝ := δ / 4 with hδ₀
  have hcoef : 2 * (B + 1) * N ≤ k ^ (1 + (M : ℝ) + (M : ℝ)) := by
    rw [Real.rpow_add h0k, Real.rpow_add h0k, Real.rpow_one]
    exact mul_le_mul (mul_le_mul hk (hB1M.trans (natCast_le_rpow hk M)) hB1 h0k.le)
      (hNM.trans (natCast_le_rpow hk M)) hn0 (mul_nonneg h0k.le (hk0 _))
  have habs : ∀ c : ℝ, k ^ c ≤ k ^ |c| := fun c =>
    Real.rpow_le_rpow_of_exponent_le h1k (le_abs_self _)
  calc _ = (2 * (B + 1) * N) * (k ^ cP * k ^ cP * k ^ cZ) *
          (U ^ (2 * δ₀) * U ^ (2 * δ₀) * U ^ (2 * δ₀) * U ^ (-(1 / 40) : ℝ)) := by ring
    _ ≤ k ^ (1 + (M : ℝ) + (M : ℝ)) * (k ^ |cP| * k ^ |cP| * k ^ |cZ|) *
          (U ^ (2 * δ₀) * U ^ (2 * δ₀) * U ^ (2 * δ₀) * U ^ (-(1 / 40) : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hcoef ?_
          (mul_nonneg (mul_nonneg (hk0 _) (hk0 _)) (hk0 _)) (hk0 _))
          (mul_nonneg (mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (hu0 _)) (hu0 _))
        exact mul_le_mul (mul_le_mul (habs _) (habs _) (hk0 _) (hk0 _)) (habs _) (hk0 _)
          (mul_nonneg (hk0 _) (hk0 _))
    _ = k ^ (1 + (M : ℝ) + (M : ℝ) + (|cP| + |cP| + |cZ|)) *
          U ^ (2 * δ₀ + 2 * δ₀ + 2 * δ₀ + -(1 / 40)) := by
        rw [Real.rpow_add h0k (1 + (M : ℝ) + M), Real.rpow_add h0k (|cP| + |cP|),
          Real.rpow_add h0k |cP|, Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀ + 2 * δ₀),
          Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀), Real.rpow_add hU0 (2 * δ₀)]
    _ ≤ k ^ A * U ^ (4 * δ + -(1 / 50)) :=
        rpow_mul_le h1k hU (by linarith) (by rw [hδ₀]; linarith)
    _ = k ^ A * U ^ (4 * δ) * U ^ (-(1 / 50) : ℝ) := by rw [Real.rpow_add hU0 (4 * δ)]; ring

/-- The term where the maximum of the weights is large. -/
theorem num_small_weights {k U A cP cZ cM B δ : ℝ} {M N : ℕ} (hk : 2 ≤ k) (hU : 1 ≤ U)
    (hB : 0 ≤ B) (hB1M : B + 1 ≤ M) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ)
    (hA : 6 + M + M + |cP| + |cZ| + |cM| + 1 ≤ A) :
    ((B + 1) * N * (k ^ cP * U ^ (2 * (δ / 4))) *
          (k ^ cZ * U ^ (2 * (δ / 4)) * U ^ (-(1 / 40) : ℝ)) +
        (B + 1) * N * (k ^ cP * U ^ (2 * (δ / 4))) *
          (k ^ cZ * U ^ (2 * (δ / 4)) * U ^ (-(1 / 40) : ℝ))) *
        (6 * U ^ 20 * (4 * U ^ (6 * Exterior.alp) *
          (k ^ cM * U ^ (δ / 4) * U ^ (-(50 : ℝ))))) ≤
      k ^ (A - 1) * U ^ (4 * δ + (-(1 / 10) + 7 * Exterior.alp)) := by
  have h1k : 1 ≤ k := by linarith
  have h0k : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  have hα : Exterior.alp = 1 / 10 ^ 8 := rfl
  have hk0 : ∀ e : ℝ, 0 ≤ k ^ e := fun e => Real.rpow_nonneg h0k.le e
  have hu0 : ∀ e : ℝ, 0 ≤ U ^ e := fun e => Real.rpow_nonneg hU0.le e
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB1 : 0 ≤ B + 1 := by linarith
  set δ₀ : ℝ := δ / 4 with hδ₀
  have h48 : (48 : ℝ) ≤ k ^ (6 : ℝ) := by
    have : (2 : ℝ) ^ (6 : ℕ) ≤ k ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hk 6
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  have hcoef : 48 * (B + 1) * N ≤ k ^ (6 + (M : ℝ) + (M : ℝ)) := by
    rw [Real.rpow_add h0k, Real.rpow_add h0k]
    exact mul_le_mul (mul_le_mul h48 (hB1M.trans (natCast_le_rpow hk M)) hB1 (hk0 _))
      (hNM.trans (natCast_le_rpow hk M)) hn0 (mul_nonneg (hk0 _) (hk0 _))
  have h20 : U ^ 20 = U ^ (20 : ℝ) := by exact_mod_cast (Real.rpow_natCast U 20).symm
  have habs : ∀ c : ℝ, k ^ c ≤ k ^ |c| := fun c =>
    Real.rpow_le_rpow_of_exponent_le h1k (le_abs_self _)
  calc _ = (48 * (B + 1) * N) * (k ^ cP * k ^ cZ * k ^ cM) *
          (U ^ (2 * δ₀) * U ^ (2 * δ₀) * U ^ (-(1 / 40) : ℝ) * U ^ (20 : ℝ) *
            U ^ (6 * Exterior.alp) * U ^ δ₀ * U ^ (-(50 : ℝ))) := by rw [h20]; ring
    _ ≤ k ^ (6 + (M : ℝ) + (M : ℝ)) * (k ^ |cP| * k ^ |cZ| * k ^ |cM|) *
          (U ^ (2 * δ₀) * U ^ (2 * δ₀) * U ^ (-(1 / 40) : ℝ) * U ^ (20 : ℝ) *
            U ^ (6 * Exterior.alp) * U ^ δ₀ * U ^ (-(50 : ℝ))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hcoef ?_
          (mul_nonneg (mul_nonneg (hk0 _) (hk0 _)) (hk0 _)) (hk0 _))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (hu0 _) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _)) (hu0 _))
        exact mul_le_mul (mul_le_mul (habs _) (habs _) (hk0 _) (hk0 _)) (habs _) (hk0 _)
          (mul_nonneg (hk0 _) (hk0 _))
    _ = k ^ (6 + (M : ℝ) + (M : ℝ) + (|cP| + |cZ| + |cM|)) *
          U ^ (2 * δ₀ + 2 * δ₀ + -(1 / 40) + 20 + 6 * Exterior.alp + δ₀ + -50) := by
        rw [Real.rpow_add h0k (6 + (M : ℝ) + M), Real.rpow_add h0k (|cP| + |cZ|),
          Real.rpow_add h0k |cP|,
          Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀ + -(1 / 40) + 20 + 6 * Exterior.alp + δ₀),
          Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀ + -(1 / 40) + 20 + 6 * Exterior.alp),
          Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀ + -(1 / 40) + 20),
          Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀ + -(1 / 40)),
          Real.rpow_add hU0 (2 * δ₀ + 2 * δ₀), Real.rpow_add hU0 (2 * δ₀)]
    _ ≤ _ := rpow_mul_le h1k hU (by linarith) (by rw [hδ₀, hα]; linarith)

/-- The terms where the energy of a slab is large. -/
theorem num_small_energy {k U A cM cE B δ V : ℝ} {M N : ℕ} (hk : 2 ≤ k) (hU : 1 ≤ U)
    (hB : 0 ≤ B) (hBM : B ≤ M) (hNM : (N : ℝ) ≤ M) (hδ : 0 < δ) (hV : 0 < V)
    (hA : 2 + |cM| + M + |cE| + |B| + 3 + 1 ≤ A) :
    4 * U ^ (6 * Exterior.alp) * (k ^ cM * U ^ δ) *
        (2 * (V⁻¹ * (N * (k ^ B * U ^ δ * (U ^ (-(1 / 10) + 12 * Exterior.tau) * V)))) +
          2 * (B * (V⁻¹ * (k ^ cE * U ^ (δ / 4) * (U ^ (12 * Exterior.tau) * V) *
            (2 * U ^ (-(50 : ℝ))))))) ≤
      k ^ (A - 1) * U ^ (4 * δ + (-(1 / 10) + 7 * Exterior.alp)) := by
  have h1k : 1 ≤ k := by linarith
  have h0k : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  have hα : Exterior.alp = 1 / 10 ^ 8 := rfl
  have hτ : Exterior.tau = Exterior.alp / 1000 := rfl
  have hk0 : ∀ e : ℝ, 0 ≤ k ^ e := fun e => Real.rpow_nonneg h0k.le e
  have hu0 : ∀ e : ℝ, 0 ≤ U ^ e := fun e => Real.rpow_nonneg hU0.le e
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hcancel : V⁻¹ * V = 1 := inv_mul_cancel₀ hV.ne'
  have hsmall : U ^ (δ / 4) * U ^ (-(50 : ℝ)) ≤ U ^ δ * U ^ (-(1 / 10) : ℝ) := by
    rw [← Real.rpow_add hU0, ← Real.rpow_add hU0]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hsplit : U ^ (-(1 / 10) + 12 * Exterior.tau) =
      U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau) := Real.rpow_add hU0 _ _
  have h4k : (4 : ℝ) ≤ k ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  set Y1 : ℝ := 2 * (V⁻¹ * (N * (k ^ B * U ^ δ *
    (U ^ (-(1 / 10) + 12 * Exterior.tau) * V)))) with hY1
  set Y2 : ℝ := 2 * (B * (V⁻¹ * (k ^ cE * U ^ (δ / 4) * (U ^ (12 * Exterior.tau) * V) *
    (2 * U ^ (-(50 : ℝ)))))) with hY2
  have hc1 : 2 * (N : ℝ) * k ^ B ≤ k ^ ((M : ℝ) + |cE| + |B| + 2) := by
    have h7 := coef_le hk hNM (le_abs_self B)
    have h8 : 2 * (N : ℝ) * k ^ B ≤ k ^ ((M : ℝ) + |B| + 1) := by
      rw [Real.rpow_add h0k ((M : ℝ) + |B|), Real.rpow_one]
      calc 2 * (N : ℝ) * k ^ B = ((N : ℝ) * k ^ B) * 2 := by ring
        _ ≤ k ^ ((M : ℝ) + |B|) * k := mul_le_mul h7 hk (by norm_num) (hk0 _)
    exact h8.trans (Real.rpow_le_rpow_of_exponent_le h1k (by linarith [abs_nonneg cE]))
  have hc2 : 4 * B * k ^ cE ≤ k ^ ((M : ℝ) + |cE| + |B| + 2) := by
    have h7 := coef_le hk hBM (le_abs_self cE)
    have h8 : 4 * B * k ^ cE ≤ k ^ ((M : ℝ) + |cE| + 2) := by
      rw [Real.rpow_add h0k ((M : ℝ) + |cE|)]
      calc 4 * B * k ^ cE = (B * k ^ cE) * 4 := by ring
        _ ≤ k ^ ((M : ℝ) + |cE|) * k ^ (2 : ℝ) := mul_le_mul h7 h4k (by norm_num) (hk0 _)
    exact h8.trans (Real.rpow_le_rpow_of_exponent_le h1k (by linarith [abs_nonneg B]))
  have e1 : Y1 = 2 * (N : ℝ) * k ^ B *
      (U ^ δ * U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau)) := by
    calc Y1 = (V⁻¹ * V) * (2 * (N : ℝ) * k ^ B *
            (U ^ δ * U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau))) := by
          rw [hY1, hsplit]; ring
      _ = _ := by rw [hcancel, one_mul]
  have e2 : Y2 ≤ 4 * B * k ^ cE *
      (U ^ δ * U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau)) := by
    have e3 : Y2 = 4 * B * k ^ cE *
        ((U ^ (δ / 4) * U ^ (-(50 : ℝ))) * U ^ (12 * Exterior.tau)) := by
      calc Y2 = (V⁻¹ * V) * (4 * B * k ^ cE *
            ((U ^ (δ / 4) * U ^ (-(50 : ℝ))) * U ^ (12 * Exterior.tau))) := by rw [hY2]; ring
        _ = _ := by rw [hcancel, one_mul]
    rw [e3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (hu0 _))
      (mul_nonneg (mul_nonneg (by norm_num) hB) (hk0 _))
  have hY : Y1 + Y2 ≤ k ^ ((M : ℝ) + |cE| + |B| + 2 + 1) *
      (U ^ δ * U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau)) := by
    rw [e1]
    refine (add_le_add le_rfl e2).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (add_le_rpow_succ hk hc1 hc2)
      (mul_nonneg (mul_nonneg (hu0 _) (hu0 _)) (hu0 _))
  have hY0 : 0 ≤ Y1 + Y2 := by
    have hv1 : 0 ≤ U ^ (12 * Exterior.tau) * V := mul_nonneg (hu0 _) hV.le
    have hv2 : 0 ≤ U ^ (-(1 / 10) + 12 * Exterior.tau) * V := mul_nonneg (hu0 _) hV.le
    have hi : 0 ≤ V⁻¹ := inv_nonneg.2 hV.le
    refine add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hi (mul_nonneg hn0
      (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv2))))
      (mul_nonneg (by norm_num) (mul_nonneg hB (mul_nonneg hi (mul_nonneg
        (mul_nonneg (mul_nonneg (hk0 _) (hu0 _)) hv1) (mul_nonneg (by norm_num) (hu0 _))))))
  have hΦh : 4 * U ^ (6 * Exterior.alp) * (k ^ cM * U ^ δ) ≤
      k ^ (2 + |cM|) * (U ^ (6 * Exterior.alp) * U ^ δ) := by
    have e : 4 * U ^ (6 * Exterior.alp) * (k ^ cM * U ^ δ) =
        (4 * k ^ cM) * (U ^ (6 * Exterior.alp) * U ^ δ) := by ring
    rw [e, Real.rpow_add h0k]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h4k
      (Real.rpow_le_rpow_of_exponent_le h1k (le_abs_self _)) (hk0 _) (hk0 _))
      (mul_nonneg (hu0 _) (hu0 _))
  calc 4 * U ^ (6 * Exterior.alp) * (k ^ cM * U ^ δ) * (Y1 + Y2)
      ≤ (k ^ (2 + |cM|) * (U ^ (6 * Exterior.alp) * U ^ δ)) *
          (k ^ ((M : ℝ) + |cE| + |B| + 2 + 1) *
            (U ^ δ * U ^ (-(1 / 10) : ℝ) * U ^ (12 * Exterior.tau))) :=
        mul_le_mul hΦh hY hY0 (mul_nonneg (hk0 _) (mul_nonneg (hu0 _) (hu0 _)))
    _ = k ^ (2 + |cM| + ((M : ℝ) + |cE| + |B| + 2 + 1)) *
          U ^ (6 * Exterior.alp + δ + δ + -(1 / 10) + 12 * Exterior.tau) := by
        rw [Real.rpow_add h0k (2 + |cM|),
          Real.rpow_add hU0 (6 * Exterior.alp + δ + δ + -(1 / 10)),
          Real.rpow_add hU0 (6 * Exterior.alp + δ + δ),
          Real.rpow_add hU0 (6 * Exterior.alp + δ), Real.rpow_add hU0 (6 * Exterior.alp)]
        ring
    _ ≤ _ := rpow_mul_le h1k hU (by linarith) (by rw [hτ, hα]; linarith)

/-- The two small terms together. -/
theorem num_small {k U A x y e e' : ℝ} (hk : 2 ≤ k) (hU : 0 < U)
    (hx : x ≤ k ^ (A - 1) * U ^ (e + e')) (hy : y ≤ k ^ (A - 1) * U ^ (e + e')) :
    x + y ≤ k ^ A * U ^ e * U ^ e' := by
  have h := add_le_rpow_succ (k := k) (x := x / U ^ (e + e')) (y := y / U ^ (e + e'))
    (a := A - 1) hk ((div_le_iff₀ (Real.rpow_pos_of_pos hU _)).2 hx)
    ((div_le_iff₀ (Real.rpow_pos_of_pos hU _)).2 hy)
  rw [← add_div, div_le_iff₀ (Real.rpow_pos_of_pos hU _), sub_add_cancel, Real.rpow_add hU,
    ← mul_assoc] at h
  exact h

end HDHC.ExtG
