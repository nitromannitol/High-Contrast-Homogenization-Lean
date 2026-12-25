module

public import HDHC.Defs.Network.Facts

/-!
# Helpers for `PatchTests`: the algebra of Step 4 of Lemma 3.1

The product identity (24), the Lipschitz constant of `G(a) = (1, a) φ(a) / (1 + |a|²)`, and the
behaviour of the energy under a Lipschitz map.
-/

public section

open Matrix

namespace HDHC.PatchTestsAux

variable {X : Type*} [Fintype X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- (24): `⟨ψ, Λ (v·g)⟩ = ⟨ψ Λ v, g⟩ + ⟨ψ v, Λ g⟩ + Σ Λ(x,y) ψ(x) (v x - v y)·(g x - g y)`. -/
theorem pairing_product {Λ : Matrix X X ℝ} (h : IsNetwork Λ) (ψ : X → ℝ) (v g : X → V) :
    pairing Λ ψ (fun x => inner ℝ (v x) (g x)) =
      ∑ x, ψ x * inner ℝ (∑ y, Λ x y • v y) (g x) + pairing Λ (fun x => ψ x • v x) g +
        ∑ x, ∑ y, Λ x y * ψ x * inner ℝ (v x - v y) (g x - g y) := by
  have e : ∀ x, ∑ y, Λ x y * ψ x * inner ℝ (v x) (g x) = 0 := fun x => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, h.row_sum]; ring
  have e1 : ∀ x, ψ x * inner ℝ (∑ y, Λ x y • v y) (g x) =
      ∑ y, Λ x y * ψ x * inner ℝ (v y) (g x) := fun x => by
    rw [sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [real_inner_smul_left]; ring
  simp only [pairing, e1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_zero (∑ y, Λ x y * inner ℝ (ψ x) (inner ℝ (v y) (g y))), ← e x,
    ← Finset.sum_add_distrib, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp only [real_inner_smul_left, inner_sub_left, inner_sub_right, RCLike.inner_apply,
    conj_trivial]
  ring

/-- `S(G ∘ f) ≤ K² S(f)` for a `K`-Lipschitz `G`. -/
theorem energy_comp_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Λ : Matrix X X ℝ} (h : IsNetwork Λ) {G : V → W} {K : ℝ}
    (hG : ∀ a b, ‖G a - G b‖ ≤ K * ‖a - b‖) (f : X → V) :
    energy Λ (fun x => G (f x)) ≤ K ^ 2 * energy Λ f := by
  rw [h.energy_eq, h.energy_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have h1 := h.offDiag_nonpos x y hxy
    have h2 : ‖G (f x) - G (f y)‖ ^ 2 ≤ K ^ 2 * ‖f x - f y‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hG _ _) 2
    nlinarith

/-- The inversion step: `b, b'` have length at least one, `|φ - φ'| ≤ (1 + |b| + |b'|) |b - b'|`
and `|φ'| ≤ (1 + |b'|)|b'|`. -/
theorem norm_quotient_sub_le {b b' : V} {φ φ' : ℝ} (hb' : 1 ≤ ‖b'‖) (hbb : ‖b'‖ ≤ ‖b‖)
    (h1 : |φ - φ'| ≤ (1 + ‖b‖ + ‖b'‖) * ‖b - b'‖) (h2 : |φ'| ≤ (1 + ‖b'‖) * ‖b'‖) :
    ‖(φ / ‖b‖ ^ 2) • b - (φ' / ‖b'‖ ^ 2) • b'‖ ≤ 5 * ‖b - b'‖ := by
  have hb : 1 ≤ ‖b‖ := hb'.trans hbb
  have p : 0 < ‖b‖ := by linarith
  have p' : 0 < ‖b'‖ := by linarith
  have inv : ‖(1 / ‖b‖ ^ 2) • b - (1 / ‖b'‖ ^ 2) • b'‖ = ‖b - b'‖ / (‖b‖ * ‖b'‖) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, div_pow, norm_sub_sq_real,
      norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
    ring
  have split : (φ / ‖b‖ ^ 2) • b - (φ' / ‖b'‖ ^ 2) • b' =
      ((φ - φ') / ‖b‖ ^ 2) • b + φ' • ((1 / ‖b‖ ^ 2) • b - (1 / ‖b'‖ ^ 2) • b') := by
    rw [smul_sub, smul_smul, smul_smul, sub_div, sub_smul, mul_one_div, mul_one_div]; abel
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < ‖b‖ ^ 2)]
  have t1 : |φ - φ'| / ‖b‖ ^ 2 * ‖b‖ ≤ 3 * ‖b - b'‖ := by
    rw [show |φ - φ'| / ‖b‖ ^ 2 * ‖b‖ = |φ - φ'| / ‖b‖ by field_simp, div_le_iff₀ p]
    refine h1.trans ?_
    nlinarith [norm_nonneg (b - b')]
  have t2 : |φ'| * (‖b - b'‖ / (‖b‖ * ‖b'‖)) ≤ 2 * ‖b - b'‖ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h3 : |φ'| ≤ 2 * (‖b‖ * ‖b'‖) := by nlinarith
    calc _ ≤ 2 * (‖b‖ * ‖b'‖) * ‖b - b'‖ := by gcongr
      _ = _ := by ring
  linarith

/-! ## The voltage `â = (1, a)` -/

variable {m : ℕ}

/-- `â = (1, a)`. -/
@[expose] def hat (a : Volt m) : Volt (m + 1) := WithLp.toLp 2 (Fin.cons 1 (WithLp.ofLp a))

theorem hat_zero_apply (a : Volt m) : hat a 0 = 1 := by simp [hat]

theorem hat_succ_apply (a : Volt m) (i : Fin m) : hat a i.succ = a i := by simp [hat]

theorem norm_hat_sq (a : Volt m) : ‖hat a‖ ^ 2 = 1 + ‖a‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hat_zero_apply, hat_succ_apply]

theorem norm_hat_sub (a b : Volt m) : ‖hat a - hat b‖ = ‖a - b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hat_zero_apply, hat_succ_apply]

theorem one_le_norm_hat (a : Volt m) : 1 ≤ ‖hat a‖ := by
  have h := norm_hat_sq a
  nlinarith [norm_nonneg (hat a), sq_nonneg ‖a‖]

theorem norm_le_norm_hat (a : Volt m) : ‖a‖ ≤ ‖hat a‖ := by
  have h := norm_hat_sq a
  nlinarith [norm_nonneg (hat a), norm_nonneg a]

theorem norm_hat_le_norm_hat {a b : Volt m} (h : ‖a‖ ≤ ‖b‖) : ‖hat a‖ ≤ ‖hat b‖ := by
  have h1 := norm_hat_sq a
  have h2 := norm_hat_sq b
  have h3 := pow_le_pow_left₀ (norm_nonneg a) h 2
  nlinarith [norm_nonneg (hat a), norm_nonneg (hat b)]

theorem norm_hat_le (a : Volt m) : ‖hat a‖ ≤ 1 + ‖a‖ := by
  have h1 := norm_hat_sq a
  nlinarith [norm_nonneg (hat a), norm_nonneg a]

/-- `G(a) = â φ(a) / |â|²`. -/
@[expose] noncomputable def quot (φ : Volt m → ℝ) (a : Volt m) : Volt (m + 1) :=
  (φ a / ‖hat a‖ ^ 2) • hat a

theorem inner_hat_quot (φ : Volt m → ℝ) (a : Volt m) : inner ℝ (hat a) (quot φ a) = φ a := by
  have h : ‖hat a‖ ^ 2 ≠ 0 := by
    have := one_le_norm_hat a; positivity
  rw [quot, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ h]

theorem norm_quot_sub_le {φ : Volt m → ℝ} (h0 : φ 0 = 0)
    (hφ : ∀ a b, |φ a - φ b| ≤ (1 + ‖a‖ + ‖b‖) * ‖a - b‖) (a b : Volt m) :
    ‖quot φ a - quot φ b‖ ≤ 5 * ‖a - b‖ := by
  wlog h : ‖b‖ ≤ ‖a‖ generalizing a b
  · rw [norm_sub_rev, norm_sub_rev a b]
    exact this b a (le_of_not_ge h)
  rw [← norm_hat_sub a b]
  refine norm_quotient_sub_le (one_le_norm_hat b) (norm_hat_le_norm_hat h) ?_ ?_
  · rw [norm_hat_sub]
    refine (hφ a b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := norm_le_norm_hat a
    have := norm_le_norm_hat b
    linarith
  · have h1 := hφ b 0
    rw [h0, sub_zero, sub_zero, norm_zero, add_zero] at h1
    refine h1.trans ?_
    have h2 := norm_le_norm_hat b
    exact mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)

theorem quot_zero {φ : Volt m → ℝ} (h0 : φ 0 = 0) : quot φ 0 = 0 := by
  simp [quot, h0]

theorem norm_quot_le {φ : Volt m → ℝ} (h0 : φ 0 = 0)
    (hφ : ∀ a b, |φ a - φ b| ≤ (1 + ‖a‖ + ‖b‖) * ‖a - b‖) (a : Volt m) :
    ‖quot φ a‖ ≤ 5 * ‖a‖ := by
  have h := norm_quot_sub_le h0 hφ a 0
  rwa [quot_zero h0, sub_zero, sub_zero] at h

end HDHC.PatchTestsAux
