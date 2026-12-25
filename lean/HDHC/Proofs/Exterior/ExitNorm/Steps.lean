module

public import HDHC.Proofs.Exterior.ExitNorm.Energy
public import HDHC.Defs.Exterior.ThinBox

/-!
# The steps of the exit laws in the norm of the charge

The linear map from the exit data to the solution, the decay of the charged norm, and the final sum
of the powers.
-/

public section

open Matrix

namespace HDHC.ExtF.Exits

variable {n : ℕ}

/-- The map from the data at the exits to the solution in `B`: it solves inside `B`, and it is at
most one for data of size at most one. -/
theorem exit_map {A : (Fin 4 → ℤ) → CellMap 4 n} {m : Contact 4 n → ℝ} {μ : ℝ}
    {B : Set (Fin 4 → ℤ)} {p : Contact 4 n → Contact 4 n → ℝ} (hA : ∀ z, IsNetwork (A z))
    (hm : ∀ x, contactArea 4 n ≤ m x) (hμ : 0 < μ) (hB : B.Finite) (hp : IsExitLaw A m μ B p)
    [Fintype ↥(contactsOf n B \ innerContacts n B)]
    [DecidableEq ↥(contactsOf n B \ innerContacts n B)] :
    ∃ T : (↥(contactsOf n B \ innerContacts n B) → ℝ) →ₗ[ℝ] (Contact 4 n → ℝ),
      (∀ i, T (Pi.single i 1) = fun x => p x i.1) ∧
      (∀ φ, SolvesOn A m μ (T φ) (innerContacts n B)) ∧
      ∀ φ, (∀ i, |φ i| ≤ 1) → ∀ x, |T φ x| ≤ 1 := by
  classical
  set T : (↥(contactsOf n B \ innerContacts n B) → ℝ) →ₗ[ℝ] (Contact 4 n → ℝ) :=
    Fintype.linearCombination ℝ
      (fun i : ↥(contactsOf n B \ innerContacts n B) => fun x => p x i.1) with hTdef
  have hTx : ∀ φ x, T φ x = ∑ i, φ i * p x i.1 := by
    intro φ x
    rw [hTdef, Fintype.linearCombination_apply, Finset.sum_apply]
    rfl
  have hreg : (globalNet A).IsRegular := W3.isRegular_globalNet hA
  have hTsolve : ∀ φ, SolvesOn A m μ (T φ) (innerContacts n B) := by
    intro φ x hx
    have e1 : (globalNet A).op (T φ) x = ∑ i, φ i * (globalNet A).op (fun y => p y i.1) x := by
      rw [show T φ = fun y => ∑ i, φ i * p y i.1 from funext (hTx φ), W3.op_sum hreg]
      exact Finset.sum_congr rfl fun i _ => W3.op_const_mul hreg _ _ _
    rw [e1, hTx, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := (hp i.1 i.2).2 x hx
    linear_combination φ i * this
  have hTout : ∀ φ : ↥(contactsOf n B \ innerContacts n B) → ℝ, (∀ i, |φ i| ≤ 1) →
      ∀ x ∉ innerContacts n B, |T φ x| ≤ 1 := by
    intro φ hφ x hx
    have e1 : T φ x = ∑ i : ↥(contactsOf n B \ innerContacts n B),
        if x = i.1 then φ i else 0 := by
      rw [hTx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hp i.1 i.2).1 x hx, mul_ite, mul_one, mul_zero]
    rw [e1]
    by_cases hxE : x ∈ contactsOf n B \ innerContacts n B
    · rw [Finset.sum_eq_single (⟨x, hxE⟩ : ↥(contactsOf n B \ innerContacts n B))]
      · rw [ite_eq_left rfl]
        exact hφ _
      · intro i _ hi
        exact ite_eq_right fun h => hi (Subtype.ext h.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hxE (by rw [h]; exact i.2), abs_zero]
      exact zero_le_one
  refine ⟨T, fun i => ?_, hTsolve, fun φ hφ => ?_⟩
  · rw [hTdef, Fintype.linearCombination_apply_single, one_smul]
  · refine abs_le_one_of_solves (globalNet A) (k := fun x => μ * m x)
      ((contacts_finite_card (n := n) hB).1.subset (inner_subset_contacts B))
      (fun x _ => mul_pos hμ ?_) (hTsolve φ) (hTout φ hφ)
    exact (contactArea_pos 4 n).trans_le (hm x)

/-- The decay of the charged norm: a fixed number `J` of gains, then the charge bound at the inner
end and the energy bound at the outer end. -/
theorem decay_bound {X t CC CE c₁ γ : ℝ} {J k : ℕ} {E : ℕ → ℝ} (ht1 : 1 ≤ t) (hCC : 0 ≤ CC)
    (hCE : 0 ≤ CE) (hJ : 26 ≤ (J : ℝ) * (1 - γ)) (hE : ∀ j, 0 ≤ E j)
    (hstep : ∀ j < J, E j ≤ CE * t ^ CE * (3 : ℝ) ^ (-((k : ℝ) * (1 - γ))) * E (j + 1))
    (hcb : X ≤ CC * t ^ CC * E 0) (h58 : E J ≤ t ^ 4 * (809 ^ 4 * (c₁ * t ^ ⌈c₁⌉₊))) :
    X ≤ CC * CE ^ J * (809 ^ 4 * c₁) * t ^ (⌈CC⌉₊ + ⌈CE⌉₊ * J + ⌈c₁⌉₊ + 4) *
      ((1 / 3 ^ 13) ^ k) ^ 2 := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  set G : ℝ := CE * t ^ CE * (3 : ℝ) ^ (-((k : ℝ) * (1 - γ))) with hG
  have hG0 : 0 ≤ G := mul_nonneg (mul_nonneg hCE (Real.rpow_nonneg ht0 _))
    (Real.rpow_nonneg (by norm_num) _)
  have iter : ∀ j ≤ J, E 0 ≤ G ^ j * E j := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep j (by omega)) (pow_nonneg hG0 _)
  have hGJ : G ^ J ≤ CE ^ J * t ^ (⌈CE⌉₊ * J) * ((1 / 3 ^ 13) ^ k) ^ 2 := by
    have h3 : ((3 : ℝ) ^ (-((k : ℝ) * (1 - γ)))) ^ J ≤ ((1 / 3 ^ 13) ^ k) ^ 2 := by
      have e2 : ((1 / 3 ^ 13 : ℝ) ^ k) ^ 2 = (3 : ℝ) ^ (-((26 * k : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← pow_mul, div_pow, one_pow,
          ← pow_mul, one_div]
        congr 2
        ring
      rw [e2, ← Real.rpow_mul_natCast (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α := ℝ) k)
      push_cast
      linarith
    have h4 : t ^ CE ≤ t ^ ⌈CE⌉₊ := by
      refine (Real.rpow_le_rpow_of_exponent_le ht1 (Nat.le_ceil CE)).trans_eq ?_
      rw [Real.rpow_natCast]
    rw [hG, mul_pow, mul_pow, pow_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg ht0 _) h4 _) (pow_nonneg hCE _)) h3
      (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _) (by positivity)
  have hCCt : t ^ CC ≤ t ^ ⌈CC⌉₊ := by
    refine (Real.rpow_le_rpow_of_exponent_le ht1 (Nat.le_ceil CC)).trans_eq ?_
    rw [Real.rpow_natCast]
  have h6 := (iter J le_rfl).trans (mul_le_mul hGJ h58 (hE J) (by positivity))
  refine hcb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hCCt hCC) h6 (hE 0)
    (mul_nonneg hCC (pow_nonneg ht0 _))).trans (le_of_eq ?_))
  rw [pow_add, pow_add, pow_add]
  ring

/-- The sum of the powers of `R h`. -/
theorem final_bound {S t N P Q c K1 : ℝ} {q a Nc : ℕ} (ht1 : 1 ≤ t) (hN0 : 0 ≤ N)
    (hN : N ≤ t ^ 4) (hc : 0 ≤ c) (hK1 : 0 ≤ K1) (hQ : Q = (2 * c + 1) * t ^ (a + 4))
    (hP : P = (K1 + 1) * t ^ q) (main : S ≤ N ^ 2 * (6561 * Q + 344 * P))
    (hC : 6561 * (2 * c + 1) + 344 * (K1 + 1) ≤ (Nc : ℝ)) (hq : q + a + 12 ≤ Nc) :
    S ≤ ((2 * Nc : ℕ) : ℝ) * t ^ (2 * Nc) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  set C0 : ℝ := 6561 * (2 * c + 1) + 344 * (K1 + 1) with hC0
  have hQ0 : 0 ≤ Q := hQ ▸ mul_nonneg (by linarith) (pow_nonneg ht0 _)
  have hP0 : 0 ≤ P := hP ▸ mul_nonneg (by linarith) (pow_nonneg ht0 _)
  have hN8 : N ^ 2 ≤ t ^ 8 := by
    have h := pow_le_pow_left₀ hN0 hN 2
    rwa [← pow_mul] at h
  have hsumQP : 6561 * Q + 344 * P ≤ C0 * t ^ (q + a + 4) := by
    have h11 : t ^ (a + 4) ≤ t ^ (q + a + 4) := pow_le_pow_right₀ ht1 (by omega)
    have h12 : t ^ q ≤ t ^ (q + a + 4) := pow_le_pow_right₀ ht1 (by omega)
    have h13 : Q ≤ (2 * c + 1) * t ^ (q + a + 4) :=
      hQ ▸ mul_le_mul_of_nonneg_left h11 (by linarith)
    have h14 : P ≤ (K1 + 1) * t ^ (q + a + 4) :=
      hP ▸ mul_le_mul_of_nonneg_left h12 (by linarith)
    rw [hC0]
    linarith
  refine main.trans ((mul_le_mul hN8 hsumQP (by linarith) (pow_nonneg ht0 _)).trans ?_)
  have e : t ^ 8 * (C0 * t ^ (q + a + 4)) = C0 * t ^ (q + a + 12) := by
    rw [show q + a + 12 = (q + a + 4) + 8 by omega, pow_add t (q + a + 4) 8]
    ring
  rw [e]
  have h2 : C0 ≤ ((2 * Nc : ℕ) : ℝ) :=
    hC.trans (by exact_mod_cast (by omega : Nc ≤ 2 * Nc))
  exact mul_le_mul h2 (pow_le_pow_right₀ ht1 (by omega)) (pow_nonneg ht0 _) (Nat.cast_nonneg _)

end HDHC.ExtF.Exits
