module

public import HDHC.Statements.CellFour.NodeScalesExist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of `NodeScalesExist.Stmt`

Target: `NodeScalesExist.Stmt`. The terms of the sum are at most `2 * 2^{-j}`.
-/

public section

namespace HDHC

private theorem mesh_rpow (m : ℕ) (s : ℝ) : mesh m ^ s = (3 : ℝ) ^ (-(m * s)) := by
  rw [mesh, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private theorem exists_nodeScales (d : ℕ) (γ : ℝ) (h1 : γ < 1) :
    ∃ a b : ℕ, IsNodeScales d γ a b := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  obtain ⟨a, ha⟩ := exists_nat_ge (4 / (1 - γ))
  have hg : 0 < 1 - γ := by linarith
  have ha' : 4 ≤ a * (1 - γ) := by rwa [div_le_iff₀ hg] at ha
  have e : ∀ x : ℝ, 2 ≤ x → (4 : ℝ) ≤ 3 ^ x := fun x hx => by
    calc (4 : ℝ) ≤ 3 ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h3.le hx
  obtain ⟨b1, hb1⟩ := exists_nat_ge ((a + 2) / (1 - γ))
  obtain ⟨b2, hb2⟩ := pow_unbounded_of_one_lt (100 * (d : ℝ) * 3 ^ a) h3
  refine ⟨a, b1 + b2, ?_, e _ (by linarith), e _ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | h
    · rw [Nat.cast_zero, zero_mul] at ha'; linarith
    · exact h
  · rw [div_le_iff₀ hg] at hb1
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b2) hg.le]
  · exact hb2.le.trans (pow_le_pow_right₀ h3.le (by omega))

private theorem term_le {d : ℕ} {γ : ℝ} {a b : ℕ} (h : IsNodeScales d γ a b) (j : ℕ) :
    (2 : ℝ) ^ j * (mesh (a * j) ^ ((1 - γ) / 2) +
      (mesh (a * j))⁻¹ * mesh (b * j) ^ (1 - γ)) ≤ 2 * (1 / 2) ^ j := by
  have q : ∀ x : ℝ, (4 : ℝ) ≤ 3 ^ x → (3 : ℝ) ^ (-(j * x)) ≤ (1 / 4) ^ j := fun x hx => by
    rw [Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast,
      one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hx j)
  have h2 := q _ h.layer
  have h3 := q _ h.node
  have e1 : mesh (a * j) ^ ((1 - γ) / 2) = (3 : ℝ) ^ (-(j * ((a : ℝ) * (1 - γ) / 2))) := by
    rw [mesh_rpow]; push_cast; congr 1; ring
  have e2 : (mesh (a * j))⁻¹ * mesh (b * j) ^ (1 - γ) =
      (3 : ℝ) ^ (-(j * ((b : ℝ) * (1 - γ) - a))) := by
    rw [mesh_rpow, mesh, inv_inv, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    push_cast; congr 1; ring
  rw [e1, e2]
  calc _ ≤ (2 : ℝ) ^ j * ((1 / 4) ^ j + (1 / 4) ^ j) := by gcongr
    _ = 2 * (1 / 2) ^ j := by
      rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]; ring

private theorem sum_half (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ j = 1 - (1 / 2) ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring

private theorem nodeDepth_bounds (l : ℝ) (hl : 1 ≤ l) :
    l ≤ 2 ^ nodeDepth l ∧ (2 : ℝ) ^ nodeDepth l ≤ 2 * l := by
  have hl0 : 0 < l := by linarith
  have hlog : 0 ≤ Real.logb 2 l := Real.logb_nonneg (by norm_num) hl
  constructor
  · have h1 : Real.logb 2 l ≤ (nodeDepth l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [Real.logb_le_iff_le_rpow (by norm_num) hl0, Real.rpow_natCast] at h1
    exact h1
  · unfold nodeDepth
    rcases le_total 1 ⌈Real.logb 2 l⌉₊ with h | h
    · rw [max_eq_right h]
      have h1 := (Nat.ceil_lt_add_one hlog).le
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num)
        (by norm_num) hl0, Real.rpow_one] at h2
      linarith
    · rw [max_eq_left h]; linarith

theorem NodeScalesExist.proof : NodeScalesExist.Stmt := by
  refine ⟨fun d γ _ h1 => exists_nodeScales d γ h1, fun d γ a b _ _ h N => ?_, nodeDepth_bounds⟩
  refine (Finset.sum_le_sum fun j _ => term_le h j).trans ?_
  rw [← Finset.mul_sum, sum_half]
  have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  linarith

end HDHC
