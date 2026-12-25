module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Cell inequalities for the limit voltage

Helpers for `IterationLimit.Stmt`: the weighted Cauchy–Schwarz inequality for the energy of a sum,
the bound of the differences of a voltage on one cell by its energy, and the connectedness of the
terminals.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ}

/-- `E(Σ f_i) ≤ (Σ λ_i) Σ E(f_i) / λ_i`. -/
theorem energy_sum_le {ι : Type*} {M : CellMap d n} (hM : IsNetwork M) (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (f : ι → Terminal d n → ℝ) :
    energy M (∑ i ∈ s, f i) ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, energy M (f i) / w i := by
  have h : ∀ u : Terminal d n → ℝ,
      energy M u = 1 / 2 * ∑ x, ∑ y, -M x y * ‖u x - u y‖ ^ 2 := hM.energy_eq
  have hsq : ∀ a b : Terminal d n, ((∑ i ∈ s, f i) a - (∑ i ∈ s, f i) b) ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, (f i a - f i b) ^ 2 / w i := by
    intro a b
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have h0 : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
    have := Finset.sq_sum_div_le_sum_sq_div s (fun i => f i a - f i b) hw
    rw [div_le_iff₀ h0] at this
    rwa [mul_comm]
  have h1 : ∑ x, ∑ y, -M x y * ‖(∑ i ∈ s, f i) x - (∑ i ∈ s, f i) y‖ ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, (∑ x, ∑ y, -M x y * ‖f i x - f i y‖ ^ 2) / w i := by
    have h2 : (∑ i ∈ s, w i) * ∑ i ∈ s, (∑ x, ∑ y, -M x y * ‖f i x - f i y‖ ^ 2) / w i =
        ∑ x, ∑ y, -M x y * ((∑ i ∈ s, w i) * ∑ i ∈ s, (f i x - f i y) ^ 2 / w i) := by
      simp only [Real.norm_eq_abs, sq_abs, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp
    have h0 : 0 ≤ -M x y := neg_nonneg.2 (hM.offDiag_nonpos x y hxy)
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (hsq x y) h0
  have h3 : ∑ i ∈ s, energy M (f i) / w i =
      1 / 2 * ∑ i ∈ s, (∑ x, ∑ y, -M x y * ‖f i x - f i y‖ ^ 2) / w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h]; ring
  rw [h, h3]
  linear_combination (1 / 2 : ℝ) * h1

/-- The energy of `-f` is that of `f`. -/
theorem energy_neg_eq {M : CellMap d n} (hM : IsNetwork M) (f : Terminal d n → ℝ) :
    energy M (-f) = energy M f := by
  have h : ∀ u : Terminal d n → ℝ,
      energy M u = 1 / 2 * ∑ x, ∑ y, -M x y * ‖u x - u y‖ ^ 2 := hM.energy_eq
  rw [h, h]
  simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]

/-- The differences of `v` on one cell are bounded by its energy. -/
theorem sq_diff_le {U c H : ℝ} {M : CellMap d n} (hM : IsRegularCellMap U c H M)
    (v : Terminal d n → ℝ) (a b : Terminal d n) :
    (v a - v b) ^ 2 ≤ 4 / contactArea d n * (c * H ^ c * U) * energy M v := by
  have hω := contactArea_pos d n
  have h := hM.bounds.mean v
  have h1 : ∀ x : Terminal d n,
      contactArea d n * (v x - areaMean v) ^ 2 ≤ c * H ^ c * U * energy M v := by
    intro x
    refine le_trans ?_ h
    refine le_trans (le_of_eq (by rw [Real.norm_eq_abs, sq_abs])) (Finset.single_le_sum
      (f := fun y => contactArea d n * ‖v y - areaMean v‖ ^ 2) (fun y _ => ?_) (Finset.mem_univ x))
    exact mul_nonneg hω.le (sq_nonneg _)
  have h2 : (v a - v b) ^ 2 ≤ 2 * (v a - areaMean v) ^ 2 + 2 * (v b - areaMean v) ^ 2 := by
    nlinarith [sq_nonneg (v a - areaMean v + (v b - areaMean v))]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hω]
  have h3 := h1 a
  have h4 := h1 b
  have h5 := mul_le_mul_of_nonneg_left h2 hω.le
  linear_combination h5 + 2 * h3 + 2 * h4

/-- An equivalence relation on the terminals that relates the terminals of each cell is total. -/
theorem rel_of_cells (R : Contact d n → Contact d n → Prop) (hR : Equivalence R)
    (hcell : ∀ z a b, R (glue z a) (glue z b)) (y y' : Contact d n) : R y y' := by
  let st : Setoid (Contact d n) := ⟨R, hR⟩
  have hsame : ∀ (z : Fin d → ℤ) (a : Terminal d n) (b : Terminal d n),
      Quotient.mk st (glue z a) = Quotient.mk st (glue z b) := fun z a b =>
    Quotient.sound (hcell z a b)
  set a₀ : Terminal d n := W3.posTerm y with ha₀
  have hshift : ∀ (z : Fin d → ℤ) (i : Fin d),
      Quotient.mk st (glue (z + Pi.single i 1) a₀) = Quotient.mk st (glue z a₀) := by
    intro z i
    set f : {j : Fin d // j ≠ i} → Fin (3 ^ n) := fun _ => ⟨0, by positivity⟩
    rw [hsame (z + Pi.single i 1) a₀ ⟨i, false, f⟩, hsame z a₀ ⟨i, true, f⟩,
      W3.glue_shared z i f]
  have hall : ∀ w : Contact d n, Quotient.mk st w = Quotient.mk st (glue 0 a₀) := by
    intro w
    conv_lhs => rw [← W3.glue_posTerm w]
    rw [hsame w.1 (W3.posTerm w) a₀]
    exact W3.eq_of_forall_unit_shift (fun z => Quotient.mk st (glue z a₀)) hshift w.1 0
  exact Quotient.exact ((hall y).trans (hall y').symm)

end HDHC.W9
