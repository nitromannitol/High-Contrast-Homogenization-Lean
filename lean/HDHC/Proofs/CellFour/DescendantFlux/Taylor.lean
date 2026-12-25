module

public import HDHC.Proofs.Cell.NonlinearTest.Calculus
public import HDHC.Defs.Network.Facts

/-!
# The Taylor step on a network with a cutoff

Helper for `HDHC.DescendantFlux.Stmt`. The current of `η W(v)` against `v` is the current of `η`
against `Φ(v)`, up to `K L` times the energy, where `W = ∇Φ` and `|η| ≤ K`.
-/

@[expose] public section

namespace HDHC.CellB.DescendantFlux

open NonlinearTestAux in
theorem abs_pairing_smul_sub_le {d n m : ℕ} {Λ : CellMap d n}
    (hΛ : IsNetwork Λ) {W : Volt m → Volt m} {Φ : Volt m → ℝ} {L K : ℝ}
    (hΦ : ∀ b, HasGradientAt Φ (W b) b) (hW : ∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖)
    {η : Terminal d n → ℝ} (hη : ∀ x, |η x| ≤ K) (v : Terminal d n → Volt m) :
    |pairing Λ (fun x => η x • W (v x)) v - pairing Λ η (fun x => Φ (v x))| ≤
      K * L * energy Λ v := by
  have hrow : ∀ (x : Terminal d n) (s : ℝ), ∑ y, Λ x y * s = 0 := fun x s => by
    rw [← Finset.sum_mul, hΛ.row_sum, zero_mul]
  have e1 : pairing Λ (fun x => η x • W (v x)) v =
      ∑ x, ∑ y, -Λ x y * (η x * inner ℝ (W (v x)) (v x - v y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [real_inner_smul_left, inner_sub_right, neg_mul, mul_sub, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, hrow]
    ring
  have hin : ∀ x y, inner ℝ (η x) (Φ (v y)) = η x * Φ (v y) := fun x y => by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have e2 : pairing Λ η (fun x => Φ (v x)) =
      ∑ x, ∑ y, -Λ x y * (η x * (Φ (v x) - Φ (v y))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hin, neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib, hrow]
    ring
  have e3 : K * L * energy Λ v = ∑ x, ∑ y, -Λ x y * (K * (L / 2 * ‖v x - v y‖ ^ 2)) := by
    rw [hΛ.energy_eq]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hj : 0 ≤ -Λ x y := neg_nonneg.2 (hΛ.offDiag_nonpos x y hxy)
  rw [← mul_sub, abs_mul, abs_of_nonneg hj, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (hη x) ?_ (abs_nonneg _)
    ((abs_nonneg _).trans (hη x))) hj
  have h := abs_taylor_le hΦ hW (v x) (v y)
  rw [norm_sub_rev (v y), ← neg_sub (v x) (v y), inner_neg_right] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

end HDHC.CellB.DescendantFlux
