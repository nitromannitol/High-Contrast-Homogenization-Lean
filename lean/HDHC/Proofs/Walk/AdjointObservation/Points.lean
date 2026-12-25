module

public import HDHC.Proofs.Walk.AdjointObservation.Glue

/-!
# Positions of the terminals and the range of a jump

Helpers for `AdjointObservation`: a jump of the joined network connects terminals at distance at
most `3` in the maximum norm.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace AdjointObservation

variable {d n : ℕ}

theorem abs_point_le (a : Terminal d n) (i : Fin d) : |a.point i| ≤ 1 / 2 := by
  unfold Terminal.point
  split_ifs with h
  · unfold Terminal.sign
    split_ifs <;> norm_num [abs_of_nonpos]
  · have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have hk : ((a.idx ⟨i, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ n := by
      exact_mod_cast (a.idx ⟨i, h⟩).isLt
    have h1 : 0 ≤ (((a.idx ⟨i, h⟩ : ℕ) : ℝ) + 1 / 2) * mesh n := by
      unfold mesh; positivity
    have h2 : (((a.idx ⟨i, h⟩ : ℕ) : ℝ) + 1 / 2) * mesh n ≤ 1 := by
      rw [mesh, ← div_eq_mul_inv, div_le_one h3]
      linarith only [hk]
    rw [abs_le]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- A jump of the joined network does not go further than `3` in the maximum norm. -/
theorem norm_point_le (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n}
    (hA : ∀ z, IsNetwork (A z)) {z : Fin d → ℤ} {x y : Contact d n}
    (h : (globalNet A).rate z x y ≠ 0) : ‖y.point‖ ≤ ‖x.point‖ + 3 := by
  obtain ⟨hx, hy⟩ := (hG d n hd A hA).2.2.2.2.2.1 z x y h
  rw [latticeBox, Finset.mem_Icc] at hx hy
  have hstep : ‖y.point - x.point‖ ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have h1 := abs_le.1 (abs_point_le (⟨x.2.1, true, x.2.2⟩ : Terminal d n) i)
    have h2 := abs_le.1 (abs_point_le (⟨y.2.1, true, y.2.2⟩ : Terminal d n) i)
    have h3 : (y.1 i : ℝ) - x.1 i ≤ 2 := by
      have : y.1 i - x.1 i ≤ 2 := by
        have e1 : y.1 i ≤ z i + ((1 : ℕ) : ℤ) := hy.2 i
        have e2 : z i - ((1 : ℕ) : ℤ) ≤ x.1 i := hx.1 i
        omega
      exact_mod_cast this
    have h4 : -2 ≤ (y.1 i : ℝ) - x.1 i := by
      have : -2 ≤ y.1 i - x.1 i := by
        have e1 : z i - ((1 : ℕ) : ℤ) ≤ y.1 i := hy.1 i
        have e2 : x.1 i ≤ z i + ((1 : ℕ) : ℤ) := hx.2 i
        omega
      exact_mod_cast this
    change |(y.1 i : ℝ) + _ - ((x.1 i : ℝ) + _)| ≤ 3
    rw [abs_le]
    exact ⟨by linarith only [h1.2, h2.1, h4], by linarith only [h1.1, h2.2, h3]⟩
  have htri := norm_add_le x.point (y.point - x.point)
  rw [add_sub_cancel] at htri
  linarith only [htri, hstep]

end AdjointObservation

end HDHC
