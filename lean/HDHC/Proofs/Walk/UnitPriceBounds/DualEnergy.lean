module

public import HDHC.Proofs.Network.PriceValues
public import HDHC.Proofs.Network.PriceAttained
public import Mathlib.Analysis.Real.Sqrt

/-!
# The dual energy of a current, and the price of a voltage with a current

Helper for `UnitPriceBounds.Stmt`, also used for (5.6)-(5.7).

For a cell map with the Poincaré bound `‖v - v̄‖²_ω ≤ M E(v)` the dual energy of a current of total
zero is at most `M ‖k‖²_{ω⁻¹}`. The price of `(f, h)` is at most twice the price of `(f, 0)` plus
twice the dual energy of `h`.
-/

public section

open Matrix

namespace HDHC

namespace WalkW5

section Finite

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

/-- `E(a + b) ≤ 2 E(a) + 2 E(b)`. -/
theorem energy_add_le_two (hn : IsNetwork Λ) (a b : X → ℝ) :
    energy Λ (a + b) ≤ 2 * energy Λ a + 2 * energy Λ b := by
  have h := hn.energy_nonneg (a - b)
  rw [PriceN2.energy_sub] at h
  rw [PriceN2.energy_add]
  linarith

/-- `𝒬(f, h) ≤ 2 𝒬(f, 0) + 2 ‖h‖²_{S⁻¹}`. -/
theorem price_le_two_add (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ) {h : X → ℝ}
    (hh : IsZeroTotal h) : price Λ f h ≤ 2 * price Λ f 0 + 2 * dualEnergy Λ h := by
  obtain ⟨a, ha⟩ := PriceN2.exists_symPart_solution hn hi hh
  obtain ⟨b, hb⟩ := PriceN2.exists_price_solution hn hi f
    (h := 0) (by simp [IsZeroTotal])
  have hs : symPart Λ *ᵥ (a + b) = h - antiPart Λ *ᵥ f := by
    rw [mulVec_add, ha, hb]
    abel
  rw [PriceN2.price_eq_of_solution hn hs, PriceN2.price_eq_of_solution hn hb, ← ha,
    PriceN2.dualEnergy_symPart_mulVec hn]
  have h1 := energy_add_le_two hn a b
  have h2 := hn.energy_nonneg f
  linarith

end Finite

variable {d n : ℕ}

theorem currentNormSq_nonneg (k : Terminal d n → ℝ) : 0 ≤ currentNormSq k :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le

theorem currentNormSq_smul (s : ℝ) (k : Terminal d n → ℝ) :
    currentNormSq (s • k) = s ^ 2 * currentNormSq k := by
  simp only [currentNormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Real.norm_eq_abs,
    sq_abs]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Cauchy-Schwarz between currents and voltages of a cell. -/
theorem sq_dotProduct_le_current_area (k g : Terminal d n → ℝ) :
    (k ⬝ᵥ g) ^ 2 ≤ currentNormSq k * areaNormSq g := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => div_nonneg (sq_nonneg _) (contactArea_pos d n).le)
    (fun x _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)) fun x _ => ?_
  have h := (contactArea_pos d n).ne'
  simp only [Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by field_simp)

/-- A current of total zero has the dual energy at most `M ‖k‖²_{ω⁻¹}`, where `M` is a Poincaré
constant of the cell map. -/
theorem dualEnergy_le_currentNormSq {M : ℝ} {A : CellMap d n} (hn : IsNetwork A)
    (hi : IsIrreducible A) (hM : 0 ≤ M)
    (hmean : ∀ v : Terminal d n → ℝ, areaNormSq (fun x => v x - areaMean v) ≤ M * energy A v)
    {k : Terminal d n → ℝ} (hk : IsZeroTotal k) : dualEnergy A k ≤ M * currentNormSq k := by
  obtain ⟨a, ha⟩ := PriceN2.exists_symPart_solution hn hi hk
  rw [← ha, PriceN2.dualEnergy_symPart_mulVec hn, ha]
  have h0 : 0 ≤ energy A a := hn.energy_nonneg a
  have h1 : energy A a = k ⬝ᵥ (fun x => a x - areaMean a) := by
    have h2 : k ⬝ᵥ (fun x => a x - areaMean a) = k ⬝ᵥ a := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hk, zero_mul, sub_zero]
    rw [h2, PriceN2.energy_eq_dot_symPart, ha, dotProduct_comm]
  have h3 := sq_dotProduct_le_current_area k (fun x => a x - areaMean a)
  rw [← h1] at h3
  have h4 : energy A a ^ 2 ≤ currentNormSq k * (M * energy A a) :=
    h3.trans (mul_le_mul_of_nonneg_left (hmean a) (currentNormSq_nonneg k))
  rcases h0.eq_or_lt with h5 | h5
  · rw [← h5]
    exact mul_nonneg hM (currentNormSq_nonneg k)
  · exact le_of_mul_le_mul_right (by nlinarith) h5

end WalkW5

end HDHC
