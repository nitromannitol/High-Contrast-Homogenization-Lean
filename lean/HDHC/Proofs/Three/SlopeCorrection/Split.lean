module

public import HDHC.Defs.Compact.Patches
public import HDHC.Defs.Three.Change
import HDHC.Proofs.Compact.RadiusCovering.Cost
import HDHC.Proofs.Walk.WalkProjection.Moments

/-!
# The price and the mass of a sum of corrections

Helpers for `SlopeCorrection.Stmt`: the price of a cell is a quadratic form, so the price of the sum
of `N + 1` corrections and of one term without correction is at most `N + 2` times the sum of their
prices, and the same holds for the mass.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal

namespace HDHC.H11

variable {d n N : ℕ}

theorem price_split {U : ℝ} {A : CellMap d n} (hA : IsNetwork A) (hI : IsIrreducible A)
    (K : Mat d) (f : Fin (N + 1) → Vec d) (aL a : Vec d) (ha : a = ∑ i, f i + aL)
    (y : Fin (N + 1) → Contact d n → ℝ) (g : Fin (N + 1) → (Fin d → ℤ) → Terminal d n → ℝ)
    (hg : ∀ i z, IsZeroTotal (g i z)) (z : Fin d → ℤ) :
    ENNReal.ofReal (unitPrice U A (cellFlatVolt a + cellVolt (∑ i, y i) z)
        (flatCurrent (K *ᵥ a) + (∑ i, g i) z)) ≤
      ((N + 2 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (unitPrice U A (cellFlatVolt aL) (flatCurrent (K *ᵥ aL))) +
          ∑ i, ENNReal.ofReal (unitPrice U A (cellFlatVolt (f i) + cellVolt (y i) z)
            (flatCurrent (K *ᵥ f i) + g i z))) := by
  set fo : Option (Fin (N + 1)) → Terminal d n → ℝ := fun o =>
    o.elim (cellFlatVolt aL) (fun i => cellFlatVolt (f i) + cellVolt (y i) z) with hfo
  set qo : Option (Fin (N + 1)) → Terminal d n → ℝ := fun o =>
    o.elim (flatCurrent (K *ᵥ aL)) (fun i => flatCurrent (K *ᵥ f i) + g i z) with hqo
  have hzt : ∀ o, IsZeroTotal ((√U)⁻¹ • qo o) := by
    intro o
    refine PriceN2.isZeroTotal_smul ?_ _
    rcases o with _ | i
    · exact W8.isZeroTotal_flatCurrent _
    · have h1 := W8.isZeroTotal_flatCurrent (n := n) (K *ᵥ f i)
      have h2 := hg i z
      change ∑ a, (flatCurrent (K *ᵥ f i) a + g i z a) = 0
      rw [Finset.sum_add_distrib, h1, h2, add_zero]
  have hsumf : cellFlatVolt a + cellVolt (∑ i, y i) z = ∑ o, fo o := by
    rw [Fintype.sum_option, hfo]
    dsimp only [Option.elim]
    funext b
    rw [ha]
    simp only [Pi.add_apply, Finset.sum_apply, cellFlatVolt, cellVolt, vecDot, add_mul,
      Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    ring
  have hsumq : flatCurrent (K *ᵥ a) + (∑ i, g i) z = ∑ o, qo o := by
    rw [Fintype.sum_option, hqo]
    dsimp only [Option.elim]
    funext b
    rw [ha, mulVec_add, mulVec_sum]
    simp only [Pi.add_apply, Finset.sum_apply, flatCurrent, vecDot, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  have h1 := price_sum_le hA hI Finset.univ fo (fun o => (√U)⁻¹ • qo o) hzt
  rw [← Finset.smul_sum, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    ← hsumf, ← hsumq] at h1
  have h0 : ∀ o, 0 ≤ unitPrice U A (fo o) (qo o) := fun o =>
    PriceN2.price_nonneg hA hI _ (hzt o)
  refine (ENNReal.ofReal_le_ofReal (show unitPrice U A
      (cellFlatVolt a + cellVolt (∑ i, y i) z) (flatCurrent (K *ᵥ a) + (∑ i, g i) z) ≤
      ((N + 2 : ℕ) : ℝ) * ∑ o, unitPrice U A (fo o) (qo o) from h1)).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun o _ => h0 o, Fintype.sum_option]
  rfl

theorem mass_split {m : Contact d n → ℝ} (hm : ∀ a, 0 ≤ m a)
    (y : Fin (N + 1) → Contact d n → ℝ) (z : Fin d → ℤ) :
    ENNReal.ofReal (faceSum z fun a => m a * (∑ i, y i) a ^ 2) ≤
      ((N + 1 : ℕ) : ℝ≥0∞) * ∑ i, ENNReal.ofReal (faceSum z fun a => m a * y i a ^ 2) := by
  have h0 : ∀ i, 0 ≤ faceSum z fun a => m a * y i a ^ 2 := fun i =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
  have h1 : (faceSum z fun a => m a * (∑ i, y i) a ^ 2) ≤
      ((N + 1 : ℕ) : ℝ) * ∑ i, faceSum z fun a => m a * y i a ^ 2 := by
    unfold faceSum
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((N + 1 : ℕ)) : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hm _)
    rw [Finset.sum_apply]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i]

end HDHC.H11
