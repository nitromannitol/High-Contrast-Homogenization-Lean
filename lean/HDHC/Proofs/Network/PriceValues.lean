module

public import HDHC.Proofs.Network.PriceAttained
public import HDHC.Statements.Network.PriceValues

/-!
# Special values of the price

Target `PriceValues.Stmt`, node (2.4), items 3 and 4.

The symmetries (constants, transpose, scaling) hold for every matrix or every network and are
stated separately; the other values use a solution of `S s = h - 𝖪 f`.
-/

@[expose] public section

open Matrix

namespace HDHC

namespace PriceN2

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

theorem dualEnergy_zero (hn : IsNetwork Λ) : dualEnergy Λ (0 : X → ℝ) = 0 := by
  have h := dualEnergy_symPart_mulVec hn (0 : X → ℝ)
  rwa [mulVec_zero, energy_zero_vec] at h

theorem dualEnergy_neg (Λ : Matrix X X ℝ) (k : X → ℝ) : dualEnergy Λ (-k) = dualEnergy Λ k := by
  unfold dualEnergy
  refine (Equiv.neg (X → ℝ)).iSup_congr fun f => ?_
  rw [Equiv.neg_apply, energy_neg, dotProduct_neg, neg_dotProduct]

theorem dualEnergy_transpose (Λ : Matrix X X ℝ) (k : X → ℝ) :
    dualEnergy Λᵀ k = dualEnergy Λ k := by
  unfold dualEnergy
  simp only [energy_transpose]

theorem price_add_const (hn : IsNetwork Λ) (f h : X → ℝ) (c : ℝ) :
    price Λ (fun x => f x + c) h = price Λ f h := by
  have hf : (fun x => f x + c) = f + fun _ => c := rfl
  have he : energy Λ (f + fun _ => c) = energy Λ f := by
    rw [energy_add, symPart_mulVec_const hn, dotProduct_zero, energy_eq_dot_symPart Λ fun _ => c,
      symPart_mulVec_const hn, dotProduct_zero, mul_zero, add_zero, add_zero]
  rw [price, price, hf, he, mulVec_add, antiPart_mulVec_const hn, add_zero]

theorem price_transpose (Λ : Matrix X X ℝ) (f h : X → ℝ) : price Λᵀ f h = price Λ f (-h) := by
  have h1 : h - antiPart Λᵀ *ᵥ f = -(-h - antiPart Λ *ᵥ f) := by
    rw [antiPart_of_transpose, neg_mulVec]
    abel
  rw [price, price, h1, dualEnergy_neg, dualEnergy_transpose, energy_transpose]

theorem price_smul (Λ : Matrix X X ℝ) (f h : X → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    price (s • Λ) f (s • h) = s * price Λ f h := by
  have hanti : antiPart (s • Λ) = s • antiPart Λ := by
    rw [antiPart, antiPart, transpose_smul, ← smul_sub, smul_comm]
  have he : ∀ g : X → ℝ, energy (s • Λ) g = s * energy Λ g := fun g => energy_smul s Λ g
  have hd : ∀ k : X → ℝ, dualEnergy (s • Λ) (s • k) = s * dualEnergy Λ k := fun k => by
    unfold dualEnergy
    rw [Real.mul_iSup_of_nonneg hs]
    refine congrArg iSup (funext fun g => ?_)
    rw [he, smul_dotProduct, smul_eq_mul]
    ring
  rw [price, price, hanti, smul_mulVec, ← smul_sub, hd, he, mul_add]

end PriceN2

open PriceN2 in
theorem PriceValues.proof : PriceValues.Stmt := by
  intro X _ Λ hn hi
  refine ⟨fun f => ?_, fun f h _ => ?_⟩
  · have h1 : price Λ f (Λ *ᵥ f) = 2 * energy Λ f := by
      rw [price_eq_of_solution (s := f) hn (by rw [mulVec_eq_parts Λ f, add_sub_cancel_right]),
        two_mul]
    have h2 : price Λ f (-(Λᵀ *ᵥ f)) = 2 * energy Λ f := by
      rw [price_eq_of_solution (s := -f) hn (by
        rw [transpose_mulVec_eq_parts, mulVec_neg]; abel), energy_neg, two_mul]
    refine ⟨h1, h2, ⟨antiPart Λ *ᵥ f, isZeroTotal_antiPart_mulVec hn f, ?_⟩, ?_⟩
    · rw [price, sub_self, dualEnergy_zero hn, add_zero]
    · rintro r ⟨h, hh, rfl⟩
      obtain ⟨s, hs⟩ := exists_price_solution hn hi f hh
      rw [price_eq_of_solution hn hs]
      exact le_add_of_nonneg_right (hn.energy_nonneg s)
  · refine ⟨?_, price_add_const hn f h, price_transpose Λ f h, fun s hs =>
      price_smul Λ f h hs.le⟩
    rw [price, mulVec_zero, sub_zero, energy_zero_vec, zero_add]

end HDHC
