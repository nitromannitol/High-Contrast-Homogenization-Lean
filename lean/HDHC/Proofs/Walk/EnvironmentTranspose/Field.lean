module

public import HDHC.Defs.Walk.Space

/-!
# Transposition of regular cell maps and of network fields

Helper for the target `EnvironmentTranspose.Stmt` (remark after it), and for every statement that is
used for the reversed walk.

The only point is that the commutator of the transposed map is minus the commutator of the map with
the two voltages exchanged.
-/

public section

open Matrix

namespace HDHC

variable {d n : ℕ}

/-- `⟨[𝖠ᵀ, ℓ] v, w⟩ = -⟨[𝖠, ℓ] w, v⟩`. -/
theorem commutator_transpose_dotProduct (A : CellMap d n) (ℓ v w : Terminal d n → ℝ) :
    commutator Aᵀ ℓ v ⬝ᵥ w = -(commutator A ℓ w ⬝ᵥ v) := by
  have h1 : ∀ a b : Terminal d n → ℝ, (Aᵀ *ᵥ a) ⬝ᵥ b = (A *ᵥ b) ⬝ᵥ a := fun a b => by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have h2 : ∀ a b c : Terminal d n → ℝ, (a * b) ⬝ᵥ c = b ⬝ᵥ (a * c) := fun a b c => by
    simp only [dotProduct, Pi.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [commutator, sub_dotProduct, h1, h2]
  ring

/-- The bounds (N1), (N2) of a regular cell map hold for the transposed map. -/
theorem IsRegularCellMap.transpose {U c H : ℝ} {A : CellMap d n} (h : IsRegularCellMap U c H A) :
    IsRegularCellMap U c H Aᵀ where
  isNetwork := h.isNetwork.transpose
  isIrreducible := h.isIrreducible.transpose
  bounds :=
    { mean := fun v => by
        rw [energy_transpose]
        exact h.bounds.mean v
      voltage := fun ℓ b hb hℓ => by
        rw [price_transpose, neg_zero]
        exact h.bounds.voltage ℓ b hb hℓ
      product := fun ℓ v b s hb hℓ hs => by
        rw [energy_transpose, energy_transpose]
        exact h.bounds.product ℓ v b s hb hℓ hs
      comm := fun ℓ v w b hb hℓ => by
        rw [commutator_transpose_dotProduct, abs_neg, energy_transpose, energy_transpose]
        refine (h.bounds.comm ℓ w v b hb hℓ).trans (le_of_eq ?_)
        rw [mul_right_comm U]
        ring }

/-- A network field stays a network field with the same constants after transposition. -/
theorem IsNetworkField.transpose {U c κ₀ : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} (h : IsNetworkField U c κ₀ A H) :
    IsNetworkField U c κ₀ (fun z => (A z)ᵀ) H :=
  ⟨h.one_le_U, h.one_le_H, fun z => (h.regular z).transpose, fun z a => h.rate_le z a⟩

end HDHC
