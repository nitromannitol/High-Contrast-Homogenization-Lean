module

public import HDHC.Defs.Network.Facts
public import HDHC.Defs.Network.Price
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The symmetric and the skew part of a network

Helpers for `PriceAttained.Stmt` and the other statements on the price: the energy of a voltage with
values in `ℝ` is `⟨f, S f⟩`, the skew part `𝖪` is skew, both parts of a network vanish on constants
and have values of total zero, and the energy satisfies the Cauchy-Schwarz inequality.
-/

@[expose] public section

open Matrix

namespace HDHC.PriceN2

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

omit [Fintype X] in
theorem symPart_transpose (Λ : Matrix X X ℝ) : (symPart Λ)ᵀ = symPart Λ := by
  rw [symPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

omit [Fintype X] in
theorem symPart_of_transpose (Λ : Matrix X X ℝ) : symPart Λᵀ = symPart Λ := by
  rw [symPart, symPart, transpose_transpose, add_comm]

omit [Fintype X] in
theorem antiPart_of_transpose (Λ : Matrix X X ℝ) : antiPart Λᵀ = -antiPart Λ := by
  rw [antiPart, antiPart, transpose_transpose, ← smul_neg, neg_sub]

omit [Fintype X] in
theorem symPart_add_antiPart (Λ : Matrix X X ℝ) : symPart Λ + antiPart Λ = Λ := by
  ext x y
  simp [symPart, antiPart]
  ring

omit [Fintype X] in
theorem symPart_sub_antiPart (Λ : Matrix X X ℝ) : symPart Λ - antiPart Λ = Λᵀ := by
  ext x y
  simp [symPart, antiPart]
  ring

theorem mulVec_eq_parts (Λ : Matrix X X ℝ) (f : X → ℝ) :
    Λ *ᵥ f = symPart Λ *ᵥ f + antiPart Λ *ᵥ f := by
  rw [← add_mulVec, symPart_add_antiPart]

theorem transpose_mulVec_eq_parts (Λ : Matrix X X ℝ) (f : X → ℝ) :
    Λᵀ *ᵥ f = symPart Λ *ᵥ f - antiPart Λ *ᵥ f := by
  rw [← sub_mulVec, symPart_sub_antiPart]

theorem dot_symPart_comm (Λ : Matrix X X ℝ) (a b : X → ℝ) :
    a ⬝ᵥ (symPart Λ *ᵥ b) = b ⬝ᵥ (symPart Λ *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, symPart_transpose, dotProduct_comm]

theorem dot_antiPart_comm (Λ : Matrix X X ℝ) (a b : X → ℝ) :
    a ⬝ᵥ (antiPart Λ *ᵥ b) = -(b ⬝ᵥ (antiPart Λ *ᵥ a)) := by
  have h : (antiPart Λ)ᵀ = -antiPart Λ := by
    rw [antiPart, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem dot_antiPart_self (Λ : Matrix X X ℝ) (a : X → ℝ) : a ⬝ᵥ (antiPart Λ *ᵥ a) = 0 := by
  have h := dot_antiPart_comm Λ a a
  linarith

theorem energy_eq_dot_symPart (Λ : Matrix X X ℝ) (f : X → ℝ) :
    energy Λ f = f ⬝ᵥ (symPart Λ *ᵥ f) := by
  rw [energy, pairing_eq_dotProduct, mulVec_eq_parts, dotProduct_add, dot_antiPart_self,
    add_zero]

theorem energy_transpose (Λ : Matrix X X ℝ) (f : X → ℝ) : energy Λᵀ f = energy Λ f :=
  pairing_transpose Λ f f

theorem energy_add (Λ : Matrix X X ℝ) (f g : X → ℝ) :
    energy Λ (f + g) = energy Λ f + 2 * (f ⬝ᵥ (symPart Λ *ᵥ g)) + energy Λ g := by
  simp only [energy_eq_dot_symPart, mulVec_add, add_dotProduct, dotProduct_add,
    dot_symPart_comm Λ g f]
  ring

theorem energy_smul_vec (Λ : Matrix X X ℝ) (c : ℝ) (f : X → ℝ) :
    energy Λ (c • f) = c ^ 2 * energy Λ f := by
  simp only [energy_eq_dot_symPart, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem energy_neg (Λ : Matrix X X ℝ) (f : X → ℝ) : energy Λ (-f) = energy Λ f := by
  simp only [energy_eq_dot_symPart, mulVec_neg, neg_dotProduct_neg]

theorem energy_sub (Λ : Matrix X X ℝ) (f g : X → ℝ) :
    energy Λ (f - g) = energy Λ f - 2 * (f ⬝ᵥ (symPart Λ *ᵥ g)) + energy Λ g := by
  rw [sub_eq_add_neg, energy_add, energy_neg, mulVec_neg, dotProduct_neg]
  ring

theorem energy_zero_vec (Λ : Matrix X X ℝ) : energy Λ (0 : X → ℝ) = 0 := by
  rw [energy_eq_dot_symPart, zero_dotProduct]

/-! ## Constants and totals -/

theorem mulVec_const_of_row_sum {M : Matrix X X ℝ} (h : ∀ x, ∑ y, M x y = 0) (c : ℝ) :
    M *ᵥ (fun _ => c) = 0 := by
  funext x
  simp [mulVec, dotProduct, ← Finset.sum_mul, h x]

theorem sum_mulVec_of_col_sum {M : Matrix X X ℝ} (h : ∀ y, ∑ x, M x y = 0) (v : X → ℝ) :
    ∑ x, (M *ᵥ v) x = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, h]

theorem symPart_row_sum (h : IsNetwork Λ) (x : X) : ∑ y, symPart Λ x y = 0 := by
  simp [symPart, ← Finset.mul_sum, Finset.sum_add_distrib, h.row_sum, h.col_sum]

theorem symPart_col_sum (h : IsNetwork Λ) (y : X) : ∑ x, symPart Λ x y = 0 := by
  simp [symPart, ← Finset.mul_sum, Finset.sum_add_distrib, h.row_sum, h.col_sum]

theorem antiPart_row_sum (h : IsNetwork Λ) (x : X) : ∑ y, antiPart Λ x y = 0 := by
  simp [antiPart, ← Finset.mul_sum, Finset.sum_sub_distrib, h.row_sum, h.col_sum]

theorem antiPart_col_sum (h : IsNetwork Λ) (y : X) : ∑ x, antiPart Λ x y = 0 := by
  simp [antiPart, ← Finset.mul_sum, Finset.sum_sub_distrib, h.row_sum, h.col_sum]

theorem symPart_mulVec_const (h : IsNetwork Λ) (c : ℝ) : symPart Λ *ᵥ (fun _ => c) = 0 :=
  mulVec_const_of_row_sum (symPart_row_sum h) c

theorem antiPart_mulVec_const (h : IsNetwork Λ) (c : ℝ) : antiPart Λ *ᵥ (fun _ => c) = 0 :=
  mulVec_const_of_row_sum (antiPart_row_sum h) c

theorem isZeroTotal_symPart_mulVec (h : IsNetwork Λ) (v : X → ℝ) :
    IsZeroTotal (symPart Λ *ᵥ v) :=
  sum_mulVec_of_col_sum (symPart_col_sum h) v

theorem isZeroTotal_antiPart_mulVec (h : IsNetwork Λ) (v : X → ℝ) :
    IsZeroTotal (antiPart Λ *ᵥ v) :=
  sum_mulVec_of_col_sum (antiPart_col_sum h) v

theorem isZeroTotal_add {h k : X → ℝ} (hh : IsZeroTotal h) (hk : IsZeroTotal k) :
    IsZeroTotal (h + k) := by
  unfold IsZeroTotal at *
  simp [Finset.sum_add_distrib, hh, hk]

theorem isZeroTotal_sub {h k : X → ℝ} (hh : IsZeroTotal h) (hk : IsZeroTotal k) :
    IsZeroTotal (h - k) := by
  unfold IsZeroTotal at *
  simp [Finset.sum_sub_distrib, hh, hk]

theorem isZeroTotal_smul {h : X → ℝ} (hh : IsZeroTotal h) (c : ℝ) : IsZeroTotal (c • h) := by
  unfold IsZeroTotal at *
  simp [← Finset.mul_sum, hh]

/-- Cauchy-Schwarz for the energy form of a network. -/
theorem sq_dot_symPart_le (h : IsNetwork Λ) (f g : X → ℝ) :
    (f ⬝ᵥ (symPart Λ *ᵥ g)) ^ 2 ≤ energy Λ f * energy Λ g := by
  have h1 : ∀ t : ℝ, 0 ≤ energy Λ g * (t * t) + 2 * (f ⬝ᵥ (symPart Λ *ᵥ g)) * t + energy Λ f := by
    intro t
    have h2 := h.energy_nonneg (f + t • g)
    rw [energy_add, energy_smul_vec, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
    linear_combination h2
  have h3 := discrim_le_zero h1
  rw [discrim] at h3
  nlinarith

end HDHC.PriceN2
