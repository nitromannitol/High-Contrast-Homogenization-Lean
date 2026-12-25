module

public import HDHC.Defs.Network.Facts
public import HDHC.Defs.Walk.Companion
public import HDHC.Proofs.CellFour.Elimination

/-!
# Networks with nodes for the decay in a collar

The density `Γ` of a network with its identity against a function, and elimination and (4.4) for a
network that is scaled and, possibly, transposed.
-/

@[expose] public section

open Matrix

namespace HDHC.ExtF.CollarDecay

section Density

variable {X : Type*} [Fintype X] {T : Matrix X X ℝ}

/-- `Γ(f)(p)`, the part of the energy of `f` at the point `p`. -/
noncomputable def density (T : Matrix X X ℝ) (f : X → ℝ) (p : X) : ℝ :=
  1 / 2 * ∑ q, -T p q * (f p - f q) ^ 2

theorem density_nonneg (hT : IsNetwork T) (f : X → ℝ) (p : X) : 0 ≤ density T f p := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => ?_)
  by_cases h : p = q
  · simp [h]
  · exact mul_nonneg (neg_nonneg.2 (hT.offDiag_nonpos p q h)) (sq_nonneg _)

theorem sum_density (hT : IsNetwork T) (f : X → ℝ) : ∑ p, density T f p = energy T f := by
  rw [hT.energy_eq, Finset.mul_sum]
  simp only [density, Real.norm_eq_abs, sq_abs]

/-- `f Tf = ½ T(f²) + Γ(f)`. -/
theorem mul_mulVec_eq (hT : IsNetwork T) (f : X → ℝ) (p : X) :
    f p * (T *ᵥ f) p = 1 / 2 * (T *ᵥ fun q => f q ^ 2) p + density T f p := by
  have h0 : ∑ q, T p q * f p ^ 2 = 0 := by rw [← Finset.sum_mul, hT.row_sum, zero_mul]
  have h : ∑ q, -T p q * (f p - f q) ^ 2 =
      2 * (∑ q, f p * (T p q * f q)) - ∑ q, T p q * f q ^ 2 - ∑ q, T p q * f p ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [density, mulVec, dotProduct]
  rw [h, h0, ← Finset.mul_sum]
  ring

/-- `Σ g Th = Σ (Tᵀg) h`. -/
theorem sum_mul_mulVec (T : Matrix X X ℝ) (g h : X → ℝ) :
    ∑ p, g p * (T *ᵥ h) p = ∑ p, (Tᵀ *ᵥ g) p * h p := by
  change g ⬝ᵥ (T *ᵥ h) = (Tᵀ *ᵥ g) ⬝ᵥ h
  rw [dotProduct_mulVec, mulVec_transpose]

theorem pairing_smul (s : ℝ) (T : Matrix X X ℝ) (g f : X → ℝ) :
    pairing (s • T) g f = s * pairing T g f := by
  rw [pairing_eq_dotProduct, pairing_eq_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]

end Density

/-! ## The network of a cell -/

section Cell

variable {d n b N k : ℕ} {M U : ℝ} {T : RefinedMap d n b N}

/-- The network of a cell in the orientation `side`: `U⁻¹ T` or its transpose. -/
noncomputable def cellNet (side : Bool) (U : ℝ) (T : RefinedMap d n b N) : RefinedMap d n b N :=
  if side then (U⁻¹ • T)ᵀ else U⁻¹ • T

/-- The cell map in the orientation `side`. -/
noncomputable def cellMapOf (side : Bool) (A : CellMap d n) : CellMap d n := if side then Aᵀ else A

theorem isElimination_smul {X Y : Type*} [Fintype X] [Fintype Y] {T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}
    {Λ : Matrix X X ℝ} (h : IsElimination T Λ) (s : ℝ) : IsElimination (s • T) (s • Λ) := by
  intro f
  obtain ⟨fh, hfh, hx⟩ := h f
  refine ⟨fh, ⟨hfh.eq_terminal, fun y => ?_⟩, fun x => ?_⟩
  · simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, hfh.eq_zero, smul_zero]
  · rw [smul_mulVec, smul_mulVec, Pi.smul_apply, Pi.smul_apply, hx]

theorem hasNodeBound_smul (h : HasNodeBound k M T) {s : ℝ} (hs : 0 ≤ s) :
    HasNodeBound k M (s • T) := by
  intro f hf ℓ hℓ
  have h1 := mul_le_mul_of_nonneg_left (h f hf ℓ hℓ) hs
  simp only [energy, transpose_smul, pairing_smul, abs_mul, abs_of_nonneg hs] at h1 ⊢
  linarith only [h1]

theorem hasNodeBound_transpose (h : HasNodeBound k M T) : HasNodeBound k M Tᵀ := by
  intro f hf ℓ hℓ
  rw [transpose_transpose, energy_transpose, add_comm]
  exact h f hf ℓ hℓ

variable {l : ℝ} {Λ : CellMap d n} (h : IsNodeNetwork l M T Λ) (side : Bool)
include h

theorem isNetwork_cellNet (hU : 0 ≤ U) : IsNetwork (cellNet side U T) := by
  have h1 := h.isNetwork.smul (s := U⁻¹) (inv_nonneg.2 hU)
  unfold cellNet
  split
  · exact h1.transpose
  · exact h1

theorem hasNodeBound_cellNet (hU : 0 ≤ U) :
    HasNodeBound (nodeDepth l) M (cellNet side U T) := by
  have h1 := hasNodeBound_smul h.bound (s := U⁻¹) (inv_nonneg.2 hU)
  unfold cellNet
  split
  · exact hasNodeBound_transpose h1
  · exact h1

/-- Elimination of the nodes in `U⁻¹ T` gives `Λ / √U`. -/
theorem elim_cellNet (hl : l = √U) (hU : 0 < U) :
    CellA.Elimination.elim (cellNet side U T) = cellMapOf side ((√U)⁻¹ • Λ) := by
  have h0 : IsNetwork (U⁻¹ • T) := h.isNetwork.smul (inv_nonneg.2 hU.le)
  have h1 : IsElimination (U⁻¹ • T) ((√U)⁻¹ • Λ) := by
    have h2 := isElimination_smul h.isElimination U⁻¹
    have h3 : U⁻¹ * √U = (√U)⁻¹ := by
      have hs : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
      field_simp
      rw [Real.sq_sqrt hU.le]
    rwa [smul_smul, hl, h3] at h2
  have h4 := (CellA.Elimination.eq_elim h0 h1).symm
  unfold cellNet cellMapOf
  split
  · rw [CellA.Elimination.elim_transpose h0, h4]
  · exact h4

end Cell

end HDHC.ExtF.CollarDecay
