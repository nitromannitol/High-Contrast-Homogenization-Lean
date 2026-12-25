module

public import HDHC.Statements.Network.NetworkSeparation
import HDHC.Proofs.Network.CyclicPotential.Farkas
import Mathlib.LinearAlgebra.Pi

/-!
# Proof of `NetworkSeparation.Stmt`

Target: `NetworkSeparation.Stmt`. Farkas' lemma in `ℝ^ι` for the point `-b`, with the generators
`(L_i (permutation at k))_i` and `- e_i`. The proof is the architect's.
-/

public section

open Matrix

namespace HDHC

private theorem isNetwork_permNetwork {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) : IsNetwork (permNetwork σ) := by
  have e : ∀ x y, permNetwork σ x y
      = (if x = y then (1 : ℝ) else 0) - if σ x = y then 1 else 0 := by
    intro x y
    simp [permNetwork, Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  refine ⟨fun x y h => ?_, fun x => ?_, fun y => ?_⟩
  · rw [e, ite_eq_right_of_eq_false _ _ (eq_false h)]
    split_ifs <;> norm_num
  · simp [e, Finset.sum_sub_distrib]
  · simp only [e, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp σ (fun x => if x = y then (1 : ℝ) else 0)]
    simp

private theorem isNetwork_sum_permNetwork {X : Type*} [Fintype X] [DecidableEq X]
    (w : Equiv.Perm X → ℝ) (hw : ∀ σ, 0 ≤ w σ) :
    IsNetwork (∑ σ, w σ • permNetwork σ : Matrix X X ℝ) := by
  have h := fun σ => (isNetwork_permNetwork σ).smul (hw σ)
  refine ⟨fun x y hxy => ?_, fun x => ?_, fun y => ?_⟩
  · rw [Matrix.sum_apply]
    exact Finset.sum_nonpos fun σ _ => (h σ).offDiag_nonpos x y hxy
  · simp_rw [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun σ _ => (h σ).row_sum x
  · simp_rw [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun σ _ => (h σ).col_sum y

theorem NetworkSeparation.proof : NetworkSeparation.Stmt := by
  intro κ _ _ X _ _ ι _ L b
  classical
  rcases N1.farkas (Sum.elim (fun p : Σ k, Equiv.Perm (X k) =>
      fun i => L i (Pi.single p.1 (permNetwork p.2)))
    (fun j : ι => -(Pi.single j (1 : ℝ)))) (-b) with ⟨c, hc, h⟩ | ⟨f, hf, h⟩
  · refine Or.inl ⟨fun k => ∑ σ, c (.inl ⟨k, σ⟩) • permNetwork σ,
      fun k => isNetwork_sum_permNetwork _ fun σ => hc _, fun i => ?_⟩
    have hT : (fun k => ∑ σ, c (.inl ⟨k, σ⟩) • permNetwork σ : ∀ k, Matrix (X k) (X k) ℝ) =
        ∑ p : Σ k, Equiv.Perm (X k), c (.inl p) • Pi.single p.1 (permNetwork p.2) := by
      rw [Fintype.sum_sigma,
        ← Finset.univ_sum_single (fun k => ∑ σ, c (.inl ⟨k, σ⟩) • permNetwork σ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := map_sum (LinearMap.single ℝ (fun k => Matrix (X k) (X k) ℝ) k)
        (fun σ => c (.inl ⟨k, σ⟩) • permNetwork σ) Finset.univ
      simpa only [map_smul, LinearMap.single_apply] using this
    have := congrFun h i
    simp only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.neg_apply, Pi.single_apply, smul_eq_mul, mul_neg, mul_ite, mul_one,
      mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [hT]
    simp only [map_sum, map_smul, smul_eq_mul]
    linarith [hc (.inr i)]
  · have key : ∀ v : ι → ℝ, ∑ i, f (-(Pi.single i 1)) * v i = -f v := by
      intro v
      rw [← N1.sum_apply_single_mul f v, ← Finset.sum_neg_distrib]
      simp only [map_neg, neg_mul]
    refine Or.inr ⟨fun i => f (-(Pi.single i 1)), fun i => hf (.inr i), ?_, fun k σ => ?_⟩
    · rw [key]
      simpa using h
    · rw [key]
      simpa using hf (.inl ⟨k, σ⟩)

end HDHC
