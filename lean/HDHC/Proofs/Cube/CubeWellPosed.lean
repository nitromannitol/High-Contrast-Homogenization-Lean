module

public import HDHC.Proofs.Cube.Solution
public import HDHC.Statements.Cube.CubeWellPosed

/-!
# The finite cube problem is well posed

Target `CubeWellPosed.Stmt`, node D2.8-wp.

The minimum is attained at `cubeSol`, which is linear in the load, so `M_{Λ,L}[b]` is the value at
`b` of a quadratic form, positive definite because a pair of price zero has no current and a
constant voltage in every cell.
-/

@[expose] public section

namespace HDHC

open CubeQ1 in
theorem CubeWellPosed.proof : CubeWellPosed.Stmt := by
  intro d n _ F hF
  refine ⟨isAdmissiblePair_flat F, fun Λ hΛ => ?_⟩
  have hleast : ∀ b, IsLeast (admissiblePrices Λ F b) (cubePrice Λ F b) := fun b => by
    rw [cubePrice_eq_cubeForm hΛ]
    exact isLeast_admissiblePrices hΛ b
  have hform : ∀ b, blockForm (cubeMatrix Λ F) b = cubePrice Λ F b := by
    intro b
    rw [cubePrice_eq_cubeForm hΛ, blockForm_eq_sum]
    conv_rhs => rw [← sum_blockCoordOf_smul_blockBasis b]
    simp only [blockMatEntry_cubeMatrix hΛ, map_sum, map_smul, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  refine ⟨hleast, hform, fun α β => ?_, fun b hb => ?_, fun Λ' t ht hΛ' hle b => ?_⟩
  · rw [blockMatEntry_cubeMatrix hΛ, blockMatEntry_cubeMatrix hΛ, cubeForm_comm]
  · have hM : ∀ z : F, IsNetwork (Λ z.1) ∧ IsIrreducible (Λ z.1) := fun z => hΛ z.1 z.2
    rw [hform, cubePrice_eq_cubeForm hΛ]
    refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hF.card_pos)) (lt_of_le_of_ne ?_ fun h0 => ?_)
    · exact cubeForm_self_nonneg hM
        (sum_zeroTotal (isCellAdmissible_cubeSol (fun z => Λ z.1) b))
    · exact hb (load_eq_zero_of_cubeForm hF hM h0.symm)
  · obtain ⟨f, h, H, hr⟩ := (isLeast_admissiblePrices hΛ' b).1
    rw [cubePrice_eq_cubeForm hΛ' b, hr]
    refine ((hleast b).2 ⟨f, h, H, rfl⟩).trans ?_
    calc (F.card : ℝ)⁻¹ * ∑ z ∈ F, price (Λ z) (f z) (h z)
        ≤ (F.card : ℝ)⁻¹ * ∑ z ∈ F, t * price (Λ' z) (f z) (h z) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) (by positivity)
          exact hle z hz _ _ (H.zeroTotal z hz)
      _ = _ := by rw [← Finset.mul_sum]; ring

end HDHC
