module

public import HDHC.Statements.Network.NetworkDecomposition
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Proof of `NetworkDecomposition.Stmt`

Target: `NetworkDecomposition.Stmt`. With `c` larger than every diagonal entry of `Λ`, the matrix `1
- Λ / c` is doubly stochastic, and Birkhoff's theorem applies.
-/

public section

open Matrix

namespace HDHC

theorem NetworkDecomposition.proof : NetworkDecomposition.Stmt := by
  intro X _ _ Λ h
  have hdiag : ∀ x, 0 ≤ Λ x x := by
    intro x
    have h1 := h.row_sum x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1
    have : ∑ y ∈ Finset.univ.erase x, Λ x y ≤ 0 := Finset.sum_nonpos fun y hy =>
      h.offDiag_nonpos x y (Finset.ne_of_mem_erase hy).symm
    linarith
  obtain ⟨c, hc0, hle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x, Λ x x ≤ c := by
    refine ⟨1 + ∑ x, Λ x x, ?_, fun x => ?_⟩
    · have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hdiag x
      linarith
    · have := Finset.single_le_sum (fun x _ => hdiag x) (Finset.mem_univ x)
      linarith
  have hM : (1 - c⁻¹ • Λ) ∈ doublyStochastic ℝ X := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · by_cases hij : i = j
      · subst hij
        have := inv_mul_le_one_of_le₀ (hle i) hc0.le
        simpa using this
      · have := mul_nonneg (inv_nonneg.2 hc0.le) (neg_nonneg.2 (h.offDiag_nonpos i j hij))
        simpa [hij] using this
    · simp [Finset.sum_sub_distrib, Matrix.one_apply, ← Finset.mul_sum, h.row_sum]
    · simp [Finset.sum_sub_distrib, Matrix.one_apply, ← Finset.mul_sum, h.col_sum]
  obtain ⟨w, hw, h1, h2⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨fun σ => c * w σ, fun σ => mul_nonneg hc0.le (hw σ), ?_⟩
  have hΛ : Λ = c • (1 - (1 - c⁻¹ • Λ)) := by simp [smul_smul, hc0.ne']
  conv_lhs => rw [hΛ, ← h2]
  simp only [permNetwork, smul_sub, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, h1, one_smul]

end HDHC
