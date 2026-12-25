module

public import HDHC.Defs.Network.Facts

/-!
# Networks do not see constants; scalar voltages as one-component voltages

Helpers for `ReductionTestsSuffice.Stmt` and `ReductionTestsBound.Stmt`.
-/

public section

namespace HDHC.N1

section Constants

variable {X : Type*} [Fintype X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Λ : Matrix X X ℝ}

theorem pairing_add_left (Λ : Matrix X X ℝ) (g g' f : X → V) :
    pairing Λ (fun x => g x + g' x) f = pairing Λ g f + pairing Λ g' f := by
  simp only [pairing, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem pairing_add_right (Λ : Matrix X X ℝ) (g f f' : X → V) :
    pairing Λ g (fun x => f x + f' x) = pairing Λ g f + pairing Λ g f' := by
  simp only [pairing, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem pairing_smul_left (Λ : Matrix X X ℝ) (c : ℝ) (g f : X → V) :
    pairing Λ (fun x => c • g x) f = c * pairing Λ g f := by
  simp only [pairing, real_inner_smul_left, Finset.mul_sum, mul_left_comm]

theorem pairing_smul_right (Λ : Matrix X X ℝ) (c : ℝ) (g f : X → V) :
    pairing Λ g (fun x => c • f x) = c * pairing Λ g f := by
  simp only [pairing, real_inner_smul_right, Finset.mul_sum, mul_left_comm]

/-- Balance: a constant in the first argument does not contribute. -/
theorem pairing_sub_const_left (h : IsNetwork Λ) (g f : X → V) (c : V) :
    pairing Λ (fun x => g x - c) f = pairing Λ g f := by
  have h0 : pairing Λ (fun _ => c) f = 0 := by
    rw [pairing, Finset.sum_comm]
    simp [← Finset.sum_mul, h.col_sum]
  have h1 := pairing_add_left Λ (fun x => g x - c) (fun _ => c) f
  simp only [sub_add_cancel] at h1
  rw [h1, h0, add_zero]

/-- The rows sum to zero: a constant in the second argument does not contribute. -/
theorem pairing_sub_const_right (h : IsNetwork Λ) (g f : X → V) (c : V) :
    pairing Λ g (fun x => f x - c) = pairing Λ g f := by
  have h0 : pairing Λ g (fun _ => c) = 0 := by
    simp [pairing, ← Finset.sum_mul, h.row_sum]
  have h1 := pairing_add_right Λ g (fun x => f x - c) (fun _ => c)
  simp only [sub_add_cancel] at h1
  rw [h1, h0, add_zero]

end Constants

section Embedding

variable {X : Type*} [Fintype X] {d n : ℕ}
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem pairing_isometry (e : V →ₗᵢ[ℝ] W) (Λ : Matrix X X ℝ) (g f : X → V) :
    pairing Λ (fun x => e (g x)) (fun x => e (f x)) = pairing Λ g f := by
  simp only [pairing, e.inner_map_map]

theorem areaNormSq_isometry (e : V →ₗᵢ[ℝ] W) (f : Terminal d n → V) :
    areaNormSq (fun x => e (f x)) = areaNormSq f := by
  simp only [areaNormSq, e.norm_map]

theorem areaMean_isometry (e : V →ₗᵢ[ℝ] W) (f : Terminal d n → V) :
    areaMean (fun x => e (f x)) = e (areaMean f) := by
  simp only [areaMean, map_smul, map_sum]

/-- Scalar voltages are voltages with one component. -/
theorem exists_scalar_isometry : Nonempty (ℝ →ₗᵢ[ℝ] Volt 1) :=
  ⟨LinearIsometry.toSpanSingleton ℝ (Volt 1)
    (v := EuclideanSpace.single 0 1) (by simp)⟩

end Embedding

end HDHC.N1
