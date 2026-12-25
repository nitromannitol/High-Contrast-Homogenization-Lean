module

public import HDHC.Statements.Foundation.ResponseDilation
public import HDHC.Proofs.Foundation.ResponseDilation.Pull

/-!
# Proof of `HDHC.ResponseDilation.Stmt`: `A(Q)` under translation and dilation of space

The competitors on `c + r Q` and on `Q` correspond by `u ↦ r⁻¹ u (c + r ·)` and `F ↦ F (c + r ·)`.
-/

public section

namespace HDHC

theorem ResponseDilation.proof : ResponseDilation.Stmt := by
  intro d a Q c r hr
  have hV : Q.toSet = (fun x => c + r • x) ⁻¹' (Q.affineImage c r).toSet := by
    ext x
    refine forall_congr' fun i => ?_
    change _ ↔ c i + r * Q.center i - r * Q.side / 2 < c i + r * x i ∧
      c i + r * x i < c i + r * Q.center i + r * Q.side / 2
    have h1 : c i + r * Q.center i - r * Q.side / 2 = c i + r * (Q.center i - Q.side / 2) := by
      ring
    have h2 : c i + r * Q.center i + r * Q.side / 2 = c i + r * (Q.center i + Q.side / 2) := by
      ring
    rw [h1, h2, add_lt_add_iff_left, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hr,
      mul_lt_mul_iff_right₀ hr]
  have h : ∀ b : BlockVec d, responseForm (Q.affineImage c r).toSet a b =
      responseForm Q.toSet (fun x => a (c + r • x)) b :=
    F1.responseForm_comp_affine hr hV a
  exact ⟨h, by simp only [responseMatrix, h]⟩

end HDHC
