module

public import HDHC.Defs.Network.Class
public import HDHC.Proofs.Cell.PatchPairing.Elliptic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The derivative of a gradient against a coefficient matrix

Helpers for `HDHC.DescendantFlux.Stmt`. The derivative of a smooth gradient is symmetric. A
symmetric operator `T` with `|T| ≤ L` gives `|Σ T_{ij} g_j · A g_i| ≤ L Σ g_i · A g_i` for a matrix
`A` with nonnegative form, which need not be symmetric.
-/

@[expose] public section

open Matrix

namespace HDHC.CellB.DescendantFlux

variable {d m : ℕ}

theorem fderiv_gradient_symm {W : Volt m → Volt m} {Φ : Volt m → ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (hΦ : ∀ b, HasGradientAt Φ (W b) b) (b s t : Volt m) :
    inner ℝ (fderiv ℝ W b s) t = inner ℝ (fderiv ℝ W b t) s := by
  let J : Volt m →L[ℝ] Volt m →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w => InnerProductSpace.toDual ℝ (Volt m) w
      map_add' := fun v w => map_add _ v w
      map_smul' := fun c w => by
        ext v
        simp }
  have hx : HasFDerivAt (fun b => J (W b)) (J ∘L fderiv ℝ W b) b :=
    J.hasFDerivAt.comp b (hW.differentiable (by simp) b).hasFDerivAt
  exact second_derivative_symmetric (f := Φ) (fun y => (hΦ y).hasFDerivAt) hx s t

/-- The form of `T` against `A`. -/
theorem abs_sum_form_le {T : Volt m →L[ℝ] Volt m} {L : ℝ} (hT : ‖T‖ ≤ L)
    (hsym : ∀ s t, inner ℝ (T s) t = inner ℝ (T t) s) {A : Mat d}
    (hA : ∀ ξ : Vec d, 0 ≤ vecDot ξ (matVecMul A ξ)) (g : Fin m → Vec d) :
    |∑ i, ∑ j, T (EuclideanSpace.single j 1) i * vecDot (g j) (matVecMul A (g i))| ≤
      L * ∑ i, vecDot (g i) (matVecMul A (g i)) := by
  have hS : (symmPart A).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun ξ => ?_
    · ext i j
      simp only [conjTranspose_apply, symmPart, star_trivial]
      ring
    · have h := hA ξ
      rwa [← C6.vecDot_symmPart] at h
  obtain ⟨n, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 hS
  have hq : ∀ x y : Vec d, vecDot x (matVecMul (symmPart A) y) =
      ∑ k, (x ⬝ᵥ v k) * (y ⬝ᵥ v k) := fun x y => by
    rw [matVecMul_eq_mulVec, vecDot_eq_dotProduct, hv, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vecMulVec_mulVec, star_trivial, dotProduct_comm (v k) y]
    simp [dotProduct_smul, mul_comm]
  -- the symmetric part
  have hij : ∀ i j, T (EuclideanSpace.single j 1) i = T (EuclideanSpace.single i 1) j := by
    intro i j
    simpa [EuclideanSpace.inner_single_right] using
      hsym (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hpol : ∀ x y : Vec d, vecDot x (matVecMul A y) + vecDot y (matVecMul A x) =
      2 * vecDot x (matVecMul (symmPart A) y) := fun x y => by
    have h1 := C6.vecDot_symmPart A (x + y)
    have h2 := C6.vecDot_symmPart A x
    have h3 := C6.vecDot_symmPart A y
    have h4 : vecDot y (matVecMul (symmPart A) x) = vecDot x (matVecMul (symmPart A) y) := by
      rw [hq, hq]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, mulVec_add, dotProduct_add,
      add_dotProduct] at h1 h2 h3 h4 ⊢
    linarith
  set w : Fin n → Volt m := fun k => WithLp.toLp 2 fun i => g i ⬝ᵥ v k with hw
  have hTw : ∀ k, inner ℝ (T (w k)) (w k) =
      ∑ i, ∑ j, T (EuclideanSpace.single j 1) i * ((g j ⬝ᵥ v k) * (g i ⬝ᵥ v k)) := by
    intro k
    have e : w k = ∑ j, (g j ⬝ᵥ v k) • EuclideanSpace.single j (1 : ℝ) := by
      refine PiLp.ext fun i => ?_
      simp [hw, Finset.sum_apply, Pi.single_apply]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : T (w k) i = ∑ j, (g j ⬝ᵥ v k) * T (EuclideanSpace.single j 1) i := by
      conv_lhs => rw [e]
      simp [map_sum, Finset.sum_apply]
    rw [RCLike.inner_apply, conj_trivial, e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (g i ⬝ᵥ v k) * _ = _
    ring
  have e1 : ∑ i, ∑ j, T (EuclideanSpace.single j 1) i * vecDot (g j) (matVecMul A (g i)) =
      ∑ k, inner ℝ (T (w k)) (w k) := by
    have hX : ∑ i, ∑ j, T (EuclideanSpace.single j 1) i * vecDot (g j) (matVecMul A (g i)) =
        ∑ i, ∑ j, T (EuclideanSpace.single j 1) i * vecDot (g i) (matVecMul A (g j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hij]
    have h2 : (∑ i, ∑ j, T (EuclideanSpace.single j 1) i * vecDot (g i) (matVecMul A (g j))) +
        ∑ i, ∑ j, T (EuclideanSpace.single j 1) i * vecDot (g j) (matVecMul A (g i)) =
          2 * ∑ k, inner ℝ (T (w k)) (w k) := by
      calc _ = ∑ i, ∑ j, ∑ k, 2 * (T (EuclideanSpace.single j 1) i *
              ((g j ⬝ᵥ v k) * (g i ⬝ᵥ v k))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_add, hpol, hq, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k, ∑ i, ∑ j, 2 * (T (EuclideanSpace.single j 1) i *
              ((g j ⬝ᵥ v k) * (g i ⬝ᵥ v k))) :=
            (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by simp only [hTw, Finset.mul_sum]
    linarith
  have e3 : ∑ i, vecDot (g i) (matVecMul A (g i)) = ∑ k, ‖w k‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C6.vecDot_symmPart, hq]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [e1, e3, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := mul_le_mul_of_nonneg_right ((T.le_opNorm (w k)).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg (w k))
  exact h.trans_eq (by ring)

end HDHC.CellB.DescendantFlux
