import HDHCPlane.Proofs.Boundary.BoundaryTerms.Three

/-!
# The term `ℓ_1` on one cell

`|∫_{C_n} (1-η)(s̄p·∇v - p·b∇v)| ≤ C Λ² H_n ⟨Z_v⟩_{C_n}`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

/-- The integral of the integrand of `ℓ_1` over one cell; `Cd` is the constant of
`DualCube.Stmt`. -/
theorem abs_integral_cell_one {c : Consts} {Cd D₀ : ℝ}
    (hCd : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood c.γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            Cd * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad))
    (hCd0 : 0 ≤ Cd)
    {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2} {Φ Ψ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (hs : IsHomSample c Λ sbar a Φ Ψ X H) (n : Fin 2 → ℤ) {p : Vec 2} (hp : vecLen p = 1)
    (hD0 : 0 ≤ D₀) {η : Vec 2 → ℝ} (sη : ContDiff ℝ ∞ η) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) (hηg : ∀ x i, |grad η x i| ≤ D₀) (w : H1Function (unitCell n).toSet)
    (hwsol : IsWeakSol (transposeCoeff a).field (unitCell n).toSet w.grad) :
    |∫ x in (unitCell n).toSet,
        (1 - η x) * (vecDot (matVecMul sbar p) (w.grad x) -
          vecDot p (matVecMul ((transposeCoeff a).field x) (w.grad x)))| ≤
      2 * Cd * (1 + 2 * D₀) * Λ ^ 2 * H n *
        pairNorm (transposeCoeff a).field (unitCell n).toSet
          (solPair (transposeCoeff a).field w.grad) := by
  have hΛ1 : 1 ≤ Λ := hs.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hH1 : 1 ≤ H n := hs.one_le_H n
  have hΛH : 1 ≤ Λ * H n := one_le_mul_of_one_le_of_one_le hΛ1 hH1
  have hrle : √(Λ * H n) ≤ Λ * H n := by
    have h1 : 1 ≤ √(Λ * H n) := Real.one_le_sqrt.2 hΛH
    have h2 := Real.mul_self_sqrt (zero_le_one.trans hΛH)
    exact (le_mul_of_one_le_right (zero_le_one.trans h1) h1).trans_eq h2
  have hgood : IsGood c.γ (Λ * H n) (unitCell n) (transposeCoeff a) := (hs.cell_good n).transpose
  have hp1 : vecNormSq p = 1 := by
    have h := congrArg (· ^ 2) hp
    simpa [vecLen, Real.sq_sqrt (vecNormSq_nonneg p)] using h
  have hsp : vecNormSq (matVecMul sbar p) ≤ Λ ^ 2 := by
    have := vecNormSq_matVecMul_le_of_isHomMatrix' hs.isHomMatrix p
    rwa [hp1, mul_one] at this
  let β : BlockVec 2 := (matVecMul sbar p, -p)
  have sψ : ContDiff ℝ ∞ fun x => 1 - η x := contDiff_const.sub sη
  have d := abs_integral_dual_le hCd hCd0 hgood hwsol sψ (N₀ := 1) (N₁ := D₀) hD0
    (fun x _ => by
      rw [abs_le]
      exact ⟨by linarith [hη1 x], by linarith [hη0 x]⟩)
    (fun x _ i => by
      have e : grad (fun x => 1 - η x) x i = -grad η x i := by
        simp only [grad, fderiv_const_sub]
        rfl
      rw [e, abs_neg]
      exact hηg x i) β
  have eF : ∫ x in (unitCell n).toSet, (1 - η x) * (vecDot (matVecMul sbar p) (w.grad x) -
        vecDot p (matVecMul ((transposeCoeff a).field x) (w.grad x))) =
      ∫ x in (unitCell n).toSet,
        (1 - η x) * blockVecDot β (solPair (transposeCoeff a).field w.grad x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [β, blockVecDot, solPair, vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  have hβ2 : pairLen β ≤ 2 * Λ := by
    have e : pairLen β ^ 2 = vecNormSq (matVecMul sbar p) + 1 := by
      rw [pairLen, Real.sq_sqrt (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)), ← hp1]
      simp [β, vecNormSq, vecDot]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_
    change pairLen β ^ 2 ≤ _
    rw [e]
    have h1 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
    have h2 : (2 * Λ) ^ 2 = 4 * Λ ^ 2 := by ring
    linarith
  rw [eF]
  refine d.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 : Cd * √(Λ * H n) * pairLen β * (1 + 2 * D₀) ≤
      Cd * (Λ * H n) * (2 * Λ) * (1 + 2 * D₀) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hrle hCd0) hβ2
      (Real.sqrt_nonneg _) (mul_nonneg hCd0 (zero_le_one.trans hΛH))) (by linarith)
  refine h1.trans (le_of_eq ?_)
  ring

end HDHC.Plane.P12
