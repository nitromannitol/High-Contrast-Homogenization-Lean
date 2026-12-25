import HDHCPlane.Proofs.Boundary.InteriorTerm.Layer
import HDHCPlane.Proofs.Boundary.InteriorTerm.Weights
import HDHCPlane.Proofs.Boundary.Splitting.Basic

/-!
# The term `ℓ_2` on one cell

`|∫_{C_n} (integrand of ℓ_2)| ≤ C Λ^m H_n^{1/2} Y_n ⟨Z_v⟩`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.Plane.P12

variable {q : Mat 2} {Λ : ℝ}

/-- One of the four terms: `ψ = κ ∂_j f` with a unit pair `β`. -/
theorem abs_integral_layer_term_le {c : Consts} {Cd D₀ K Y H : ℝ}
    (hCd : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood c.γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            Cd * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad))
    (hCd0 : 0 ≤ Cd) (hD0 : 0 ≤ D₀) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hΛ1 : 1 ≤ Λ)
    {n : Fin 2 → ℤ} {a : CoeffSpace 2} (hgood : IsGood c.γ (Λ * H) (unitCell n) a)
    {w : H1Function (unitCell n).toSet} (hw : IsWeakSol a.field (unitCell n).toSet w.grad)
    {η f : Vec 2 → ℝ} (sη : ContDiff ℝ ∞ η) (sf : ContDiff ℝ ∞ f) (hη0 : ∀ x, 0 ≤ η x)
    (hη1 : ∀ x, η x ≤ 1) (hηg : ∀ x i, |grad η x i| ≤ D₀)
    (h1 : ∀ x ∈ (unitCell n).toSet, ∀ j, |grad f x j| ≤ K * Λ ^ 2 * Y)
    (h2 : ∀ x ∈ (unitCell n).toSet, ∀ k j,
      |grad (fun y => grad f y j) x k| ≤ K * (1 + D₀) * Λ ^ 4 * Y)
    (j : Fin 2) {β : BlockVec 2} (hβ : pairLen β = 1) :
    |∫ x in (unitCell n).toSet,
        η x * grad f x j * blockVecDot β (solPair a.field w.grad x)| ≤
      5 * Cd * K * (1 + D₀) * Λ ^ 5 * (√H * Y) *
          pairNorm a.field (unitCell n).toSet (solPair a.field w.grad) ∧
      IntegrableOn (fun x => η x * grad f x j * blockVecDot β (solPair a.field w.grad x))
        (unitCell n).toSet := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have sj : ContDiff ℝ ∞ fun x => grad f x j := contDiff_grad_apply sf j
  have sψ : ContDiff ℝ ∞ fun x => η x * grad f x j := sη.mul sj
  have hηb : ∀ x, |η x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hη0 x], hη1 x⟩
  set N₀ := K * Λ ^ 2 * Y with hN₀
  set N₂ := K * (1 + D₀) * Λ ^ 4 * Y with hN₂
  have hN00 : 0 ≤ N₀ := by positivity
  have hN20 : 0 ≤ N₂ := by positivity
  have hN02 : (1 + D₀) * N₀ ≤ N₂ := by
    have h := pow_le_pow_right₀ hΛ1 (show 2 ≤ 4 by norm_num)
    have e : (1 + D₀) * N₀ = K * (1 + D₀) * Λ ^ 2 * Y := by rw [hN₀]; ring
    rw [e, hN₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hY
  have d := abs_integral_dual_le hCd hCd0 hgood hw sψ (N₀ := N₀) (N₁ := D₀ * N₀ + N₂)
    (add_nonneg (mul_nonneg hD0 hN00) hN20)
    (fun x hx => by
      rw [abs_mul]
      exact (mul_le_mul (hηb x) (h1 x hx j) (abs_nonneg _) zero_le_one).trans (one_mul _).le)
    (fun x hx i => by
      have e : grad (fun x => η x * grad f x j) x i =
          η x * grad (fun y => grad f y j) x i + grad f x j * grad η x i := by
        have dd := ((sη.differentiable (by simp)) x).hasFDerivAt.mul
          ((sj.differentiable (by simp)) x).hasFDerivAt
        change fderiv ℝ (fun x => η x * grad f x j) x (Pi.single i 1) = _
        rw [show fderiv ℝ (fun x => η x * grad f x j) x = _ from dd.fderiv]
        rfl
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_comm (D₀ * N₀), mul_comm D₀]
      exact add_le_add
        ((mul_le_mul (hηb x) (h2 x hx i j) (abs_nonneg _) zero_le_one).trans (one_mul _).le)
        (mul_le_mul (h1 x hx j) (hηg x i) (abs_nonneg _) hN00)) β
  refine ⟨?_, ?_⟩
  · refine d.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [hβ, mul_one]
    have h3 : N₀ + 2 * (D₀ * N₀ + N₂) ≤ 5 * N₂ := by
      have := mul_nonneg hD0 hN00
      linarith
    have h4 : √(Λ * H) ≤ Λ * √H := by
      rw [Real.sqrt_mul hΛ]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_left hΛ).2 (le_self_pow₀ hΛ1 two_ne_zero)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h4 hCd0) h3
      (add_nonneg hN00 (mul_nonneg zero_le_two (add_nonneg (mul_nonneg hD0 hN00) hN20)))
      (mul_nonneg hCd0 (mul_nonneg hΛ (Real.sqrt_nonneg _)))).trans (le_of_eq ?_)
    rw [hN₂]
    ring
  · have hCb : Bornology.IsBounded (unitCell n).toSet := (unitCell n).isBounded
    have hCm : MeasurableSet (unitCell n).toSet := (unitCell n).measurableSet
    have := isFiniteMeasure_restrict_of_isBounded hCb
    exact (memLp_two_of_continuous hCb hCm sψ.continuous).integrable_mul
      (memLp_blockVecDot_cell a w β)

/-- The integral of the integrand of `ℓ_2` over one cell, from the bounds for `∇f`, `∇²f`. -/
theorem abs_integral_cell_two {c : Consts} {Cd D₀ K Y H : ℝ}
    (hCd : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood c.γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ (ψ : H1Function Q.toSet) (b : BlockVec 2),
          |volumeAverage Q.toSet
              fun x => ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            Cd * √Λ * pairLen b *
              (|volumeAverage Q.toSet ψ.toFun| + Q.side * l2NormVec Q.toSet ψ.grad) *
              pairNorm a.field Q.toSet (solPair a.field w.grad))
    (hCd0 : 0 ≤ Cd) (hD0 : 0 ≤ D₀) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hΛ1 : 1 ≤ Λ)
    {n : Fin 2 → ℤ} {a : CoeffSpace 2} (hgood : IsGood c.γ (Λ * H) (unitCell n) a)
    {w : H1Function (unitCell n).toSet} (hw : IsWeakSol a.field (unitCell n).toSet w.grad)
    {η f₁ f₂ : Vec 2 → ℝ} (sη : ContDiff ℝ ∞ η) (s1 : ContDiff ℝ ∞ f₁)
    (s2 : ContDiff ℝ ∞ f₂) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηg : ∀ x i, |grad η x i| ≤ D₀)
    (h11 : ∀ x ∈ (unitCell n).toSet, ∀ j, |grad f₁ x j| ≤ K * Λ ^ 2 * Y)
    (h12 : ∀ x ∈ (unitCell n).toSet, ∀ k j,
      |grad (fun y => grad f₁ y j) x k| ≤ K * (1 + D₀) * Λ ^ 4 * Y)
    (h21 : ∀ x ∈ (unitCell n).toSet, ∀ j, |grad f₂ x j| ≤ K * Λ ^ 2 * Y)
    (h22 : ∀ x ∈ (unitCell n).toSet, ∀ k j,
      |grad (fun y => grad f₂ y j) x k| ≤ K * (1 + D₀) * Λ ^ 4 * Y) :
    |∫ x in (unitCell n).toSet,
        η x * (vecDot (matVecMul (a.field x) (w.grad x)) (grad f₁ x) -
          vecDot (w.grad x) (matVecMul rot (grad f₂ x)))| ≤
      20 * Cd * K * (1 + D₀) * Λ ^ 5 * (√H * Y) *
        pairNorm a.field (unitCell n).toSet (solPair a.field w.grad) := by
  have len : ∀ j : Fin 2, pairLen ((0, Pi.single j 1) : BlockVec 2) = 1 ∧
      pairLen ((Pi.single j 1, 0) : BlockVec 2) = 1 := by
    intro j
    have h : vecNormSq (Pi.single j 1 : Vec 2) = 1 := by
      fin_cases j <;> simp [vecNormSq, vecDot]
    have h0 : vecNormSq (0 : Vec 2) = 0 := by simp [vecNormSq, vecDot]
    constructor <;> simp [pairLen, h, h0]
  have t := fun (f : Vec 2 → ℝ) (sf : ContDiff ℝ ∞ f) h1 h2 (j : Fin 2) (β : BlockVec 2)
      (hβ : pairLen β = 1) =>
    abs_integral_layer_term_le (f := f) (D₀ := D₀) (K := K) (Y := Y) hCd hCd0 hD0 hK hY
      hΛ1 hgood hw sη sf hη0 hη1 hηg h1 h2 j hβ
  have t1 := t f₁ s1 h11 h12 0 _ (len 0).1
  have t2 := t f₁ s1 h11 h12 1 _ (len 1).1
  have t3 := t f₂ s2 h21 h22 1 _ (len 0).2
  have t4 := t f₂ s2 h21 h22 0 _ (len 1).2
  have dec : ∀ x, η x * (vecDot (matVecMul (a.field x) (w.grad x)) (grad f₁ x) -
        vecDot (w.grad x) (matVecMul rot (grad f₂ x))) =
      (η x * grad f₁ x 0 * blockVecDot (0, Pi.single 0 1) (solPair a.field w.grad x) +
          η x * grad f₁ x 1 * blockVecDot (0, Pi.single 1 1) (solPair a.field w.grad x)) +
        (η x * grad f₂ x 1 * blockVecDot (Pi.single 0 1, 0) (solPair a.field w.grad x) -
          η x * grad f₂ x 0 * blockVecDot (Pi.single 1 1, 0) (solPair a.field w.grad x)) := by
    intro x
    simp [blockVecDot, solPair, vecDot, matVecMul, rot, Fin.sum_univ_two]
    ring
  have j1 := t1.2.add t2.2
  have j2 := t3.2.sub t4.2
  simp only [IntegrableOn, Pi.add_def, Pi.sub_def] at j1 j2
  have eI := integral_congr_ae (μ := volume.restrict (unitCell n).toSet) (ae_of_all _ dec)
  rw [integral_add j1 j2, integral_add t1.2 t2.2, integral_sub t3.2 t4.2] at eI
  rw [eI]
  have h4 : ∀ {a b c d M : ℝ}, |a| ≤ M → |b| ≤ M → |c| ≤ M → |d| ≤ M →
      |a + b + (c - d)| ≤ 4 * M := by
    intro a b c d M ha hb hc hd
    rw [abs_le] at ha hb hc hd ⊢
    exact ⟨by linarith [ha.1, hb.1, hc.1, hd.2], by linarith [ha.2, hb.2, hc.2, hd.1]⟩
  refine (h4 t1.1 t2.1 t3.1 t4.1).trans (le_of_eq ?_)
  ring

end HDHC.Plane.P12
