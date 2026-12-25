module

public import HDHC.Statements.Compact.FirstDecay
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Exterior.TrialParts
public import HDHC.Proofs.ThreeStart.Levels

/-!
# Bounds for the matrix and the length of a level

Helpers for `EllipsoidDecay.Stmt`: the bounds (6.22) for `A_U` of a level with a mass, from
`FirstDecay` (which gives solutions) and `MeanComparison`, and the bounds of `S_U` that follow.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllDecay

variable {d n : ℕ}

/-- (6.22) for the levels with a mass: the constant depends on `d` and `𝔰` only. -/
theorem exists_level_gap (hfd : FirstDecay.Stmt) (d : ℕ) (hd : 3 ≤ d) (s : WalkConst) :
    ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ (𝔟 : CompactBase) (c : ℝ) (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      1 < K → IsMassLevel 𝔟 s K c V F m κ₀ → ∀ a : Vec d,
        (2 * K) ^ (-κ) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a) ∧
        vecNormSq (F.A *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set θ₀ : ℝ := ((d : ℝ) + 1) / (d - 2) + 1 with hθ₀
  obtain ⟨ks, hfd⟩ := hfd d (1 / 4) hd (by norm_num)
    (lt_min (by norm_num) (by linarith)) s θ₀ (by rw [hθ₀]; linarith)
  obtain ⟨C₀, δ₁, cw, -, -, hfd⟩ := hfd ks le_rfl
  obtain ⟨c', hcomp⟩ := MeanComparison.proof d s C₀ (by omega)
  refine ⟨|c'|, abs_nonneg _, fun 𝔟 c n S _ _ V K F m κ₀ hK hm a => ?_⟩
  have hK1 : 1 ≤ K := hK.le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hU := hm.level.one_le
  have hU0 : 0 < F.U := by linarith
  set T₀ : ℝ := ((2 * K) ^ ks) ^ (20 : ℝ) * F.U ^ θ₀ with hT₀
  have hT0 : 0 ≤ T₀ := by rw [hT₀]; positivity
  have hD := hfd n S (F.walkEnv V m κ₀) K F.U hK1 hU hm.environment hm.admissible T₀ le_rfl
    (by linarith)
  have hsol : (F.walkEnv V m κ₀).HasSolutions K F.U C₀ := fun E' hE' p => by
    obtain ⟨u, hu⟩ := hD E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  obtain ⟨-, h1, -⟩ := hcomp n S (F.walkEnv V m κ₀) K F.U hK1 hU hm.environment hsol
    F.T F.Km (Level.isMeanMatrix_walkEnv hm.level.isMeanMatrix m κ₀)
  have h6 : (2 * K) ^ c' ≤ (2 * K) ^ |c'| := Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)
  have h7 : (2 * K) ^ (-|c'|) ≤ (2 * K) ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_abs_self _))
  rw [hm.level.vecNormSq_A]
  exact ⟨(mul_le_mul_of_nonneg_right h7 (vecNormSq_nonneg a)).trans (h1 a).1,
    (h1 a).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h6 hU0.le) (vecNormSq_nonneg a))⟩

variable {S : Type} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} {K c κ : ℝ}

/-- `S_U ≤ (2K)^{E + κ} U^{β + e}`. -/
theorem radius_le_of_gap (hF : IsLevel V c F) (hd : 1 ≤ d) (hK : 1 < K) (hκ : 0 ≤ κ)
    (hlow : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a))
    {β e E : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    F.radius β e E K ≤ (2 * K) ^ (E + κ) * F.U ^ (β + e) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have h1 : (2 * K) ^ (-κ) ≤ opNorm F.M := by
    set v : Vec d := Pi.single ⟨0, hd⟩ 1 with hv
    have hne : vecNormSq v = 1 := by
      simp [vecNormSq, vecDot, hv, Pi.single_apply]
    have h2 := (opNorm_le_iff hF.posDef_M.posSemidef (opNorm_nonneg _)).1 le_rfl v
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hne, mul_one] at h2
    have h3 := hlow v
    have h4 : vecNormSq (F.A *ᵥ v) = v ⬝ᵥ F.M *ᵥ v := by
      rw [hF.vecNormSq_A, Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hne, mul_one, h4] at h3
    exact h3.trans h2
  have h6 : opNorm F.M ^ (-e) ≤ (2 * K) ^ κ := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h2K0 _) h1
      (neg_nonpos.2 he0)).trans ?_
    rw [← Real.rpow_mul h2K0.le]
    refine Real.rpow_le_rpow_of_exponent_le h2K ?_
    rw [neg_mul_neg]
    exact mul_le_of_le_one_right hκ he1
  rw [Level.radius, Real.rpow_add h2K0]
  calc (2 * K) ^ E * F.U ^ (β + e) * opNorm F.M ^ (-e)
      ≤ (2 * K) ^ E * F.U ^ (β + e) * (2 * K) ^ κ :=
        mul_le_mul_of_nonneg_left h6
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))
    _ = _ := by ring

omit [MeasurableSpace S] in
/-- `|A_U a|² ≤ R² |a|²` with `R = (2K)^κ √U`. -/
theorem up_sq_of_gap (hK : 1 < K) (hκ : 0 ≤ κ) (hU : 0 ≤ F.U)
    (hup : ∀ a : Vec d, vecNormSq (F.A *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a) (a : Vec d) :
    vecNormSq (F.A *ᵥ a) ≤ ((2 * K) ^ κ * √F.U) ^ 2 * vecNormSq a := by
  have h1 : 1 ≤ (2 * K) ^ κ := Real.one_le_rpow (by linarith) hκ
  refine (hup a).trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg a))
  rw [mul_pow, Real.sq_sqrt hU]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) hU

/-- `|A_U⁻¹ u|² ≤ (2K)^κ |u|²`. -/
theorem inv_le_of_gap (hF : IsLevel V c F) (hK : 1 < K)
    (hlow : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a)) (u : Vec d) :
    vecNormSq (F.A⁻¹ *ᵥ u) ≤ (2 * K) ^ κ * vecNormSq u := by
  have hA : IsUnit F.A.det := (Matrix.isUnit_iff_isUnit_det _).1 hF.posDef_A.isUnit
  have h1 := hlow (F.A⁻¹ *ᵥ u)
  rwa [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec, Real.rpow_neg (by linarith),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at h1

/-- `det A_U ≥ (2K)^{-dκ}`. -/
theorem det_A_ge (hF : IsLevel V c F) (hK : 1 < K) (hκ : 0 ≤ κ)
    (hlow : ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a)) :
    (2 * K) ^ (-(κ * d)) ≤ F.A.det := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hH : F.A.IsHermitian := hF.posDef_A.isHermitian
  have h1 : ∀ i, (2 * K) ^ (-κ) ≤ hH.eigenvalues i := by
    intro i
    set v : Vec d := WithLp.ofLp (hH.eigenvectorBasis i) with hv
    have hv1 : vecNormSq v = 1 := by
      have h := hH.eigenvectorBasis.orthonormal.1 i
      have h' : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h'
      simpa only [vecNormSq, vecDot, ← sq, hv, Real.norm_eq_abs, sq_abs] using h'
    have h2 : F.A *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have h3 := hlow v
    have h4 : vecNormSq (hH.eigenvalues i • v) = hH.eigenvalues i ^ 2 * vecNormSq v := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, h4, hv1, mul_one, mul_one] at h3
    have h5 : ((2 * K) ^ (-κ)) ^ 2 ≤ (2 * K) ^ (-κ) := by
      have h6 : (2 * K) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2K (by linarith)
      have h7 : 0 ≤ (2 * K) ^ (-κ) := Real.rpow_nonneg h2K0.le _
      nlinarith
    exact (sq_le_sq₀ (Real.rpow_nonneg h2K0.le _) (hF.posDef_A.eigenvalues_pos i).le).1
      (h5.trans h3)
  have h2 : F.A.det = ∏ i, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  rw [h2]
  have h3 : ((2 * K) ^ (-κ)) ^ d = (2 * K) ^ (-(κ * d)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, neg_mul]
  rw [← h3]
  calc ((2 * K) ^ (-κ)) ^ d = ∏ _i : Fin d, (2 * K) ^ (-κ) := by simp
    _ ≤ ∏ i, hH.eigenvalues i := Finset.prod_le_prod₀
        (fun _ _ => Real.rpow_nonneg h2K0.le _) fun i _ => h1 i

end HDHC.EllDecay
