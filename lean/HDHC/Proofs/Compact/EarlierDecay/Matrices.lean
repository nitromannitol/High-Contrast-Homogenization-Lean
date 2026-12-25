module

public import HDHC.Statements.Walk.LimitVoltage
public import HDHC.Defs.Compact.Level
public import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Compact.Closing
import HDHC.Proofs.Compact.MassLevel
import HDHC.Proofs.ThreeStart.Voltage
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The mean matrices of a level

Helpers of the target `EarlierDecay.Stmt`: the bounds of (6.22) for `M_U` of a level, and the lower
bound for `det A_Z` by `‖M_U‖`.
-/

public section

open Matrix MeasureTheory

namespace HDHC.K13

variable {d n : ℕ}

/-- (6.22): the form of `M_U` is between `(2K)^{-κ}` and `(2K)^κ U`, with `κ` depending on the class
only. -/
theorem exists_level_form_bounds (hlim : LimitVoltage.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ)
    (hd : 3 ≤ d) (hc : 1 ≤ c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S,
      IsLevel V c F → ∀ a : Vec d, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (F.M *ᵥ a) ∧
        a ⬝ᵥ (F.M *ᵥ a) ≤ (2 * K) ^ κ * F.U * vecNormSq a := by
  obtain ⟨s, henv⟩ := isMassLevel_of LevelEnvironment.proof d 𝔟 c (by omega) hc
  obtain ⟨c₀, hsol⟩ := startSolutions_of hlim EnvironmentTranspose.proof d s hd
  obtain ⟨cm, hcm⟩ := MeanComparison.proof d s c₀ (by omega)
  refine ⟨max cm 0, le_max_right _ _, fun n S _ _ V K hn hK hV F hF a => ?_⟩
  obtain ⟨m, κ₀, hm⟩ := henv n S V K hn hK hV F hF
  have hS := hsol n S _ K F.U hK.le hF.one_le hm.environment hm.admissible
  have hM : (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km :=
    CompactK1.isMeanMatrix_of_mass (E := F.bareEnv V) hF.isMeanMatrix m κ₀
  obtain ⟨-, h2, -⟩ := hcm n S _ K F.U hK.le hF.one_le hm.environment hS F.T F.Km hM
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hU : 0 ≤ F.U := zero_le_one.trans hF.one_le
  have hform : a ⬝ᵥ (F.M *ᵥ a) = √F.U * (a ⬝ᵥ (F.T *ᵥ a)) := by
    rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hform]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg a)) (h2 a).1,
    (h2 a).2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hU) (vecNormSq_nonneg a))⟩
  · exact Real.rpow_le_rpow_of_exponent_le h2K (neg_le_neg (le_max_left _ _))
  · exact Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)

/-- `|X a|² ≤ ‖X‖² |a|²`. -/
theorem vecNormSq_mulVec_le (X : Mat d) (a : Vec d) :
    vecNormSq (X *ᵥ a) ≤ opNorm X ^ 2 * vecNormSq a := by
  rw [← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) X).le_opNorm (WithLp.toLp 2 a)

open scoped Matrix.Norms.L2Operator in
/-- The norm of a positive definite matrix is one of its eigenvalues, so `‖M‖ l^{d-1} ≤ det M` if
all eigenvalues are at least `l`. -/
theorem opNorm_mul_pow_le_det {M : Mat d} (hM : M.PosSemidef) (hd : 1 ≤ d) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ a : Vec d, l * vecNormSq a ≤ a ⬝ᵥ (M *ᵥ a)) : opNorm M * l ^ (d - 1) ≤ M.det := by
  have hH := hM.1
  set μ := hH.eigenvalues with hμ
  have hlμ : ∀ i, l ≤ μ i := fun i => by
    set v : Vec d := (hH.eigenvectorBasis i).ofLp with hv
    have h1 : vecNormSq v = 1 := by
      rw [← norm_toLp_sq]
      have : WithLp.toLp 2 v = hH.eigenvectorBasis i := rfl
      rw [this, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h2 := h v
    rw [h1, mul_one, hv, hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, ← hv,
      ← CompactK1.vecNormSq_eq_dotProduct', h1, mul_one] at h2
    exact h2
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => hl.trans (hlμ i)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  have hnorm : opNorm M ≤ μ i0 := by
    have h1 : opNorm M = ‖M‖ := rfl
    have h2 : ‖M‖ = ‖diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin d → ℝ)‖ := by
      conv_lhs => rw [hH.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul]
    rw [h1, h2, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (hμ0 i0)).2 fun i => ?_
    change ‖(μ i : ℝ)‖ ≤ μ i0
    rw [Real.norm_of_nonneg (hμ0 i)]
    exact hmax i (Finset.mem_univ i)
  have hdet : M.det = ∏ i, μ i := by
    rw [hH.det_eq_prod_eigenvalues]
    rfl
  rw [hdet, ← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i0)]
  refine mul_le_mul hnorm ?_ (pow_nonneg hl _) (hμ0 i0)
  have hcard : (Finset.univ.erase i0).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hl) fun i _ => hlμ i

theorem det_psdSqrt {M : Mat d} (hM : M.PosSemidef) : (psdSqrt M).det = √M.det := by
  have h1 : (psdSqrt M).det * (psdSqrt M).det = M.det := by
    rw [← det_mul, psdSqrt_mul_self hM]
  rw [← h1, Real.sqrt_mul_self (psdSqrt_posSemidef M).det_nonneg]

/-- If `‖A_N⁻¹ A_M‖ ≤ τ` and the eigenvalues of `N` are at least `l`, then
`‖M‖ l^{d-1} ≤ τ² det N`. -/
theorem opNorm_mul_pow_le_det_of_ratio {M N : Mat d} (hM : M.PosDef) (hN : N.PosDef) (hd : 1 ≤ d)
    {l τ : ℝ} (hl : 0 ≤ l) (h : ∀ a : Vec d, l * vecNormSq a ≤ a ⬝ᵥ (N *ᵥ a))
    (hτ : opNorm ((psdSqrt N)⁻¹ * psdSqrt M) ≤ τ) :
    opNorm M * l ^ (d - 1) ≤ τ ^ 2 * N.det := by
  have hτ0 : 0 ≤ τ := (opNorm_nonneg _).trans hτ
  have h1 : opNorm M ≤ opNorm N * τ ^ 2 := by
    refine (opNorm_le_iff hM.posSemidef (mul_nonneg (opNorm_nonneg _) (sq_nonneg _))).2 fun a => ?_
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, ← CompactK1.vecNormSq_psdSqrt hM.posSemidef]
    set y := ((psdSqrt N)⁻¹ * psdSqrt M) *ᵥ a with hy
    have h2 : psdSqrt M *ᵥ a = psdSqrt N *ᵥ y := by
      rw [hy, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (CompactK1.isUnit_det_psdSqrt hN), Matrix.one_mul]
    rw [h2, CompactK1.vecNormSq_psdSqrt hN.posSemidef]
    have h3 := (opNorm_le_iff hN.posSemidef (opNorm_nonneg _)).1 le_rfl y
    rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec] at h3
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((vecNormSq_mulVec_le _ a).trans ?_) (opNorm_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg _) hτ 2) (vecNormSq_nonneg a)
  refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg hl _)).trans ?_
  rw [mul_comm (opNorm N), mul_assoc]
  exact mul_le_mul_of_nonneg_left (opNorm_mul_pow_le_det hN.posSemidef hd hl h) (sq_nonneg _)

/-- The determinant of the square root at the lower level `Z = U^{1-δ}`, from the form bound at
`Z` and the ratio of the square roots. -/
theorem det_psdSqrt_lower {d : ℕ} (hd : 1 ≤ d) {M N : Mat d} (hM : M.PosDef) (hN : N.PosDef)
    {K U δ κ C : ℝ} (hK : 1 ≤ K) (hU : 0 < U)
    (hlow : ∀ a, (2 * K) ^ (-κ) * vecNormSq a ≤ a ⬝ᵥ (N *ᵥ a))
    (hτ : opNorm ((psdSqrt N)⁻¹ * psdSqrt M) ≤ (2 * K) ^ C * √(U / U ^ (1 - δ))) :
    (2 * K) ^ (-(C + κ * ((d - 1 : ℕ) : ℝ) / 2)) * U ^ (-(δ / 2)) * √(opNorm M) ≤
      (psdSqrt N).det := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  obtain ⟨cD, hcD⟩ : ∃ cD, cD = C + κ * ((d - 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  rw [← hcD]
  have h1 := opNorm_mul_pow_le_det_of_ratio hM hN hd (l := (2 * K) ^ (-κ))
    (τ := (2 * K) ^ C * √(U / U ^ (1 - δ))) (by positivity) hlow hτ
  have hUW : U / U ^ (1 - δ) = U ^ δ := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hU, add_sub_cancel, Real.rpow_one]
  rw [hUW] at h1
  have e1 : ((2 * K) ^ (-cD) * U ^ (-(δ / 2))) ^ 2 * ((2 * K) ^ C * √(U ^ δ)) ^ 2 =
      ((2 * K) ^ (-κ)) ^ (d - 1) := by
    rw [← mul_pow]
    have e2 : (2 * K) ^ (-cD) * U ^ (-(δ / 2)) * ((2 * K) ^ C * √(U ^ δ)) =
        (2 * K) ^ (-cD + C) := by
      have e3 : √(U ^ δ) = U ^ (δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU.le, mul_one_div]
      have e4 : U ^ (-(δ / 2)) * U ^ (δ / 2) = 1 := by
        rw [← Real.rpow_add hU, neg_add_cancel, Real.rpow_zero]
      rw [e3, Real.rpow_add h2K0]
      linear_combination ((2 * K) ^ (-cD) * (2 * K) ^ C) * e4
    rw [e2, ← Real.rpow_two, ← Real.rpow_mul h2K0.le, ← Real.rpow_natCast ((2 * K) ^ (-κ)),
      ← Real.rpow_mul h2K0.le]
    congr 1
    rw [hcD]
    ring
  have h2 : ((2 * K) ^ (-cD) * U ^ (-(δ / 2))) ^ 2 * opNorm M ≤ N.det := by
    obtain ⟨P, hP⟩ : ∃ P, P = ((2 * K) ^ C * √(U ^ δ)) ^ 2 := ⟨_, rfl⟩
    have hP0 : 0 < P := by
      rw [hP]
      positivity
    rw [← hP] at h1 e1
    refine le_of_mul_le_mul_right ?_ hP0
    calc ((2 * K) ^ (-cD) * U ^ (-(δ / 2))) ^ 2 * opNorm M * P
        = opNorm M * ((2 * K) ^ (-κ)) ^ (d - 1) := by rw [← e1]; ring
      _ ≤ P * N.det := h1
      _ = N.det * P := mul_comm _ _
  rw [det_psdSqrt hN.posSemidef]
  refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt h2)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end HDHC.K13
