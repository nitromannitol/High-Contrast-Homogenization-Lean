module

public import HDHC.Proofs.Three.EllipsoidDecay.Weights
public import HDHC.Proofs.Three.EllipsoidDecay.Levels
public import HDHC.Proofs.Walk.IterationLimit.Constant

/-!
# The average weights on the ellipsoids of a level

Helpers for `EllipsoidDecay.Stmt`: the uniform weight on the cells of the ellipsoid of `l A_U` has
its support in a box and `Σ π² ≤ C/(l^d det A_U)`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllDecay

/-- `2^d / |B|`. -/
noncomputable def ballConst (d : ℕ) : ℝ := 2 ^ d / (volume (eucBall d)).toReal

theorem ballConst_nonneg (d : ℕ) : 0 ≤ ballConst d :=
  div_nonneg (pow_nonneg zero_le_two _) ENNReal.toReal_nonneg

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
  {K c κg : ℝ}

/-- The weight of the ellipsoid of `l A_U`, for `l² ≥ d (2K)^{κ_g}`. -/
theorem level_weight (hF : IsLevel V c F) (hK : 1 < K) (hκg : 0 ≤ κg)
    (hlow : ∀ a : Vec d, (2 * K) ^ (-κg) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a))
    (hup : ∀ a : Vec d, vecNormSq (F.A *ᵥ a) ≤ (2 * K) ^ κg * F.U * vecNormSq a)
    {l : ℝ} (hl : 0 < l) (hbig : (2 * K) ^ κg * d ≤ l ^ 2) :
    IsAverageWeight (ellWeight (l • F.A)) ∧
      (∀ z ∉ Finset.Icc (fun _ : Fin d => -⌈l * ((2 * K) ^ κg * √F.U)⌉)
        (fun _ : Fin d => ⌈l * ((2 * K) ^ κg * √F.U)⌉), ellWeight (l • F.A) z = 0) ∧
      ∑ z ∈ Finset.Icc (fun _ : Fin d => -⌈l * ((2 * K) ^ κg * √F.U)⌉)
        (fun _ : Fin d => ⌈l * ((2 * K) ^ κg * √F.U)⌉), ellWeight (l • F.A) z ^ 2 ≤
        ballConst d / (l ^ d * F.A.det) := by
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hRb0 : 0 ≤ l * ((2 * K) ^ κg * √F.U) :=
    mul_nonneg hl.le (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.sqrt_nonneg _))
  have hbox : ∀ w : Vec d, vecNormSq ((l • F.A) *ᵥ w) ≤
      (l * ((2 * K) ^ κg * √F.U)) ^ 2 * vecNormSq w := by
    intro w
    have h1 := up_sq_of_gap hK hκg hU0.le hup w
    have h2 : vecNormSq ((l • F.A) *ᵥ w) = l ^ 2 * vecNormSq (F.A *ᵥ w) := by
      simp only [smul_mulVec, vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, mul_pow l, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hfin : (latticeCells (l • F.A)).Finite := finite_latticeCells hRb0 hbox
  refine ⟨isAverageWeight_ellWeight hfin, fun z hz => ?_,
    (sum_sq_ellWeight_le hfin _).trans ?_⟩
  · by_contra h
    refine hz (Finset.mem_Icc.2 ?_)
    generalize hRb : l * ((2 * K) ^ κg * √F.U) = Rb at hbox hRb0 ⊢
    have h1 : ∀ k, -⌈Rb⌉ ≤ z k ∧ z k ≤ ⌈Rb⌉ := fun k => by
      have h2 := abs_le.1 (abs_le_of_mem hRb0 hbox (mem_of_ellWeight_ne_zero h) k)
      have h3 := Int.le_ceil Rb
      constructor
      · have h4 : ((-⌈Rb⌉ : ℤ) : ℝ) ≤ (z k : ℝ) := by
          push_cast
          linarith [h2.1]
        exact_mod_cast h4
      · have h4 : (z k : ℝ) ≤ ((⌈Rb⌉ : ℤ) : ℝ) := by linarith [h2.2]
        exact_mod_cast h4
    exact ⟨fun k => (h1 k).1, fun k => (h1 k).2⟩
  · have hdetA : 0 < F.A.det := hF.posDef_A.det_pos
    have hld : 0 < l ^ d * F.A.det := mul_pos (pow_pos hl d) hdetA
    have hdet : (l • F.A).det = l ^ d * F.A.det := by
      simp only [det_smul, Fintype.card_fin]
    have hunit : IsUnit (l • F.A).det := by
      rw [hdet]
      exact hld.ne'.isUnit
    have hinv : ∀ u : Vec d, (∀ k, |u k| ≤ 1 / 2) →
        vecNormSq ((l • F.A)⁻¹ *ᵥ u) ≤ 1 / 4 := by
      intro u hu
      have hli : (l • F.A)⁻¹ = l⁻¹ • F.A⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl.ne',
          one_smul, mul_nonsing_inv _ hdetA.ne'.isUnit]
      have h1 : vecNormSq ((l • F.A)⁻¹ *ᵥ u) = l⁻¹ ^ 2 * vecNormSq (F.A⁻¹ *ᵥ u) := by
        rw [hli]
        simp only [smul_mulVec, vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : vecNormSq u ≤ d / 4 := by
        refine (Finset.sum_le_sum (g := fun _ : Fin d => (1 / 4 : ℝ)) fun k _ => ?_).trans_eq
          (show ∑ _k : Fin d, (1 / 4 : ℝ) = d / 4 by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring)
        have := pow_le_pow_left₀ (abs_nonneg _) (hu k) 2
        rw [sq_abs, sq] at this
        exact this.trans_eq (by norm_num)
      have h6 := inv_le_of_gap hF hK hlow u
      rw [h1, inv_pow, inv_mul_le_iff₀ (pow_pos hl 2)]
      have h7 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h2K0.le κg)
      linarith
    have h := volume_le_card hunit hinv hfin
    have h1 : |((1 / 2 : ℝ) • (l • F.A)).det| = (1 / 2) ^ d * (l ^ d * F.A.det) := by
      rw [det_smul, hdet, Fintype.card_fin, abs_of_pos]
      exact mul_pos (pow_pos one_half_pos d) hld
    have hvd0 : 0 < (volume (eucBall d)).toReal :=
      ENNReal.toReal_pos volume_eucBall_pos.ne' volume_eucBall_lt_top.ne
    have h2 : volume (eucBall d) = ENNReal.ofReal (volume (eucBall d)).toReal :=
      (ENNReal.ofReal_toReal volume_eucBall_lt_top.ne).symm
    rw [ballConst]
    generalize (volume (eucBall d)).toReal = vd at h2 hvd0 ⊢
    rw [h1, h2, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg one_half_pos.le _) hld.le),
      ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h
    have h3 : 0 < (1 / 2 : ℝ) ^ d * (l ^ d * F.A.det) * vd :=
      mul_pos (mul_pos (pow_pos one_half_pos d) hld) hvd0
    refine (inv_anti₀ h3 h).trans_eq ?_
    rw [div_pow, one_pow]
    field_simp

end HDHC.EllDecay
