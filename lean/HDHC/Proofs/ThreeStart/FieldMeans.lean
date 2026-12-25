module

public import HDHC.Statements.ThreeStart.FieldMeans
public import HDHC.Proofs.ThreeStart.FieldMeans.Split
public import HDHC.Proofs.Compact.CellSamples.AdmissibleMass
public import HDHC.Proofs.Closing.Walk

/-!
# Isotropic averages of the two fields, d = 3

Target `FieldMeans.Stmt`.

For every length `l ≥ 1` the means of the fields are the sums of the cell samples up to an error
with the second moment `U 𝒢 / l²` (C5, (7.7)), which is at most `U min(1, U² / l) 𝒢`. The samples
are bounded by `IsotropicSamples`, for both solutions, after the far weight is brought to the cell
`C_0` by a shift of the sample.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace T5

/-- The sum over the cells of a kernel over the ball of radius `l`, shifted by a cell, is a bounded
weight at side `l`. -/
theorem isBoundedWeight_ball {χ : Vec 3 → ℝ} (hχ : IsKernel 2 χ) {l : ℝ} (hl : 1 ≤ l)
    (y : Vec 3) (z₀ : Fin 3 → ℤ) :
    IsBoundedWeight 2 l (fun w => cellKernel χ (l • (1 : Mat 3)) y (w + z₀)) := by
  have hl0 : 0 < l := by linarith
  have hL : (l • (1 : Mat 3)).PosDef := PosDef.one.smul hl0
  have hrad : HasRadiusGE (l • (1 : Mat 3)) 1 := by
    intro w
    have e : vecNormSq ((l • (1 : Mat 3)) *ᵥ w) = l ^ 2 * vecNormSq w := by
      rw [smul_mulVec, one_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hl 2) (vecNormSq_nonneg w)
  obtain ⟨hsupp, habs, -⟩ := K7.ellipsoidWeight_bounds hχ hL hrad y ∅
    (cellKernel χ (l • (1 : Mat 3)) y) fun _ => rfl
  refine ⟨⟨fun i => ⌈y i - (z₀ i : ℝ) - l⌉, fun w hw i => ?_⟩, fun w => ?_⟩
  · obtain ⟨v, hv, h⟩ := hsupp (w + z₀) hw
    have h1 := congrFun h i
    rw [smul_mulVec, one_mulVec] at h1
    simp only [intVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add] at h1
    have h2 : |v i| ≤ 1 := by
      refine abs_le_one_iff_mul_self_le_one.2 (le_trans ?_ hv.le)
      exact Finset.single_le_sum (f := fun k => v k * v k) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have h3 : |l * v i| ≤ l := by
      rw [abs_mul, abs_of_pos hl0]
      exact mul_le_of_le_one_right hl0.le h2
    have h4 := abs_le.1 h3
    have h5 : ⌈y i - (z₀ i : ℝ) - l⌉ ≤ w i := Int.ceil_le.2 (by linarith [h4.1])
    refine ⟨h5, ?_⟩
    have h6 := Int.le_ceil (y i - (z₀ i : ℝ) - l)
    linarith [h4.2]
  · refine (habs (w + z₀)).trans ?_
    have hdet : (l • (1 : Mat 3)).det = l ^ 3 := by
      rw [det_smul, det_one, mul_one, Fintype.card_fin]
    have h : l ^ (-((3 : ℕ) : ℝ)) = (l ^ 3)⁻¹ := by
      rw [Real.rpow_neg hl0.le, Real.rpow_natCast]
    rw [hdet, h]
    exact le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg hl0.le _)) one_le_two

end T5

open T5 in
/-- **T3.3**, the fields. -/
theorem FieldMeans.proof : FieldMeans.Stmt := by
  intro s ρ a hρ ha δ hδ
  obtain ⟨C₁, -, h₁⟩ := WalkEnv.cellSamples_of_limitVoltage LimitVoltage.proof 3 le_rfl s ρ hρ a δ
    ha hδ
  obtain ⟨C₂, h₂⟩ := IsotropicSamples.proof s 2 a 0 one_le_two ha δ hδ
  set M : ℝ := max (max C₁ C₂) 0 with hM
  refine ⟨M + 4, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hMM b u₁ u₂ hu l χ hl hχ y z₀
  have hl0 : 0 < l := by linarith
  have hL : (l • (1 : Mat 3)).PosDef := PosDef.one.smul hl0
  have hsq : ∀ w : Vec 3, vecNormSq ((l • (1 : Mat 3)) *ᵥ w) = l ^ 2 * vecNormSq w := by
    intro w
    rw [smul_mulVec, one_mulVec]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hradl : HasRadiusGE (l • (1 : Mat 3)) l := fun w => (hsq w).ge
  have hrad : HasRadiusGE (l • (1 : Mat 3)) 1 := fun w => by
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hl 2) (vecNormSq_nonneg w)
  set G : ℝ := meanForm T Km b.1 b.2 / √U with hG
  have hG0 : 0 ≤ G := div_nonneg (meanForm_nonneg hMM.posDef _ _) (Real.sqrt_nonneg _)
  have hU0 : 0 < U := by linarith
  set A : ℝ := U * min 1 (U ^ 2 / l) * G with hA
  have hmin0 : 0 ≤ min 1 (U ^ 2 / l) := le_min zero_le_one (by positivity)
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hU0.le hmin0) hG0
  have h2K : 2 ≤ 2 * K := by linarith
  have h2K1 : 1 ≤ 2 * K := by linarith
  have hUl : U ≤ U * l := le_mul_of_one_le_right hU0.le hl
  set B : ℝ := (2 * K) ^ M * (U * l) ^ δ with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by positivity) _)
  -- the error of the cell samples
  have herr : ∫⁻ x, ENNReal.ofReal (E.weight (x z₀) ^ a) *
      sampleError E U ρ b u₁ u₂ χ (l • 1) y x ∂E.law ≤ ENNReal.ofReal (B * A) := by
    have h := h₁ n S E K U hK hU hE hm T Km hMM b u₁ u₂ hu (l • 1) l χ y hL hl hradl hχ z₀
    refine h.trans ?_
    unfold lossFactor
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hU0.le _))]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ ?_ hB0)
    · refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K1 ?_)
        (Real.rpow_le_rpow hU0.le hUl hδ.le) (Real.rpow_nonneg hU0.le _)
        (Real.rpow_nonneg (by linarith) _)
      exact le_trans (le_max_left C₁ C₂) (le_max_left _ 0)
    · have h1 : (l ^ 2)⁻¹ ≤ min 1 (U ^ 2 / l) := by
        refine le_min (inv_le_one_of_one_le₀ (one_le_pow₀ hl)) ?_
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hl0 2) hl0]
        have h2 : 1 * l ≤ l ^ 2 := by nlinarith
        exact h2.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hU))
      rw [hA, div_eq_mul_inv]
      calc U * G * (l ^ 2)⁻¹ ≤ U * G * min 1 (U ^ 2 / l) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hU0.le hG0)
        _ = U * min 1 (U ^ 2 / l) * G := by ring
    · exact div_nonneg (mul_nonneg hU0.le hG0) (sq_nonneg _)
  -- the samples of one solution
  have hθ := isBoundedWeight_ball hχ hl y z₀
  have hone : ∀ (E' : WalkEnv 3 n S), E'.IsEnvironment s K U → E'.HasAdmissibleMass s U →
      ∀ Km', E'.IsMeanMatrix U T Km' → ∀ p u, E'.IsSolution U p u →
      E'.meanEnergy u ≤ ENNReal.ofReal G →
      ∫⁻ x, E'.nearWeight 0 x ^ a * ENNReal.ofReal (E'.momentError U (T + Km') p u
        (fun w => cellKernel χ (l • 1) y (w + z₀)) x) ∂E'.law ≤ ENNReal.ofReal (B * A) := by
    intro E' hE' hm' Km' hM' p u hsol hen
    have h := h₂ n S E' K U hK hU hE' hm' T Km' hM' p u hsol l _ hl hθ
    refine h.trans ((mul_le_mul_right hen _).trans ?_)
    unfold lossFactor
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by positivity) _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by positivity) _)) (mul_nonneg hU0.le hmin0))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hA, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hU0.le hmin0) hG0)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1
      (le_trans (le_max_right C₁ C₂) (le_max_left _ 0))) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨hen₁, hen₂⟩ := meanEnergy_le hU hMM hu
  obtain ⟨hEt, hmt⟩ := EnvironmentTranspose.proof 3 n s S E K U hE
  have hs₁ := hone E hE hm Km hMM _ u₁ hu.forward hen₁
  have hs₂ := hone E.transpose hEt (hmt hm) (-Km) (isMeanMatrix_transpose hMM) _ u₂ hu.adjoint
    hen₂
  have hfin := exists_finset_cellKernel hχ hL hrad y
  refine (fieldMean_le hE hMM hu ρ χ (l • 1) y hfin z₀ ha).trans ?_
  refine (add_le_add (mul_le_mul_right herr 2)
    (mul_le_mul_right (add_le_add hs₁ hs₂) 4)).trans ?_
  have hBA : 0 ≤ B * A := mul_nonneg hB0 hA0
  unfold lossFactor
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_add hBA hBA,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two hBA)
      (mul_nonneg (by norm_num) (add_nonneg hBA hBA)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by positivity) _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h16 : (10 : ℝ) ≤ (2 * K) ^ (4 : ℝ) := by
    have h : (2 : ℝ) ^ (4 : ℕ) ≤ (2 * K) ^ (4 : ℕ) := pow_le_pow_left₀ zero_le_two h2K 4
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by norm_num) h
  have e : (2 * K) ^ (M + 4) * (U * l) ^ δ = (2 * K) ^ (4 : ℝ) * B := by
    rw [hB, Real.rpow_add (by linarith)]
    ring
  rw [e]
  calc 2 * (B * A) + 4 * (B * A + B * A) = 10 * (B * A) := by ring
    _ ≤ (2 * K) ^ (4 : ℝ) * (B * A) := mul_le_mul_of_nonneg_right h16 hBA
    _ = (2 * K) ^ (4 : ℝ) * B * A := by ring

end HDHC
