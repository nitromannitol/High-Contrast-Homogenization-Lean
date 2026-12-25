module

public import HDHC.Proofs.Compact.SampleVarianceSplit
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Proofs.Walk.Closing
public import HDHC.Statements.Compact.LevelDecay
public import HDHC.Defs.SanityField

/-!
# The matrices of a level

For `LowerLevelMeans` and `LowerLevelFields` (node C18): the bounds (6.22) for `A_Z`, `K_Z` and the
price of a level `Z`, from `MeanComparison` and a solution for every slope, which `LevelDecay`
gives.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK12

variable {d : ℕ}

theorem vecNormSq_levelA {n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ}
    {W : Level d n S} (hW : IsLevel V c W) (a : Vec d) :
    vecNormSq (W.A *ᵥ a) = √W.U * a ⬝ᵥ W.T *ᵥ a := by
  have e1 : √W.U * a ⬝ᵥ W.T *ᵥ a = a ⬝ᵥ W.M *ᵥ a := by
    rw [Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e1, ← levelA_mul_self hW, ← mulVec_mulVec, dotProduct_mulVec a W.A,
    ← mulVec_transpose, transpose_levelA]
  rfl

/-- `|a|² ≤ C |A a|² ≤ C² Z |a|²`, `|K a| ≤ C |A a|`, `|A⁻¹ K a| ≤ C |a|` and the loads of price
`g` have square at most `C Z g`. -/
theorem exists_level_bounds (hdec : LevelDecay.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ)
    (hd : 3 ≤ d) (hc : 1 ≤ c) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ W : Level d n S, IsLevel V c W →
        (∀ a, vecNormSq a ≤ (2 * K) ^ C * vecNormSq (W.A *ᵥ a)) ∧
        (∀ a, vecNormSq (W.A *ᵥ a) ≤ (2 * K) ^ C * W.U * vecNormSq a) ∧
        (∀ a, vecNormSq (W.Km *ᵥ a) ≤ (2 * K) ^ C * vecNormSq (W.A *ᵥ a)) ∧
        (∀ a, vecNormSq (W.A⁻¹ *ᵥ (W.Km *ᵥ a)) ≤ (2 * K) ^ C * vecNormSq a) ∧
        ∀ b : BlockVec d, vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ C * W.U * W.form b := by
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, -, -, -, h⟩ := hdec d 𝔟 c (1 / 4) 5 hd hc (by norm_num)
    (lt_min (by norm_num) (by linarith)) (by
      rw [div_lt_iff₀ (by linarith)]
      linarith)
  obtain ⟨c', hcomp⟩ := MeanComparison.proof d s C₀ hd1
  refine ⟨|c'|, abs_nonneg _, fun n S _ _ V K hn hK hV W hW => ?_⟩
  obtain ⟨m, κ₀, hm, hD⟩ := h n S V K hn hK hV W hW
  have hU0 : 0 < W.U := lt_of_lt_of_le one_pos hW.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hsol : (W.walkEnv V m κ₀).HasSolutions K W.U C₀ := fun E' hE' p => by
    obtain ⟨u, hu⟩ := hD E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  obtain ⟨h1, h2, -⟩ := hcomp n S (W.walkEnv V m κ₀) K W.U hK.le hW.one_le hm.environment hsol
    W.T W.Km (Level.isMeanMatrix_walkEnv hW.isMeanMatrix m κ₀)
  have hle : (2 * K) ^ c' ≤ (2 * K) ^ |c'| := Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)
  have hpos : 0 < (2 * K) ^ c' := Real.rpow_pos_of_pos h2K0 _
  have hA1 : ∀ a, vecNormSq a ≤ (2 * K) ^ c' * vecNormSq (W.A *ᵥ a) := by
    intro a
    have h := (h2 a).1
    rw [← vecNormSq_levelA hW, Real.rpow_neg h2K0.le, inv_mul_le_iff₀ hpos] at h
    exact h
  have hK1 : ∀ a, vecNormSq (W.Km *ᵥ a) ≤ (2 * K) ^ c' * vecNormSq (W.A *ᵥ a) := by
    intro a
    rw [vecNormSq_levelA hW]
    exact (h2 a).2.2
  have hbd : ∀ {x y : ℝ}, 0 ≤ y → x ≤ (2 * K) ^ c' * y → x ≤ (2 * K) ^ |c'| * y :=
    fun hy h => h.trans (mul_le_mul_of_nonneg_right hle hy)
  refine ⟨fun a => hbd (vecNormSq_nonneg _) (hA1 a), fun a => ?_,
    fun a => hbd (vecNormSq_nonneg _) (hK1 a), fun a => ?_, fun b => ?_⟩
  · rw [vecNormSq_levelA hW]
    refine (h2 a).2.1.trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _))
    exact mul_le_mul_of_nonneg_right hle hU0.le
  · refine hbd (vecNormSq_nonneg _) ?_
    set w : Vec d := W.A⁻¹ *ᵥ (W.Km *ᵥ a) with hw
    have hA := posDef_levelA hW
    have hAw : W.A *ᵥ (W.A⁻¹ *ᵥ w) = w := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
    have e : vecNormSq w = -vecDot (W.Km *ᵥ (W.A⁻¹ *ᵥ w)) a := by
      have e1 : vecNormSq w = w ⬝ᵥ (W.A⁻¹ *ᵥ (W.Km *ᵥ a)) := by rw [← hw]; rfl
      rw [e1, dotProduct_mulVec, ← mulVec_transpose, transpose_levelA_inv, dotProduct_mulVec,
        ← mulVec_transpose, hW.isMeanMatrix.skew, neg_mulVec, neg_dotProduct]
      rfl
    have h3 := hK1 (W.A⁻¹ *ᵥ w)
    rw [hAw] at h3
    have h4 := vecDot_sq_le (W.Km *ᵥ (W.A⁻¹ *ᵥ w)) a
    have h5 : vecNormSq w ^ 2 = vecDot (W.Km *ᵥ (W.A⁻¹ *ᵥ w)) a ^ 2 := by
      rw [e, neg_sq]
    have h6 : vecNormSq w * vecNormSq w ≤ (2 * K) ^ c' * vecNormSq a * vecNormSq w := by
      rw [← sq, h5]
      refine h4.trans ((mul_le_mul_of_nonneg_right h3 (vecNormSq_nonneg _)).trans_eq ?_)
      ring
    rcases (vecNormSq_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hpos.le (vecNormSq_nonneg _)
    · exact le_of_mul_le_mul_right h6 h0
  · have h := (h1 b.1 b.2).1
    have hform : meanForm W.T W.Km b.1 b.2 / √W.U = W.form b := rfl
    rw [hform, Real.rpow_neg h2K0.le, div_le_iff₀ hU0, inv_mul_le_iff₀ hpos] at h
    have hf : 0 ≤ W.form b * W.U := by
      have h0 := add_nonneg (vecNormSq_nonneg b.1) (vecNormSq_nonneg b.2)
      nlinarith
    calc vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ c' * (W.form b * W.U) := h
      _ ≤ (2 * K) ^ |c'| * (W.form b * W.U) := mul_le_mul_of_nonneg_right hle hf
      _ = (2 * K) ^ |c'| * W.U * W.form b := by ring

end HDHC.CompactK12
