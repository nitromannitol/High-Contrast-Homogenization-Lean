module

public import HDHC.Statements.Three.DeterminantRatio
public import HDHC.Statements.Walk.LimitVoltage
import HDHC.Defs.SanityLinear
import HDHC.Proofs.Three.DeterminantRatio.Eigen
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The ratio of the determinants of two levels

Target `DeterminantRatio.Stmt`. The comparison of the matrices along the chain is (6.22); its
solutions come from `LimitVoltage.Stmt`.
-/

public section

open Matrix MeasureTheory

namespace HDHC

open ThreeRatio

/-- AC20b from the limit voltage. -/
theorem DeterminantRatio.proof_of (hlim : LimitVoltage.Stmt) : DeterminantRatio.Stmt := by
  intro d 𝔟 N c hd h2000 hc
  have hP1 : (1 : ℝ) ≤ 𝔟.compare := le_trans (by norm_num) h2000
  have hP0 : (0 : ℝ) ≤ 𝔟.compare := zero_le_one.trans hP1
  obtain ⟨κ, -, hcmp⟩ := exists_level_comparison hlim d 𝔟 c hd hP1 hc
  set Θ : ℝ := (𝔟.compare ^ N) ^ (d - 1) with hΘ
  have hΘ1 : 1 ≤ Θ := one_le_pow₀ (one_le_pow₀ hP1)
  refine ⟨⌈Θ⌉₊, Nat.cast_nonneg _, fun n S _ _ V K _ hK hV F G hF hG => ?_⟩
  have hstep : ∀ F G : Level d n S, IsLevel V c F → IsLevel V c G →
      IsReduction V 𝔟.compare G F → ∀ a : Vec d,
      a ⬝ᵥ (G.M *ᵥ a) ≤ 𝔟.compare * (a ⬝ᵥ (F.M *ᵥ a)) :=
    fun F G hF hG hred a => (((hcmp n S V K hK hV F hF).2 G hG hred).1 a).1
  obtain ⟨hGl, -, hform⟩ := chain_comparison hP0 hstep N F G hF hG
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hMF := posDef_M hF
  have hMG := posDef_M hGl
  have hnF := opNorm_M_pos hd1 hF
  have hdet := det_mul_opNorm_le hMF hMG hd1 hform
  have hsq : ∀ H : Level d n S, H.M.PosDef → H.A.det ^ 2 = H.M.det ∧ 0 ≤ H.A.det := by
    intro H hH
    refine ⟨?_, (psdSqrt_posSemidef H.M).det_nonneg⟩
    have h : H.A * H.A = H.M := psdSqrt_mul_self hH.posSemidef
    rw [sq, ← det_mul, h]
  obtain ⟨hF2, hF0⟩ := hsq F hMF
  obtain ⟨hG2, hG0⟩ := hsq G hMG
  have hFpos : 0 < F.A.det := by
    refine lt_of_le_of_ne hF0 fun h => ?_
    have h' := hMF.det_pos
    rw [← hF2, ← h] at h'
    simp at h'
  have hratio : (G.A.det / F.A.det) ^ 2 ≤ Θ * (opNorm G.M / opNorm F.M) := by
    rw [div_pow, hF2, hG2, ← mul_div_assoc, div_le_div_iff₀ hMF.det_pos hnF]
    exact hdet
  have hΘK : Θ ≤ (2 * K) ^ (⌈Θ⌉₊ : ℝ) := by
    rw [Real.rpow_natCast]
    refine (Nat.le_ceil Θ).trans ?_
    have h1 : ((⌈Θ⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ⌈Θ⌉₊ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := ⌈Θ⌉₊)).le
    exact h1.trans (pow_le_pow_left₀ zero_le_two (by linarith) _)
  calc G.A.det / F.A.det ≤ √(Θ * (opNorm G.M / opNorm F.M)) := Real.le_sqrt_of_sq_le hratio
    _ = √Θ * √(opNorm G.M / opNorm F.M) := Real.sqrt_mul (zero_le_one.trans hΘ1) _
    _ ≤ (2 * K) ^ (⌈Θ⌉₊ : ℝ) * √(opNorm G.M / opNorm F.M) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hΘK) (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (zero_le_one.trans hΘ1)]
      exact le_self_pow₀ hΘ1 two_ne_zero

end HDHC
