module

public import HDHC.Bridge.Descendants
public import HDHC.Proofs.Foundation.CellWeightOrigin.RelNorm
public import HDHC.Statements.Foundation.CellWeightOrigin

/-!
# `HDHC.CellWeightOrigin.Stmt`: the weight of the cell at the origin

Take the least `m ≥ 0` with `3^m ≥ max(1, 𝓢)` in (P3): the descendants of `C_0` are descendants of
`Q_{3^m}`.
-/

public section

open MeasureTheory

namespace HDHC

namespace F2

variable {d : ℕ}

/-- `Q_1` is a descendant of `Q_{3^m}`. -/
private theorem descendant_unitCell (m : ℕ) :
    IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ (m : ℤ))) (unitCell 0) := by
  have h : ∀ k : ℕ, IsTriadicDescendant (centeredCube d ((3 : ℝ) ^ (m : ℤ)))
      (centeredCube d ((3 : ℝ) ^ ((m : ℤ) - k))) := by
    intro k
    induction k with
    | zero => simpa using IsTriadicDescendant.refl
    | succ k ih =>
      convert ih.third (fun _ => 1) using 1
      ext i
      · simp [centeredCube, Cube.third]
      · simp only [centeredCube, Cube.third]
        rw [Nat.cast_succ, ← sub_sub, zpow_sub_one₀ three_ne_zero, div_eq_mul_inv]
  convert h m using 1
  ext i <;> simp [unitCell, centeredCube, intVec]

private theorem descendant_trans {Q R T : Cube d} (h : IsTriadicDescendant Q R)
    (h' : IsTriadicDescendant R T) : IsTriadicDescendant Q T := by
  induction h' with
  | refl => exact h
  | third _ e ih => exact ih.third e

/-- The least power of three above `s ≥ 1` is at most `3 s`. -/
private theorem exists_three_pow {s : ℝ} (hs : 1 ≤ s) :
    ∃ m : ℕ, s ≤ (3 : ℝ) ^ m ∧ (3 : ℝ) ^ m ≤ 3 * s := by
  classical
  have hex : ∃ n : ℕ, s ≤ (3 : ℝ) ^ n :=
    (pow_unbounded_of_one_lt s (by norm_num : (1 : ℝ) < 3)).imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, pow_zero]
    linarith
  · have h1 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    have h2 : (3 : ℝ) ^ Nat.find hex = 3 * 3 ^ (Nat.find hex - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h0]
    push Not at h1
    rw [h2]
    linarith

end F2

theorem CellWeightOrigin.proof : CellWeightOrigin.Stmt := by
  intro d _ P E₀ γ K Ψ S hC
  filter_upwards [hC.bound] with a ha
  set s := max 1 (S a)
  have hs : 1 ≤ s := le_max_left _ _
  obtain ⟨m, hm, hm'⟩ := F2.exists_three_pow hs
  refine max_le ?_ (iSup₂_le fun Q' h => ENNReal.ofReal_le_ofReal ?_)
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hC.γ_nonneg)
  have hr : 0 < Q'.side := h.side_pos (by simp [unitCell])
  have hb := ha m (by rw [zpow_natCast]; exact (le_max_right _ _).trans hm) Q'
    (F2.descendant_trans (F2.descendant_unitCell m) h)
  have h3 : blockRelNorm (responseMatrix Q'.toSet a.field) E₀ ≤ (3 ^ m / Q'.side) ^ γ := by
    refine F2.blockRelNorm_le_of_blockForm_le (isSymmetricBlockMat_responseMatrix a Q' hr)
      (fun b => ?_) hC.E₀_isSymm hC.E₀_posDef (by positivity) fun b => ?_
    · by_cases hb : b = 0
      · subst hb
        simp [blockForm, blockVecDot, vecDot]
      · exact (blockPosDef_responseMatrix a Q' hr b hb).le
    · refine (hb b).trans (le_of_eq ?_)
      rw [zpow_natCast]
      simp only [blockForm, blockVecDot, blockMatVecMul, blockScale, vecDot_eq_dotProduct,
        matVecMul_eq_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
  calc _ ≤ Q'.side ^ γ * (3 ^ m / Q'.side) ^ γ :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hr.le _)
    _ = ((3 : ℝ) ^ m) ^ γ := by
        rw [← Real.mul_rpow hr.le (by positivity), mul_div_cancel₀ _ hr.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hm' hC.γ_nonneg

end HDHC
