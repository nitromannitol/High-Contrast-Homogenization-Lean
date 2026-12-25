module

public import HDHC.Statements.Foundation.LengthBound
public import HDHC.Defs.SanityStatements

/-!
# From the bound on `Θ_L` to the bound on `L_σ`

Proof of `LengthBound.Stmt`: round `B / σ` up to a power of three.
-/

public section

open MeasureTheory

namespace HDHC

theorem LengthBound.proof : LengthBound.Stmt := by
  intro d P B hB h σ hσ hσ1
  have hx : 1 ≤ B / σ := by rw [le_div_iff₀ hσ]; linarith
  have hex : ∃ n : ℕ, B / σ ≤ (3 : ℝ) ^ n :=
    (pow_unbounded_of_one_lt (B / σ) (by norm_num : (1 : ℝ) < 3)).imp fun _ h => h.le
  classical
  let m := Nat.find hex
  have hm : B / σ ≤ (3 : ℝ) ^ m := Nat.find_spec hex
  have hm' : (3 : ℝ) ^ m ≤ 3 * B / σ := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero, mul_div_assoc]; linarith
    · have h1 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      have h2 : (3 : ℝ) ^ m = 3 * 3 ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h0]
      push Not at h1
      rw [h2, mul_div_assoc]; linarith
  rw [sampleLength_le_iff]
  refine ⟨m, hm', fun j hj => ?_⟩
  have h1 := h (3 ^ j) (Odd.pow (by decide))
  have h2 : (3 : ℝ) ^ m ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h3 : B / ((3 ^ j : ℕ) : ℝ) ≤ σ := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hσ).1 (hm.trans h2)
    linarith
  linarith

end HDHC
