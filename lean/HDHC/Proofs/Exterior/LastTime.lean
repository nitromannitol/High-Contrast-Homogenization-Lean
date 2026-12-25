module

public import HDHC.Statements.Exterior.LastTime

/-!
# The time at the last lengths

Target `LastTime.Stmt`:

The constant is `C = 10¹¹ (max E 0 + 1)`. Then `(2K)^E ≤ U^(10⁻¹¹)` and `4 ≤ U^(10⁻¹⁰)`, and all
claims are comparisons of exponents of `U`.
-/

public section

namespace HDHC

theorem LastTime.proof : LastTime.Stmt := by
  intro d 𝔟 E₀ _ _ c E _ _
  set E' : ℝ := max E 0 with hE'
  have hE'0 : 0 ≤ E' := le_max_right _ _
  refine ⟨100000000000 * (E' + 1), by positivity, ?_⟩
  intro n S _ _ V K _ hK _ F hF hU hM r T₀ τ
  set U := F.U with hUdef
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU1 : 1 ≤ U := hF.one_le
  have hU0 : 0 < U := by linarith
  -- `(2K)^E ≤ U^(10⁻¹¹)`
  have hpow : ∀ a b : ℝ, 0 ≤ b → a ≤ 100000000000 * (E' + 1) * b → (2 * K) ^ a ≤ U ^ b := by
    intro a b hb hab
    calc (2 * K) ^ a ≤ (2 * K) ^ ((100000000000 * (E' + 1)) * b) :=
          Real.rpow_le_rpow_of_exponent_le h2K hab
      _ = ((2 * K) ^ (100000000000 * (E' + 1))) ^ b := by rw [Real.rpow_mul h2K0.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hU hb
  have hKE : (2 * K) ^ E ≤ U ^ (1 / 10 ^ 11 : ℝ) := by
    refine hpow _ _ (by norm_num) ?_
    have : E ≤ E' := le_max_left _ _
    linarith
  have h4 : (4 : ℝ) ≤ U ^ (1 / 10 ^ 10 : ℝ) := by
    calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ ≤ (2 * K) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      _ ≤ _ := hpow _ _ (by norm_num) (by linarith)
  have hmono : ∀ {x y : ℝ}, x ≤ y → U ^ x ≤ U ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le hU1 h
  -- the radius
  have hM0 : 0 ≤ opNorm F.M := le_trans (Real.rpow_nonneg hU0.le _) hM.le
  have hr0 : 0 ≤ r := by
    simp only [r, Level.radius]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))
      (Real.rpow_nonneg hM0 _)
  set ρ : ℝ := 1 / 10 ^ 11 + Exterior.bet + Exterior.the / 4 with hρ
  have hr : r ≤ U ^ ρ := by
    simp only [r, Level.radius]
    have h1 : opNorm F.M ^ (-(1 / 4) : ℝ) ≤ (U ^ (1 - Exterior.the)) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hU0 _) hM.le (by norm_num)
    calc (2 * K) ^ E * U ^ (Exterior.bet + 1 / 4) * opNorm F.M ^ (-(1 / 4) : ℝ)
        ≤ U ^ (1 / 10 ^ 11 : ℝ) * U ^ (Exterior.bet + 1 / 4) *
          (U ^ (1 - Exterior.the)) ^ (-(1 / 4) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKE (Real.rpow_nonneg hU0.le _)) h1
            (Real.rpow_nonneg hM0 _)
            (mul_nonneg (Real.rpow_nonneg hU0.le _) (Real.rpow_nonneg hU0.le _))
      _ = _ := by
          rw [← Real.rpow_mul hU0.le, ← Real.rpow_add hU0, ← Real.rpow_add hU0]
          congr 1
          rw [hρ]
          ring
  have hr2 : r ^ 2 ≤ U ^ (2 * ρ) := by
    calc r ^ 2 ≤ (U ^ ρ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
          congr 1
          push_cast
          ring
  have hUr : U * r ^ 2 ≤ U ^ (1 + 2 * ρ) := by
    rw [Real.rpow_add hU0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hr2 hU0.le
  have hT : T₀ ≤ U ^ (1 + 2 * ρ + -(Exterior.eps / 30)) := by
    simp only [T₀]
    rw [Real.rpow_add hU0 _ (-(Exterior.eps / 30))]
    exact mul_le_mul_of_nonneg_right hUr (Real.rpow_nonneg hU0.le _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc r * U ^ (Exterior.sig / 2) ≤ U ^ ρ * U ^ (Exterior.sig / 2) :=
          mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hU0.le _)
      _ = U ^ (ρ + Exterior.sig / 2) := by rw [← Real.rpow_add hU0]
      _ ≤ _ := hmono (by
          norm_num [hρ, Exterior.bet, Exterior.the, Exterior.eps, Exterior.sig])
  · exact hT.trans (hmono (by
      norm_num [hρ, Exterior.bet, Exterior.the, Exterior.eps, Exterior.alp]))
  · exact hUr.trans (hmono (by
      norm_num [hρ, Exterior.bet, Exterior.the, Exterior.eps, Exterior.alp]))
  · calc U * (2 * U ^ (1 / 2 + Exterior.sig)) ^ 2
        = 4 * (U ^ (1 : ℝ) * (U ^ (1 / 2 + Exterior.sig)) ^ (2 : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_two]
          ring
      _ = 4 * U ^ (1 + (1 / 2 + Exterior.sig) * 2) := by
          rw [← Real.rpow_mul hU0.le, ← Real.rpow_add hU0]
      _ ≤ U ^ (1 / 10 ^ 10 : ℝ) * U ^ (1 + (1 / 2 + Exterior.sig) * 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hU0.le _)
      _ = U ^ (1 / 10 ^ 10 + (1 + (1 / 2 + Exterior.sig) * 2)) := by rw [← Real.rpow_add hU0]
      _ ≤ _ := hmono (by norm_num [Exterior.sig, Exterior.alp])
  · have hτ : 0 < τ := Real.rpow_pos_of_pos hU0 _
    rw [show U ^ (-(Exterior.alp / 3)) = √((U ^ (-(Exterior.alp / 3))) ^ 2) from
      (Real.sqrt_sq (Real.rpow_nonneg hU0.le _)).symm]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hτ]
    calc T₀ ≤ _ := hT
      _ ≤ U ^ (-(Exterior.alp / 3) * 2 + (2 + Exterior.alp)) := hmono (by
          norm_num [hρ, Exterior.bet, Exterior.the, Exterior.eps, Exterior.alp])
      _ = _ := by rw [Real.rpow_add hU0, Real.rpow_mul hU0.le, Real.rpow_two]

end HDHC
