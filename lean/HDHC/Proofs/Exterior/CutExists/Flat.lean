module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Defs.Network.Sanity
import HDHC.Proofs.CellFour.LevelOneCompanion
import HDHC.Proofs.Network.PriceDuality
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The flat cell map is regular at every level

Helper of the target `CutExists.Stmt`, where the conductor in the gaps is `D_0 y = ω (y - ȳ) / √U`.

`D_0` is `(√U)⁻¹` times the mean field map, which is in the class at every scale. So it is the
companion network of (5.3) for the two maps `(√U)⁻¹` and `1` times the mean field map, and its
regularity is part of `LevelOneCompanion`.
-/

public section

open Matrix

namespace HDHC.ExtG

variable {d n : ℕ}

theorem meanFieldMap_transpose : (meanFieldMap d n)ᵀ = meanFieldMap d n := by
  ext x y
  simp [meanFieldMap, eq_comm]

theorem flatMap_eq (U : ℝ) : flatMap d n U = (√U)⁻¹ • meanFieldMap d n := by
  ext a b
  simp only [flatMap, meanFieldMap, Matrix.smul_apply, smul_eq_mul]
  ring

theorem flatMap_transpose (U : ℝ) : (flatMap d n U)ᵀ = flatMap d n U := by
  rw [flatMap_eq, transpose_smul, meanFieldMap_transpose]

/-- The diagonal entries of the flat map are at most the area of a terminal. -/
theorem flatMap_diag_le {U : ℝ} (hU : 1 ≤ U) (a : Terminal d n) :
    flatMap d n U a a ≤ contactArea d n := by
  have hω := contactArea_pos d n
  have hs0 : (0 : ℝ) ≤ (√U)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hs1 : (√U)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hU)
  have h0 : (0 : ℝ) ≤ contactArea d n / (2 * d) := div_nonneg hω.le (by positivity)
  have h1 : contactArea d n * (1 - contactArea d n / (2 * d)) ≤ contactArea d n :=
    mul_le_of_le_one_right hω.le (by linarith only [h0])
  calc flatMap d n U a a
      = (√U)⁻¹ * (contactArea d n * (1 - contactArea d n / (2 * d))) := by
        simp only [flatMap, ite_true]
    _ ≤ (√U)⁻¹ * contactArea d n := mul_le_mul_of_nonneg_left h1 hs0
    _ ≤ contactArea d n := mul_le_of_le_one_left hω.le hs1

theorem isIrreducible_meanFieldMap (hd : 1 ≤ d) : IsIrreducible (meanFieldMap d n) := by
  intro f hf x y
  rw [energy_meanFieldMap hd] at hf
  have h : ∀ z, f z = areaMean f := fun z => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg ‖f w - areaMean f‖))).1 hf z
      (Finset.mem_univ _)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (contactArea_pos d n).ne'
    · exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))
  rw [h x, h y]

/-- The inequality of Cauchy and Schwarz for the mean field map. -/
theorem abs_pairing_meanFieldMap_le (hd : 1 ≤ d) (g f : Terminal d n → ℝ) :
    |pairing (meanFieldMap d n) g f| ≤
      √(energy (meanFieldMap d n) g * energy (meanFieldMap d n) f) := by
  have hn := isNetwork_meanFieldMap (n := n) hd
  have hsym : pairing (meanFieldMap d n) f g = pairing (meanFieldMap d n) g f := by
    rw [← pairing_transpose, meanFieldMap_transpose]
  have hexp : ∀ t : ℝ, energy (meanFieldMap d n) (g + t • f) =
      energy (meanFieldMap d n) f * (t * t) + 2 * pairing (meanFieldMap d n) g f * t +
        energy (meanFieldMap d n) g := by
    intro t
    have e1 : pairing (meanFieldMap d n) g f = g ⬝ᵥ (meanFieldMap d n *ᵥ f) :=
      pairing_eq_dotProduct _ _ _
    have e2 : g ⬝ᵥ (meanFieldMap d n *ᵥ f) = f ⬝ᵥ (meanFieldMap d n *ᵥ g) := by
      rw [← e1, ← pairing_eq_dotProduct, hsym]
    simp only [energy, pairing_eq_dotProduct, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← e2]
    ring
  have h := discrim_le_zero (a := energy (meanFieldMap d n) f)
    (b := 2 * pairing (meanFieldMap d n) g f) (c := energy (meanFieldMap d n) g)
    fun t => by
      rw [← hexp]
      exact hn.energy_nonneg _
  unfold discrim at h
  refine Real.abs_le_sqrt ?_
  nlinarith only [h]

/-- The comparison (4.3) of the mean field map with `(√U)⁻¹` times itself. -/
theorem isCompared_meanFieldMap (hd : 1 ≤ d) {κ U : ℝ} (hκ : 2 ≤ κ) (hU : 1 ≤ U) :
    IsCompared κ 1 U (meanFieldMap d n) ((√U)⁻¹ • meanFieldMap d n) := by
  have hr1 : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hr0 : 0 < √U := zero_lt_one.trans_le hr1
  have hs1 : (√U)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hκ1 : (1 : ℝ) ≤ κ := by linarith only [hκ]
  have hκr : (1 : ℝ) ≤ κ * √U := one_le_mul_of_one_le_of_one_le hκ1 hr1
  have hn := isNetwork_meanFieldMap (n := n) hd
  have hi := isIrreducible_meanFieldMap (n := n) hd
  have hE : ∀ f : Terminal d n → ℝ, 0 ≤ energy (meanFieldMap d n) f := fun f => hn.energy_nonneg f
  have hdiv : U / 1 = U := div_one U
  refine ⟨fun f => ?_, fun z f => ?_, fun f h hh => ?_⟩
  · rw [hdiv, energy_smul]
    have h1 : κ * √U * ((√U)⁻¹ * energy (meanFieldMap d n) f) =
        κ * energy (meanFieldMap d n) f := by field_simp
    rw [h1]
    exact ⟨le_mul_of_one_le_left (hE f) hκ1,
      (mul_le_of_le_one_left (hE f) hs1).trans (le_mul_of_one_le_left (hE f) hκr)⟩
  · rw [hdiv, pairing_smul, energy_smul]
    have hsym : pairing (meanFieldMap d n) f z = pairing (meanFieldMap d n) z f := by
      rw [← pairing_transpose, meanFieldMap_transpose]
    rw [hsym]
    set P := pairing (meanFieldMap d n) z f with hP
    set Q := √(energy (meanFieldMap d n) z * energy (meanFieldMap d n) f) with hQ
    have hPQ : |P| ≤ Q := abs_pairing_meanFieldMap_le hd z f
    have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
    have h1 : κ * √(√U) * √((√U)⁻¹ * energy (meanFieldMap d n) z *
        energy (meanFieldMap d n) f) = κ * Q := by
      rw [mul_assoc (√U)⁻¹, Real.sqrt_mul (inv_nonneg.2 hr0.le), ← hQ, Real.sqrt_inv]
      have h2 : √(√U) ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
      field_simp
    rw [h1]
    calc |P + (√U)⁻¹ * P| ≤ |P| + |(√U)⁻¹ * P| := abs_add_le _ _
      _ ≤ Q + Q := by
          refine add_le_add hPQ ?_
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hr0.le)]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hPQ
      _ ≤ κ * Q := by
          rw [← two_mul]
          exact mul_le_mul_of_nonneg_right hκ hQ0
  · rw [hdiv]
    set M := meanFieldMap d n with hM
    set E := energy M f with hEf
    set D := dualEnergy M h with hD
    have hsym : ∀ Λ : CellMap d n, Λᵀ = Λ → ∀ a b : Terminal d n → ℝ,
        price Λ a b = energy Λ a + dualEnergy Λ b := fun Λ hΛ a b => by
      rw [price, antiPart, hΛ, sub_self, smul_zero, zero_mulVec, sub_zero]
    have h0 : energy M (0 : Terminal d n → ℝ) = 0 := by
      simp [energy, pairing]
    have hD0 : 0 ≤ D := by
      have := PriceN2.price_nonneg hn hi 0 hh
      rwa [hsym M meanFieldMap_transpose, h0, zero_add] at this
    have hscale : dualEnergy M ((√U) • h) = (√U) ^ 2 * D := by
      have := PriceN2.price_smul_pair hn hi (√U) 0 hh
      rwa [smul_zero, hsym M meanFieldMap_transpose, hsym M meanFieldMap_transpose, h0,
        zero_add, zero_add] at this
    have hp : price M f h = E + D := hsym M meanFieldMap_transpose f h
    have hps : price ((√U)⁻¹ • M) f h = (√U)⁻¹ * E + √U * D := by
      have h1 := PriceN2.price_smul M f ((√U) • h) (inv_nonneg.2 hr0.le)
      rw [inv_smul_smul₀ hr0.ne'] at h1
      rw [h1, hsym M meanFieldMap_transpose, hscale, ← hEf]
      field_simp
    rw [hp, hps]
    have hE0 : 0 ≤ E := hE f
    refine ⟨?_, ?_⟩
    · have h1 : κ * √U * ((√U)⁻¹ * E + √U * D) = κ * E + κ * √U * √U * D := by
        field_simp
      rw [h1]
      refine add_le_add (le_mul_of_one_le_left hE0 hκ1) (le_mul_of_one_le_left hD0 ?_)
      exact one_le_mul_of_one_le_of_one_le hκr hr1
    · rw [mul_add]
      refine add_le_add ((mul_le_of_le_one_left hE0 hs1).trans (le_mul_of_one_le_left hE0 hκr)) ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr0.le hκ1) hD0

/-- The flat map is a regular cell map at every level with the weight one. -/
theorem exists_flat_regular (d : ℕ) (hd : 1 ≤ d) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (U : ℝ), 1 ≤ U → IsRegularCellMap U c 1 (flatMap d n U) := by
  set C : ℝ := max 1 (2 * (d : ℝ) ^ 2) with hC
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hC2 : 2 * (d : ℝ) ^ 2 ≤ C := le_max_right _ _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (0 : ℝ) < 2 * (d : ℝ) ^ 2 := by positivity
  obtain ⟨c, hc, h⟩ := LevelOneCompanion.proof d hd C 2 hC1 le_rfl
  refine ⟨c, hc, fun n U hU => ?_⟩
  have hr1 : 1 ≤ √U := Real.one_le_sqrt.2 hU
  have hr0 : 0 < √U := zero_lt_one.trans_le hr1
  have hCH : C * (1 : ℝ) ^ C = C := by rw [Real.one_rpow, mul_one]
  have h1 : InClass (√U) (C * (1 : ℝ) ^ C) ((√U)⁻¹ • meanFieldMap d n) := by
    unfold InClass
    rw [hCH, smul_inv_smul₀ hr0.ne']
    exact (isTestRegular_meanFieldMap hd hr1).mono hr0 hB hC2
  have h2 : InClass 1 (C * (1 : ℝ) ^ C) (meanFieldMap d n) := by
    unfold InClass
    rw [hCH, one_smul]
    exact (isTestRegular_meanFieldMap hd le_rfl).mono one_pos hB hC2
  have h3 := h n U 1 hU le_rfl _ _ h1 h2 (Or.inl (isCompared_meanFieldMap hd le_rfl hU))
    _ _ (Or.inl ⟨rfl, rfl⟩)
  rw [flatMap_eq]
  exact h3.2.2.2.2.2.1

end HDHC.ExtG
