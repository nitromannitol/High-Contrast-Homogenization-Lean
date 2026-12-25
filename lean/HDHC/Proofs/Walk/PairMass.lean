module

public import HDHC.Proofs.Walk.AreaOscillation
public import HDHC.Proofs.Walk.PairMass.Constants
public import HDHC.Statements.Walk.PairMass

/-!
# The mass norm of a compatible voltage

Target `PairMass.Stmt`.

`faceSum_mass_le` for each cell of `B`, with `k = j/√U` and `Φ = 0`: the pairing of the currents
with a voltage below `χ y` is zero, since the currents cancel at all its terminals.

It uses `GlobalNetwork` and `PlateVoltage`, both from another packet.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

open WalkW5 in
theorem PairMass.proof_of (hG : GlobalNetwork.Stmt) (hP : PlateVoltage.Stmt) :
    PairMass.Stmt := by
  intro d hd
  refine ⟨2, fun D₀ N c₁ hc₁ => ?_⟩
  set Am : ℝ := massConst d N * (D₀ + 1) ^ d with hAm
  have hAm1 : 1 ≤ Am := one_le_mul_of_one_le_of_one_le (one_le_massConst d N)
    (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) D₀; linarith))
  have hc1 : (1 : ℝ) ≤ (2 : ℕ) * Am * c₁ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hAm1)
      (one_le_pow₀ hc₁)
  refine ⟨(2 : ℕ) * Am * c₁ ^ 2, hc1, ?_⟩
  intro n U κ₀ A H hA D hD lo hi B hDl hsub Bp h hh y j hj hcanc
  set c : ℝ := (2 : ℕ) * Am * c₁ ^ 2 with hc
  set T : (Fin d → ℤ) → ℝ := fun z =>
    U * unitPrice U (A z) (cellVolt y z) (j z) + areaNormSq (cellVolt y z) with hT
  have hU : 1 ≤ U := hA.one_le_U
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hT0 : ∀ z ∈ Bp, 0 ≤ T z := fun z hz => add_nonneg
    (mul_nonneg hU0 (unitPrice_nonneg (hA.regular z).isNetwork (hA.regular z).isIrreducible _ _
      (hj z hz))) (areaNormSq_nonneg _)
  have hh1 : ∀ z ∈ Bp, 1 ≤ h := fun z hz => (hA.one_le_H z).trans (hh z hz)
  rcases B.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
  · rw [Finset.sum_empty, Finset.mul_sum]
    exact Finset.sum_nonneg fun z hz => mul_nonneg (mul_nonneg (zero_le_one.trans hc1)
      (Real.rpow_nonneg (zero_le_one.trans (hh1 z hz)) _)) (hT0 z hz)
  have hN : ∀ z₀ ∈ B, latticeBox 1 z₀ ⊆ Bp := fun z₀ hz₀ =>
    latticeBox_subset_Icc (hsub hz₀) one_le_two
  have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 1 z := fun z => by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · change z i - ((1 : ℕ) : ℤ) ≤ z i
      omega
    · change z i ≤ z i + ((1 : ℕ) : ℤ)
      omega
  have hh1' : 1 ≤ h := hh1 z₁ (hN z₁ hz₁ (hself z₁))
  have hsT : 0 ≤ ∑ z ∈ Bp, T z := Finset.sum_nonneg hT0
  set K := c₁ * h ^ c₁ with hK
  have hone : ∀ z₀ ∈ B, faceSum z₀ (fun x => D.mass x * y x ^ 2) ≤
      massConst d N * K ^ 2 * ∑ z ∈ Bp, T z := by
    intro z₀ hz₀
    have hsubN := hN z₀ hz₀
    have h1 := faceSum_mass_le hG hP hd hc₁ hA hD (z₀ := z₀) (h := h) (y := y)
      (k := fun z => (√U)⁻¹ • j z) (T := T) (Φ := 0)
      (fun z hz => hh z (hsubN hz))
      (fun z hz => PriceN2.isZeroTotal_smul (hj z (hsubN hz)) _)
      (fun z _ => ?_) (fun z _ => ?_) fun w hw => ?_
    · rw [zero_pow two_ne_zero, add_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsubN fun z hz _ => hT0 z hz)
        (mul_nonneg (zero_le_one.trans (one_le_massConst d N)) (sq_nonneg _)))
    · by_cases hz : z ∈ Bp
      · exact (pair_bounds hd hU (hA.one_le_H z) (hA.regular z) _ (hj z hz)).1
      · exact absurd (hsubN ‹_›) hz
    · exact (pair_bounds hd hU (hA.one_le_H z) (hA.regular z) _
        (hj z (hsubN ‹_›))).2
    · have h2 : ∑ z ∈ latticeBox 1 z₀, cellVolt w z ⬝ᵥ (√U)⁻¹ • j z =
          (√U)⁻¹ * ∑' x, w x * glueSum j x := by
        rw [tsum_mul_glueSum (T := latticeBox 1 z₀) (φ := w) fun z hz a => by
          rw [eq_zero_of_abs_le_cutoff hw hz, zero_mul], Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [dotProduct_smul, smul_eq_mul]; rfl
      have h3 : ∑' x, w x * glueSum j x = 0 := by
        refine (tsum_congr fun x => ?_).trans tsum_zero
        rcases eq_or_ne (w x) 0 with h0 | h0
        · rw [h0, zero_mul]
        have h4 : cutoff z₀ x * y x ≠ 0 := fun h5 => by
          have h6 := hw x
          rw [h5, abs_zero] at h6
          exact h0 (abs_nonpos_iff.1 h6)
        rw [hcanc x (fun z hz => hsubN ?_) (right_ne_zero_of_mul h4), mul_zero]
        by_contra h5
        exact left_ne_zero_of_mul h4 (cutoff_eq_zero_of_notMem hz h5)
      rw [h2, h3, mul_zero, abs_zero, zero_mul]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (B.card : ℝ) ≤ (D₀ + 1) ^ d := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_Icc_le hDl)
  have hfac : (B.card : ℝ) * (massConst d N * K ^ 2) ≤ c * h ^ c := by
    refine le_trans ?_ (mul_pow_rpow_le one_le_two hAm1 hc₁ hh1')
    rw [hAm, ← hK]
    have h1 := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (zero_le_one.trans (one_le_massConst d N)) (sq_nonneg K))
    linear_combination h1
  have h2 := mul_le_mul_of_nonneg_right hfac hsT
  linear_combination h2

end HDHC
