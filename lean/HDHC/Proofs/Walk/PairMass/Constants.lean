module

public import HDHC.Proofs.Walk.PairMass.Core
public import HDHC.Proofs.Walk.UnitPriceBounds

/-!
# Constants and the energy of a pair

Helper for (5.6), (5.7), (5.7)-ext: the powers of `c₁ h^{c₁}` as one power `c h^c`, and the two
bounds of `(y, j)` which `faceSum_mass_le` needs.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

theorem mul_pow_rpow_le {A c₁ h : ℝ} {m : ℕ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hc₁ : 1 ≤ c₁)
    (hh : 1 ≤ h) : A * (c₁ * h ^ c₁) ^ m ≤ (m * A * c₁ ^ m) * h ^ (m * A * c₁ ^ m) := by
  have hh0 : (0 : ℝ) ≤ h := zero_le_one.trans hh
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (c₁ * h ^ c₁) ^ m = c₁ ^ m * h ^ (c₁ * m) := by
    rw [mul_pow, Real.rpow_mul_natCast hh0]
  have h2 : c₁ ≤ c₁ ^ m := le_self_pow₀ hc₁ (by omega)
  have h3 : c₁ * m ≤ m * A * c₁ ^ m := by
    have h4 : c₁ ≤ A * c₁ ^ m :=
      h2.trans (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hc₁) _) hA)
    have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hm')
    linear_combination h5
  have h6 : A * c₁ ^ m ≤ m * A * c₁ ^ m := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hA)
      (pow_nonneg (zero_le_one.trans hc₁) _)) hm'
  rw [h1, ← mul_assoc]
  exact mul_le_mul h6 (Real.rpow_le_rpow_of_exponent_le hh h3) (Real.rpow_nonneg hh0 _)
    ((mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hc₁) _)).trans h6)

/-- The unit price of a pair is nonnegative. -/
theorem unitPrice_nonneg {A : CellMap d n} (hn : IsNetwork A) (hi : IsIrreducible A) (U : ℝ)
    (v : Terminal d n → ℝ) {j : Terminal d n → ℝ} (hj : IsZeroTotal j) : 0 ≤ unitPrice U A v j :=
  PriceN2.price_nonneg hn hi v (PriceN2.isZeroTotal_smul hj _)

/-- For a pair `(y, j)` the quantity `T = U 𝒬_U(y, j) + ‖y‖²_ω` bounds `𝖭(y)` and
`√U 𝒬(y, j/√U)`. -/
theorem pair_bounds (hd : 1 ≤ d) {U c₁ H : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) {A : CellMap d n}
    (hA : IsRegularCellMap U c₁ H A) (y : Terminal d n → ℝ) {j : Terminal d n → ℝ}
    (hj : IsZeroTotal j) :
    localNormSq U A y ≤ U * unitPrice U A y j + areaNormSq y ∧
      √U * price A y ((√U)⁻¹ • j) ≤ U * unitPrice U A y j + areaNormSq y := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  obtain ⟨c, _, hu⟩ := UnitPriceBounds.proof d c₁ hd
  have hE : energy A y ≤ unitPrice U A y j := (hu n U H hU hH A hA).2.2.1 y j hj
  have h0 := unitPrice_nonneg hA.isNetwork hA.isIrreducible U y hj
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left hE hU0) le_rfl, ?_⟩
  have h1 : √U ≤ U := by
    rw [Real.sqrt_le_left hU0]
    nlinarith
  exact (mul_le_mul_of_nonneg_right h1 h0).trans (le_add_of_nonneg_right (areaNormSq_nonneg _))

/-- The neighbors of a cell of the box `[lo, hi]` are in the box enlarged by `k ≥ 1`. -/
theorem latticeBox_subset_Icc {k l : ℕ} {lo hi z : Fin d → ℤ} (hz : z ∈ Finset.Icc lo hi)
    (hl : l ≤ k) : latticeBox l z ⊆ Finset.Icc (fun i => lo i - (k : ℤ)) fun i => hi i + k := by
  intro w hw
  rw [Finset.mem_Icc] at hz
  have h := Finset.mem_Icc.1 hw
  refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
  · have : lo i ≤ z i := hz.1 i
    have : z i - (l : ℤ) ≤ w i := h.1 i
    change lo i - (k : ℤ) ≤ w i
    omega
  · have : z i ≤ hi i := hz.2 i
    have : w i ≤ z i + (l : ℤ) := h.2 i
    change w i ≤ hi i + (k : ℤ)
    omega

/-- A function below `χ y` vanishes outside the neighbors of `z₀`. -/
theorem eq_zero_of_abs_le_cutoff {z₀ : Fin d → ℤ} {w y : Contact d n → ℝ}
    (hw : ∀ x, |w x| ≤ |cutoff z₀ x * y x|) {z : Fin d → ℤ} (hz : z ∉ latticeBox 1 z₀)
    (a : Terminal d n) : w (glue z a) = 0 := by
  have h := hw (glue z a)
  rw [cutoff_eq_zero_of_notMem (mem_contactCells_glue z a) hz, zero_mul, abs_zero] at h
  exact abs_nonpos_iff.1 h

end WalkW5

end HDHC
