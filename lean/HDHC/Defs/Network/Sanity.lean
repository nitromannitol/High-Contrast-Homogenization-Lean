module

public import HDHC.Defs.Network.Facts

/-!
# The class of cell maps is not empty

The map `f ↦ ω (f - f̄)`, in which every terminal exchanges current with the mean, satisfies the
conditions (10)-(12) at every scale and every mesh, with the constant `B = 2 d²`. So the statements
about the class are not vacuous. The maps of the paper are in the class by (4.1)_R, which is not
proved here.
-/

@[expose] public section

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-- The map `f ↦ ω (f - f̄)`. -/
def meanFieldMap (d n : ℕ) : CellMap d n := fun x y =>
  contactArea d n * ((if x = y then 1 else 0) - (2 * (d : ℝ))⁻¹ * contactArea d n)

theorem pairing_meanFieldMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g f : Terminal d n → V) :
    pairing (meanFieldMap d n) g f =
      ∑ x, contactArea d n * inner ℝ (g x) (f x - areaMean f) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [meanFieldMap, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, inner_sub_right, areaMean,
    inner_smul_right, inner_sum]

theorem energy_meanFieldMap (hd : 1 ≤ d) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : Terminal d n → V) :
    energy (meanFieldMap d n) f = areaNormSq fun x => f x - areaMean f := by
  have h0 : ∑ x : Terminal d n, contactArea d n • (f x - areaMean f) = 0 := by
    have h1 : areaMean (fun x : Terminal d n => f x - areaMean f) = 0 := by
      rw [areaMean_sub, areaMean_const hd, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (by positivity)
  have h2 : ∑ x : Terminal d n, contactArea d n * inner ℝ (areaMean f) (f x - areaMean f) = 0 := by
    simp only [← inner_smul_right, ← inner_sum, h0, inner_zero_right]
  rw [energy, pairing_meanFieldMap, ← sub_zero (∑ x, _), ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]

theorem isNetwork_meanFieldMap (hd : 1 ≤ d) : IsNetwork (meanFieldMap d n) := by
  have hrow : ∀ x : Terminal d n, ∑ y, meanFieldMap d n x y = 0 := by
    intro x
    have h : (2 * (d : ℝ)) ≠ 0 := by positivity
    simp only [meanFieldMap]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_contactArea,
      inv_mul_cancel₀ h]
    simp
  refine ⟨fun x y hxy => ?_, hrow, fun y => ?_⟩
  · have h := contactArea_pos d n
    simp only [meanFieldMap, hxy, ite_false, zero_sub, mul_neg, Left.neg_nonpos_iff]
    positivity
  · rw [← hrow y]
    exact Finset.sum_congr rfl fun x _ => by simp only [meanFieldMap, eq_comm]

/-- The class of (10)-(12) is not empty, at every scale and mesh, with a constant that depends on
`d` only. -/
theorem isTestRegular_meanFieldMap (hd : 1 ≤ d) {l : ℝ} (hl : 1 ≤ l) :
    IsTestRegular l (2 * d ^ 2) (meanFieldMap d n) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨isNetwork_meanFieldMap hd, fun z => ?_, fun m z δ G hδ hG => ?_⟩
  · rw [energy_meanFieldMap hd]
    exact le_mul_of_one_le_left (areaNormSq_nonneg _) (by nlinarith)
  · set c := areaMean z with hc
    set E := energy (meanFieldMap d n) z with hE
    have hEz : E = areaNormSq fun x => z x - c := energy_meanFieldMap hd z
    have hω := contactArea_pos d n
    -- the test at the mean differs from a constant vector by a small amount
    have h0 : (0 : Vec d) ∈ closedCell d := fun i => by simp
    have hG0 : ∀ x : Terminal d n, ‖G x.point c - G 0 c‖ ≤ (δ + ‖c‖) / (2 * d) := by
      intro x
      refine (hG.spatial _ x.point_mem 0 h0 c).trans ?_
      have h1 : eucDist x.point 0 ≤ d := (eucDist_le_of_mem x.point_mem h0).trans
        (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
      have h2 : (2 * (d : ℝ) ^ 2 * l)⁻¹ * eucDist x.point 0 ≤ (2 * (d : ℝ))⁻¹ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        have h3 : 2 * (d : ℝ) ^ 2 * l * (2 * (d : ℝ))⁻¹ = d * l := by field_simp
        rw [h3]
        nlinarith
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hzero : ∑ x : Terminal d n, contactArea d n * inner ℝ (G 0 c) (z x - c) = 0 := by
      have h1 : areaMean (fun x : Terminal d n => z x - c) = 0 := by
        rw [areaMean_sub, areaMean_const hd, sub_self]
      have h2 := (smul_eq_zero.1 h1).resolve_left (by positivity)
      simp only [← inner_smul_right, ← inner_sum, h2, inner_zero_right]
    rw [pairing_meanFieldMap, ← hc, ← sub_zero (∑ x, _), ← hzero, ← Finset.sum_sub_distrib]
    set a := (δ + ‖c‖) / (2 * d) with ha
    have hterm : ∀ x : Terminal d n, |contactArea d n * inner ℝ (G x.point (z x)) (z x - c) -
        contactArea d n * inner ℝ (G 0 c) (z x - c)| ≤
          contactArea d n * (a ^ 2 / 2) + 3 / 2 * (contactArea d n * ‖z x - c‖ ^ 2) := by
      intro x
      rw [← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos hω]
      have h1 : ‖G x.point (z x) - G 0 c‖ ≤ ‖z x - c‖ + a := by
        have h2 := hG.lipschitz _ x.point_mem (z x) c
        have h3 := norm_sub_le_norm_sub_add_norm_sub (G x.point (z x)) (G x.point c) (G 0 c)
        linarith [hG0 x]
      have h2 := (abs_real_inner_le_norm (G x.point (z x) - G 0 c) (z x - c)).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      have h3 := mul_le_mul_of_nonneg_left h2 hω.le
      have h4 := mul_nonneg hω.le (sq_nonneg (‖z x - c‖ - a))
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_contactArea, ← Finset.mul_sum]
    change _ + 3 / 2 * areaNormSq (fun x => z x - c) ≤ _
    rw [← hEz]
    have hE0 : 0 ≤ E := by rw [hEz]; exact areaNormSq_nonneg _
    have h1 : 2 * (d : ℝ) * (a ^ 2 / 2) ≤ (δ + ‖c‖) ^ 2 / 4 := by
      have h2 : 2 * (d : ℝ) * (a ^ 2 / 2) = (δ + ‖c‖) ^ 2 / (4 * d) := by rw [ha]; field_simp; ring
      rw [h2]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    linarith [sq_nonneg (δ - ‖c‖), sq_nonneg δ, sq_nonneg ‖c‖]

end

end HDHC
