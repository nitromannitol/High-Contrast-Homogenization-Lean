module

public import HDHC.Proofs.Walk.FluxVariance.Near
public import HDHC.Proofs.Walk.Closing

/-!
# The far starts

Helpers for node (6.6). The mark of a path from a far start vanishes unless its range is long, and
`WalkRange` bounds the probability of that. The masses are summed cell by cell with the weights `(1
+ |z - z₀|)^{-2d}`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The weight of the cell `z` seen from the cell `z₀`. -/
noncomputable def cellWeight (z₀ z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + (latticeSize (z - z₀) : ℝ)) ^ (2 * d))⁻¹)

theorem tsum_cellWeight_le (z₀ : Fin d → ℤ) : ∑' z, cellWeight z₀ z ≤ latticeSum d := by
  refine le_trans (le_of_eq ?_) (tsum_inv_latticeSize_le d)
  exact (Equiv.subRight z₀).tsum_eq
    fun z => ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹)

/-- The estimate of the far starts for one sample. -/
theorem sq_tailSum_far_le (hd : 1 ≤ d) {U t : ℝ} (ht : 1 ≤ t) {a c : (Fin d → ℤ) → Vec d}
    {B : Finset (Fin d → ℤ)} {x : Sample d S} (hx : FluxSample E s U t a c B x) (p x₀ : Vec d)
    {N : Set (Contact d n)} {r0 cR : ℝ} {z₀ : Fin d → ℤ} (hr0 : 2 ≤ r0) (hcR : 0 ≤ cR)
    (hN : ∀ y ∈ N, r0 < ‖y.point - x₀‖)
    (hB : ∀ z ∈ B, ∀ i, |(z i : ℝ) - x₀ i| ≤ r0 / 2)
    (hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ r0 / 2)
    (hrange : ∀ y, (E.transpose.walk t x).lexpect y (fun l =>
      ENNReal.ofReal (rangeSize y l ^ (3 * d + 3))) ≤ ENNReal.ofReal (cR * t ^ (3 * d + 3))) :
    tailSum E U t (Observation.flux a c) p x₀ N x ^ 2 ≤
      ENNReal.ofReal (t⁻¹ * (2 * vecNormSq p * (d : ℝ) * cR * 2 ^ (3 * d + 3) *
          t ^ (3 * d + 3) * (r0 ^ (d + 1))⁻¹ * 3 ^ (2 * d))) *
        (E.totalCost U t (Observation.flux a c) x *
          ∑' z, cellWeight z₀ z * ENNReal.ofReal (faceSum z (E.mass x))) := by
  set o := Observation.flux a c with ho
  set W := E.transpose.walk t x with hW
  set j : ℕ := 3 * d + 3 with hj
  have ht0 : 0 < t := by linarith
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hr00 : 0 < r0 := by linarith
  have hpn := vecNormSq_nonneg p
  set C : ℝ := vecNormSq p * (d : ℝ) * cR * 2 ^ j * t ^ j * (r0 ^ (d + 1))⁻¹ * 3 ^ (2 * d)
    with hC
  have hC0 : 0 ≤ C := by positivity
  set A : Contact d n → ℝ≥0∞ := fun y =>
    W.lexpect y (fun l => ENNReal.ofReal (E.fluxMark U t a c x y l ^ 2)) with hA
  set Pr : Contact d n → ℝ≥0∞ := fun y =>
    W.lexpect y (fun l => ENNReal.ofReal ((rangeSize y l * (2 / ‖y.point - x₀‖)) ^ j)) with hPr
  set f : Contact d n → ℝ := fun y => vecDot p (y.point - x₀) with hf
  have hN0 : ∀ y ∈ N, 0 < ‖y.point - x₀‖ := fun y hy => hr00.trans (hN y hy)
  -- the mean of the mark
  have hwAP : ∀ y ∈ N, ‖E.adjoint U t o x y‖ₑ ^ 2 ≤ A y * Pr y := fun y hy => by
    rw [hx.expect y]
    refine sq_enorm_expect_le W hx.admissible y _ _ fun l hl hz => ?_
    obtain ⟨v, hv, z, hzB, hvz⟩ := hx.near y l hl hz
    have h1 := le_rangeSize_of_near hd hv hr0 (hB z hzB) hvz (hN y hy)
    refine ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_)
    rw [mul_div_assoc', le_div_iff₀ (hN0 y hy)]
    linarith
  have hPrle : ∀ y ∈ N, Pr y ≤ ENNReal.ofReal ((2 / ‖y.point - x₀‖) ^ j * (cR * t ^ j)) := by
    intro y hy
    have h1 : ∀ l, ENNReal.ofReal ((rangeSize y l * (2 / ‖y.point - x₀‖)) ^ j) =
        ENNReal.ofReal ((2 / ‖y.point - x₀‖) ^ j) * ENNReal.ofReal (rangeSize y l ^ j) :=
      fun l => by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_comm]
    have h2 : Pr y = ENNReal.ofReal ((2 / ‖y.point - x₀‖) ^ j) *
        W.lexpect y (fun l => ENNReal.ofReal (rangeSize y l ^ j)) := by
      rw [hPr]
      simp only [h1, KilledWalk.lexpect]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun l => by ring
    rw [h2, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (hrange y)
  -- the weight of one far start
  have hfP : ∀ y ∈ N, ENNReal.ofReal (f y ^ 2) * Pr y ≤
      ENNReal.ofReal C * cellWeight z₀ y.1 := fun y hy => by
    set R : ℝ := ‖y.point - x₀‖ with hR
    have hR0 : 0 < R := hN0 y hy
    set L : ℝ := 1 + (latticeSize (y.1 - z₀) : ℝ) with hL
    have hL0 : 0 < L := by positivity
    have h1 : f y ^ 2 ≤ vecNormSq p * ((d : ℝ) * R ^ 2) := sq_vecDot_le p _
    have h2 : (R ^ (d + 1 + 2 * d))⁻¹ ≤ (r0 ^ (d + 1))⁻¹ * (3 ^ (2 * d) * (L ^ (2 * d))⁻¹) :=
      inv_pow_far_le hr00 (hN y hy).le hL0 (one_add_latticeSize_le hr0 hz₀ (hN y hy))
    have h3 : R ^ 2 * (2 / R) ^ j = 2 ^ j * (R ^ (d + 1 + 2 * d))⁻¹ := by
      have h4 : R ^ j = R ^ 2 * R ^ (d + 1 + 2 * d) := by
        rw [← pow_add]
        congr 1
        omega
      rw [div_pow, h4]
      field_simp
    refine (mul_le_mul' le_rfl (hPrle y hy)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), cellWeight, ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    calc vecNormSq p * ((d : ℝ) * R ^ 2) * ((2 / R) ^ j * (cR * t ^ j))
        = vecNormSq p * (d : ℝ) * cR * t ^ j * (R ^ 2 * (2 / R) ^ j) := by ring
      _ = vecNormSq p * (d : ℝ) * cR * t ^ j * (2 ^ j * (R ^ (d + 1 + 2 * d))⁻¹) := by rw [h3]
      _ ≤ vecNormSq p * (d : ℝ) * cR * t ^ j *
          (2 ^ j * ((r0 ^ (d + 1))⁻¹ * (3 ^ (2 * d) * (L ^ (2 * d))⁻¹))) := by
        gcongr
      _ = C * (L ^ (2 * d))⁻¹ := by rw [hC]; ring
  -- Cauchy-Schwarz over the starts
  have hm0 : ∀ y, 0 ≤ E.mass x y := hx.toGoodSample.mass_nonneg
  set q : N → ℝ≥0∞ := fun y => ENNReal.ofReal (E.mass x y) with hq
  set g1 : N → ℝ≥0∞ := fun y => A y ^ (1 / 2 : ℝ) with hg1
  set g2 : N → ℝ≥0∞ := fun y => ENNReal.ofReal |f y| * Pr y ^ (1 / 2 : ℝ) with hg2
  have hsq : ∀ w : ℝ≥0∞, (w ^ (1 / 2 : ℝ)) ^ 2 = w := fun w => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have h1 : tailSum E U t o p x₀ N x ≤
      ENNReal.ofReal t⁻¹ * ∑' y : N, q y * (g1 y * g2 y) := by
    rw [tailSum, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    have h2 : ENNReal.ofReal |E.adjoint U t o x y| ≤
        A y ^ (1 / 2 : ℝ) * Pr y ^ (1 / 2 : ℝ) := by
      have h3 := hwAP y y.2
      rw [Real.enorm_eq_ofReal_abs] at h3
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ht' (hm0 _)) (abs_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg ht' (hm0 _)), ENNReal.ofReal_mul ht']
    refine (mul_le_mul' le_rfl h2).trans (le_of_eq ?_)
    simp only [hq, hg1, hg2, hf]
    ring
  have h4 := tsum_mul_sq_le q g1 g2
  have h5 : ∑' y : N, q y * g1 y ^ 2 ≤
      ENNReal.ofReal (2 * t) * E.totalCost U t o x := by
    refine le_trans ?_ hx.second
    simp only [hq, hg1, hsq]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := Subtype.val) Subtype.val_injective
      fun y => ENNReal.ofReal (E.mass x y) * A y
  have h6 : ∑' y : N, q y * g2 y ^ 2 ≤ ENNReal.ofReal C *
      ∑' z, cellWeight z₀ z * ENNReal.ofReal (faceSum z (E.mass x)) := by
    have h7 : ∀ y : N, q y * g2 y ^ 2 ≤
        ENNReal.ofReal C * (cellWeight z₀ y.1.1 * ENNReal.ofReal (E.mass x y)) := fun y => by
      have h8 : g2 y ^ 2 = ENNReal.ofReal (f y ^ 2) * Pr y := by
        simp only [hg2, mul_pow, hsq]
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [h8, mul_comm (q y), ← mul_assoc (ENNReal.ofReal C)]
      exact mul_le_mul' (hfP y y.2) le_rfl
    refine (ENNReal.tsum_le_tsum h7).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    refine (ENNReal.tsum_comp_le_tsum_of_injective (f := Subtype.val) Subtype.val_injective
      fun y : Contact d n => cellWeight z₀ y.1 * ENNReal.ofReal (E.mass x y)).trans
      (le_of_eq ?_)
    rw [ENNReal.tsum_prod' (f := fun y : Contact d n =>
      cellWeight z₀ y.1 * ENNReal.ofReal (E.mass x y))]
    refine tsum_congr fun z => ?_
    dsimp only
    rw [tsum_fintype, ← Finset.mul_sum, faceSum,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => hm0 _]
  have h9 := (pow_le_pow_left' h1 2).trans_eq (mul_pow _ _ 2)
  refine h9.trans ((mul_le_mul' le_rfl (h4.trans (mul_le_mul' h5 h6))).trans (le_of_eq ?_))
  have h10 : t⁻¹ * (2 * vecNormSq p * (d : ℝ) * cR * 2 ^ j * t ^ j * (r0 ^ (d + 1))⁻¹ *
      3 ^ (2 * d)) = t⁻¹ ^ 2 * (2 * t) * C := by
    rw [hC]
    field_simp
  rw [h10, ENNReal.ofReal_mul (by positivity : 0 ≤ t⁻¹ ^ 2 * (2 * t)),
    ENNReal.ofReal_mul (sq_nonneg t⁻¹), ENNReal.ofReal_pow ht']
  ring

end HDHC.W8
