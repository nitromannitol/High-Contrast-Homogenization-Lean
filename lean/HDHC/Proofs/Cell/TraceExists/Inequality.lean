module

public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Proofs.Cell.TraceUnique.Faces

/-!
# The two trace inequalities for smooth functions

Used for the target `HDHC.TraceExists.Stmt`. Both are Green's formula in one direction,
`integral_partialDeriv`, applied to `φ²` times an affine function.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.TraceBasic

variable {d : ℕ}

private theorem integrableOn_of_continuous (O : Box d) {f : Vec d → ℝ} (hf : Continuous f) :
    IntegrableOn f O.toSet :=
  (hf.continuousOn.integrableOn_compact O.isCompact_closedSet).mono_set O.toSet_subset_closedSet

/-- Green's formula in the direction `i` for `φ²` times an affine function of `x i`. -/
private theorem green_sq_affine {O : Box d} (hO : O.IsNondegenerate) (i : Fin d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (α β : ℝ) :
    ∫ x in O.toSet, (α * φ x ^ 2 +
        2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β)) =
      (α * O.hi i + β) * ∫ x, φ x ^ 2 ∂O.faceMeasure i (O.hi i) -
        (α * O.lo i + β) * ∫ x, φ x ^ 2 ∂O.faceMeasure i (O.lo i) := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hF : ∀ x, (fderiv ℝ (fun y => φ y ^ 2 * (α * y i + β)) x) (Pi.single i 1) =
      α * φ x ^ 2 + 2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β) := by
    intro x
    have h1 := (hd x).hasFDerivAt.pow 2
    have h2 := ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul α).add_const β
    rw [(h1.fun_mul h2).fderiv]
    simp
    ring
  have hfd : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous fun x : Vec d => α * φ x ^ 2 +
      2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β) :=
    (continuous_const.mul (hφ.continuous.pow 2)).add (((continuous_const.mul hφ.continuous).mul
      hfd).mul ((continuous_const.mul (continuous_apply i)).add continuous_const))
  have hG : Continuous fun x : Vec d => φ x ^ 2 * (α * x i + β) :=
    (hφ.continuous.pow 2).mul ((continuous_const.mul (continuous_apply i)).add continuous_const)
  have h := integral_partialDeriv hO i (F := fun y => φ y ^ 2 * (α * y i + β)) hG.continuousOn
    (fun x _ => ((hd x).pow 2).mul (((differentiableAt_apply i x).const_mul α).add_const β))
    ((integrableOn_of_continuous O hc).congr_fun (fun x _ => (hF x).symm) O.measurableSet_toSet)
  simp only [hF] at h
  rw [h, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [O.ae_faceMeasure i (O.hi i)] with x hx
    rw [hx.1, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [O.ae_faceMeasure i (O.lo i)] with x hx
    rw [hx.1, mul_comm]

/-- **The trace inequality for smooth functions.** `s` is at most every side of the box. -/
theorem smooth_surface_sq_le {O : Box d} (hO : O.IsNondegenerate) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {s : ℝ} (hs : 0 < s) (hsl : ∀ i, s ≤ O.hi i - O.lo i) :
    ∫ x, φ x ^ 2 ∂O.surface ≤
      3 * d / s * (∫ x in O.toSet, φ x ^ 2) +
        s * ∫ x in O.toSet, ∑ i, (fderiv ℝ φ x) (Pi.single i 1) ^ 2 := by
  have hD : ∀ i : Fin d, Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsq : IntegrableOn (fun x => φ x ^ 2) O.toSet :=
    integrableOn_of_continuous O (hφ.continuous.pow 2)
  have hDsq : ∀ i : Fin d, IntegrableOn (fun x => (fderiv ℝ φ x) (Pi.single i 1) ^ 2) O.toSet :=
    fun i => integrableOn_of_continuous O ((hD i).pow 2)
  have hface : ∀ i : Fin d,
      (∫ x, φ x ^ 2 ∂O.faceMeasure i (O.hi i)) + ∫ x, φ x ^ 2 ∂O.faceMeasure i (O.lo i) ≤
        3 / s * (∫ x in O.toSet, φ x ^ 2) +
          s * ∫ x in O.toSet, (fderiv ℝ φ x) (Pi.single i 1) ^ 2 := by
    intro i
    have hl : 0 < O.hi i - O.lo i := sub_pos.2 (hO i)
    set α := 2 / (O.hi i - O.lo i) with hα
    set β := -(O.lo i + O.hi i) / (O.hi i - O.lo i) with hβ
    have h1 : α * O.hi i + β = 1 := by rw [hα, hβ]; field_simp; ring
    have h0 : α * O.lo i + β = -1 := by rw [hα, hβ]; field_simp; ring
    have h := green_sq_affine hO i hφ α β
    rw [h1, h0] at h
    have h' : (∫ x, φ x ^ 2 ∂O.faceMeasure i (O.hi i)) + ∫ x, φ x ^ 2 ∂O.faceMeasure i (O.lo i) =
        ∫ x in O.toSet, (α * φ x ^ 2 +
          2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β)) := by
      rw [h]; ring
    rw [h', ← integral_const_mul, ← integral_const_mul, ← integral_add (hsq.const_mul _)
      ((hDsq i).const_mul _)]
    have hL : IntegrableOn (fun x => α * φ x ^ 2 +
        2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β)) O.toSet :=
      integrableOn_of_continuous O ((continuous_const.mul (hφ.continuous.pow 2)).add
        (((continuous_const.mul hφ.continuous).mul (hD i)).mul
          ((continuous_const.mul (continuous_apply i)).add continuous_const)))
    refine integral_mono_ae hL ((hsq.const_mul _).add ((hDsq i).const_mul _)) ?_
    · refine (ae_restrict_mem O.measurableSet_toSet).mono fun x hx => ?_
      have hw : |α * x i + β| ≤ 1 := by
        have hx1 := (hx i).1
        have hx2 := (hx i).2
        have e : α * x i + β = (2 * x i - O.lo i - O.hi i) / (O.hi i - O.lo i) := by
          rw [hα, hβ]; ring
        rw [e, abs_div, abs_of_pos hl, div_le_one hl, abs_le]
        constructor <;> linarith
      have hα2 : α ≤ 2 / s := div_le_div_of_nonneg_left (by norm_num) hs (hsl i)
      set a := φ x
      set b := (fderiv ℝ φ x) (Pi.single i 1)
      have h2 : 2 * a * b * (α * x i + β) ≤ a ^ 2 / s + s * b ^ 2 := by
        have h3 : 2 * a * b * (α * x i + β) ≤ 2 * |a| * |b| := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_two]
          exact mul_le_of_le_one_right (by positivity) hw
        refine h3.trans ?_
        have h4 : a ^ 2 / s + s * b ^ 2 - 2 * |a| * |b| = (|a| - s * |b|) ^ 2 / s := by
          rw [← sq_abs a, ← sq_abs b]
          field_simp
          ring
        have h5 : 0 ≤ (|a| - s * |b|) ^ 2 / s := by positivity
        linarith
      have h6 : α * a ^ 2 ≤ 2 / s * a ^ 2 := mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)
      have h7 : 3 / s * a ^ 2 = 2 / s * a ^ 2 + a ^ 2 / s := by ring
      change α * a ^ 2 + 2 * a * b * (α * x i + β) ≤ 3 / s * a ^ 2 + s * b ^ 2
      linarith
  have hsum : ∫ x, φ x ^ 2 ∂O.surface = ∑ i,
      ((∫ x, φ x ^ 2 ∂O.faceMeasure i (O.hi i)) + ∫ x, φ x ^ 2 ∂O.faceMeasure i (O.lo i)) := by
    have hint : Integrable (fun x => φ x ^ 2) O.surface := by
      have h := O.memLp_surface_of_continuousOn hO hφ.continuous.continuousOn 2
      simp only [sq]
      exact h.integrable_mul h
    have hle : ∀ (i : Fin d) (b : Bool), Integrable (fun x => φ x ^ 2)
        (O.faceMeasure i (faceVal O i b)) := fun i b =>
      hint.mono_measure (faceMeasure_le_surface O i b)
    rw [surface_eq_sum, integral_finsetSum_measure fun p _ => hle p.1 p.2, Fintype.sum_prod_type]
    simp [faceVal]
  rw [hsum, integral_finsetSum _ fun i _ => hDsq i, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hface i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The bound of `u` by its trace on one face, for smooth functions.** -/
theorem smooth_sq_le_face {O : Box d} (hO : O.IsNondegenerate) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (b : Bool) :
    ∫ x in O.toSet, φ x ^ 2 ≤
      2 * (O.hi i - O.lo i) * (∫ x, φ x ^ 2 ∂O.faceMeasure i (faceVal O i b)) +
        4 * (O.hi i - O.lo i) ^ 2 * ∫ x in O.toSet, (fderiv ℝ φ x) (Pi.single i 1) ^ 2 := by
  set l := O.hi i - O.lo i with hldef
  have hl : 0 < l := sub_pos.2 (hO i)
  have hD : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsq : IntegrableOn (fun x => φ x ^ 2) O.toSet :=
    integrableOn_of_continuous O (hφ.continuous.pow 2)
  have hDsq : IntegrableOn (fun x => (fderiv ℝ φ x) (Pi.single i 1) ^ 2) O.toSet :=
    integrableOn_of_continuous O (hD.pow 2)
  -- the affine weight vanishes on the other face and has slope `±1`
  obtain ⟨α, β, hα, hw, hface⟩ : ∃ α β : ℝ, α ^ 2 = 1 ∧
      (∀ x ∈ O.toSet, |α * x i + β| ≤ l) ∧
      α * ∫ x in O.toSet, (α * φ x ^ 2 +
          2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β)) =
        l * ∫ x, φ x ^ 2 ∂O.faceMeasure i (faceVal O i b) := by
    cases b
    · refine ⟨-1, O.hi i, by norm_num, fun x hx => ?_, ?_⟩
      · rw [abs_le]
        have := (hx i).1
        have := (hx i).2
        constructor <;> linarith
      · rw [green_sq_affine hO i hφ, show (-1 : ℝ) * O.hi i + O.hi i = 0 by ring,
          show (-1 : ℝ) * O.lo i + O.hi i = l by rw [hldef]; ring]
        simp only [faceVal, Bool.false_eq_true, ↓reduceIte]
        ring
    · refine ⟨1, -O.lo i, by norm_num, fun x hx => ?_, ?_⟩
      · rw [abs_le]
        have := (hx i).1
        have := (hx i).2
        constructor <;> linarith
      · rw [green_sq_affine hO i hφ, show (1 : ℝ) * O.hi i + -O.lo i = l by rw [hldef]; ring,
          show (1 : ℝ) * O.lo i + -O.lo i = 0 by ring]
        simp only [faceVal, ↓reduceIte]
        ring
  have key : ∫ x in O.toSet, φ x ^ 2 ≤
      l * (∫ x, φ x ^ 2 ∂O.faceMeasure i (faceVal O i b)) +
        ∫ x in O.toSet, ((1 / 2) * φ x ^ 2 +
          2 * l ^ 2 * (fderiv ℝ φ x) (Pi.single i 1) ^ 2) := by
    have hcr : IntegrableOn (fun x =>
        α * (2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β))) O.toSet :=
      integrableOn_of_continuous O (continuous_const.mul
        (((continuous_const.mul hφ.continuous).mul hD).mul
          ((continuous_const.mul (continuous_apply i)).add continuous_const)))
    have e : ∫ x in O.toSet, φ x ^ 2 =
        l * (∫ x, φ x ^ 2 ∂O.faceMeasure i (faceVal O i b)) -
          ∫ x in O.toSet,
            α * (2 * φ x * (fderiv ℝ φ x) (Pi.single i 1) * (α * x i + β)) := by
      rw [← hface, ← integral_const_mul, eq_sub_iff_add_eq, ← integral_add hsq hcr]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only []
      linear_combination (-φ x ^ 2) * hα
    rw [e, sub_eq_add_neg, ← integral_neg]
    refine add_le_add le_rfl (integral_mono_ae hcr.neg
      ((hsq.const_mul _).add (hDsq.const_mul _))
      ((ae_restrict_mem O.measurableSet_toSet).mono fun x hx => ?_))
    have hwx := hw x hx
    set w := α * x i + β
    set a := φ x
    set c := (fderiv ℝ φ x) (Pi.single i 1)
    change -(α * (2 * a * c * w)) ≤ 1 / 2 * a ^ 2 + 2 * l ^ 2 * c ^ 2
    have h1 : |α| = 1 := by
      have h : |α| ^ 2 = 1 := by rw [sq_abs, hα]
      nlinarith [abs_nonneg α]
    have h2 : -(α * (2 * a * c * w)) ≤ |a| * (2 * |c| * l) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, h1, one_mul, abs_mul, abs_mul, abs_mul, abs_two]
      have h3 : 2 * |a| * |c| * |w| ≤ 2 * |a| * |c| * l :=
        mul_le_mul_of_nonneg_left hwx (by positivity)
      linarith
    have h4 := sq_nonneg (|a| - 2 * l * |c|)
    have h5 := sq_abs a
    have h6 := sq_abs c
    nlinarith
  rw [integral_add (hsq.const_mul _) (hDsq.const_mul _), integral_const_mul,
    integral_const_mul] at key
  linarith

end HDHC.TraceBasic
