module

public import HDHC.Bridge.Response
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The coefficient with an insulating layer

Target: `HDHC.LowerBound.Stmt`. The field is diagonal with all entries `h` except the entry `(k,
k)`, which is `b(x i)`; here `b = h` within distance `1/4` of the integers and `b = 1` elsewhere. In
the paper `i` is the first and `k` the second direction.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.LowerBound

variable {d : ℕ}

/-! ## The profile -/

/-- The distance from `t` to the integers. -/
noncomputable def intDist (t : ℝ) : ℝ := ‖(t : UnitAddCircle)‖

theorem intDist_nonneg (t : ℝ) : 0 ≤ intDist t := norm_nonneg _

theorem intDist_periodic : Function.Periodic intDist 1 := fun t => by
  simp only [intDist, AddCircle.coe_add_period]

theorem intDist_add_intCast (t : ℝ) (n : ℤ) : intDist (t + n) = intDist t := by
  simpa using intDist_periodic.int_mul n t

theorem intDist_eq_abs {t : ℝ} (ht : |t| ≤ 1 / 2) : intDist t = |t| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ht)

theorem lipschitzWith_intDist : LipschitzWith 1 intDist := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The entry `b` of the paper: `h` in `(-1/4, 1/4) + ℤ` and one elsewhere. -/
noncomputable def layerEntry (h t : ℝ) : ℝ := if intDist t < 1 / 4 then h else 1

theorem layerEntry_periodic (h : ℝ) : Function.Periodic (layerEntry h) 1 := fun t => by
  simp only [layerEntry, intDist_periodic t]

theorem measurable_layerEntry (h : ℝ) : Measurable (layerEntry h) :=
  Measurable.ite (measurableSet_lt lipschitzWith_intDist.continuous.measurable measurable_const)
    measurable_const measurable_const

theorem le_layerEntry {h : ℝ} (h1 : h ≤ 1) (t : ℝ) : h ≤ layerEntry h t := by
  unfold layerEntry; split_ifs <;> linarith

theorem layerEntry_le_one {h : ℝ} (h1 : h ≤ 1) (t : ℝ) : layerEntry h t ≤ 1 := by
  unfold layerEntry; split_ifs <;> linarith

/-! ## The field -/

/-- The diagonal of the field at `x`. -/
noncomputable def layerWeight (h : ℝ) (i k : Fin d) (x : Vec d) (j : Fin d) : ℝ :=
  if j = k then layerEntry h (x i) else h

/-- The field of the paper as a function on `ℝ^d`. -/
noncomputable def layerField (h : ℝ) (i k : Fin d) : CoeffField d :=
  fun x => Matrix.diagonal (layerWeight h i k x)

theorem le_layerWeight {h : ℝ} (h1 : h ≤ 1) (i k : Fin d) (x : Vec d) (j : Fin d) :
    h ≤ layerWeight h i k x j := by
  unfold layerWeight; split_ifs
  exacts [le_layerEntry h1 _, le_rfl]

theorem layerWeight_le_one {h : ℝ} (h1 : h ≤ 1) (i k : Fin d) (x : Vec d) (j : Fin d) :
    layerWeight h i k x j ≤ 1 := by
  unfold layerWeight; split_ifs
  exacts [layerEntry_le_one h1 _, h1]

theorem measurable_layerWeight (h : ℝ) (i k j : Fin d) :
    Measurable fun x : Vec d => layerWeight h i k x j := by
  unfold layerWeight
  split_ifs
  exacts [(measurable_layerEntry h).comp (measurable_pi_apply i), measurable_const]

theorem stronglyMeasurable_layerField (h : ℝ) (i k : Fin d) :
    StronglyMeasurable (layerField h i k) :=
  (continuous_id.matrix_diagonal (n := Fin d) (R := ℝ)).comp_stronglyMeasurable
    (Measurable.of_eval fun j => measurable_layerWeight h i k j).stronglyMeasurable

theorem inv_diagonal_of_ne_zero {w : Fin d → ℝ} (hw : ∀ j, w j ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun j => (w j)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun j => mul_inv_cancel₀ (hw j))

theorem vecDot_diagonal (w x : Vec d) :
    vecDot x (matVecMul (Matrix.diagonal w) x) = ∑ j, w j * x j ^ 2 := by
  rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_diagonal]
  ring

theorem isEllipticMatrix_diagonal {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {w : Fin d → ℝ}
    (hw : ∀ j, h ≤ w j) (hw' : ∀ j, w j ≤ 1) : IsEllipticMatrix h 1 (Matrix.diagonal w) := by
  have hpos : ∀ j, 0 < w j := fun j => h0.trans_le (hw j)
  refine ⟨h0, h1, fun ξ => ?_, fun ξ => ?_⟩
  · rw [vecDot_diagonal, vecNormSq, vecDot, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)
  · rw [inv_diagonal_of_ne_zero fun j => (hpos j).ne', vecDot_diagonal, inv_one, one_mul,
      vecNormSq, vecDot]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ (hpos j)).2 (hw' j))

/-- The energy of a pair for a diagonal matrix. -/
theorem pairEnergy_diagonal {w : Fin d → ℝ} (hw : ∀ j, w j ≠ 0) (X : BlockVec d) :
    pairEnergy (Matrix.diagonal w) X =
      (∑ j, w j * X.1 j ^ 2) + ∑ j, (w j)⁻¹ * X.2 j ^ 2 := by
  have hs : symmPart (Matrix.diagonal w) = Matrix.diagonal w := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp [symmPart]
    · simp [symmPart, hab, hab.symm]
  have hk : skewPart (Matrix.diagonal w) = 0 := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp [skewPart]
    · simp [skewPart, hab, hab.symm]
  have h0 : matVecMul (0 : Mat d) X.1 = 0 := by
    rw [matVecMul_eq_mulVec, Matrix.zero_mulVec]
  rw [pairEnergy, hs, hk, h0, sub_zero, inv_diagonal_of_ne_zero hw, vecDot_diagonal,
    vecDot_diagonal]

/-! ## The element of the coefficient space -/

/-- The field of the paper as an element of the coefficient space. -/
noncomputable def layerCoeff {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d) : CoeffSpace d :=
  ⟨AEEqFun.mk (layerField h i k) (stronglyMeasurable_layerField h i k).aestronglyMeasurable,
    fun _ _ => ⟨h, 1, h0, h1, by
      filter_upwards [AEEqFun.coeFn_mk (μ := (volume : Measure (Vec d))) (layerField h i k)
        (stronglyMeasurable_layerField h i k).aestronglyMeasurable] with x hx _
      rw [hx]
      exact isEllipticMatrix_diagonal h0 h1 (le_layerWeight h1 i k x)
        (layerWeight_le_one h1 i k x)⟩⟩

theorem layerCoeff_ae {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d) :
    (layerCoeff h0 h1 i k).field =ᵐ[volume] layerField h i k :=
  AEEqFun.coeFn_mk _ _

/-- The field has period one in every coordinate direction. -/
theorem translateCoeff_layerCoeff {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d)
    (z : Fin d → ℤ) : translateCoeff z (layerCoeff h0 h1 i k) = layerCoeff h0 h1 i k := by
  have hper : ∀ x : Vec d, layerField h i k (x + intVec z) = layerField h i k x := by
    intro x
    refine congrArg Matrix.diagonal (funext fun j => ?_)
    have hd : intDist ((x + intVec z) i) = intDist (x i) := intDist_add_intCast _ _
    simp only [layerWeight, layerEntry, hd]
  refine Subtype.ext (AEEqFun.ext ?_)
  have hs := (measurePreserving_add_right (volume : Measure (Vec d))
    (intVec z)).quasiMeasurePreserving.tendsto_ae (layerCoeff_ae h0 h1 i k)
  filter_upwards [translateField_ae z (layerCoeff h0 h1 i k).1, layerCoeff_ae h0 h1 i k, hs]
    with x hx1 hx2 hx3
  exact hx1.trans (hx3.trans ((hper x).trans hx2.symm))

/-! ## `A(Q)` through the concrete field -/

theorem responseForm_layerCoeff {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d)
    (U : Set (Vec d)) (b : BlockVec d) :
    responseForm U (layerCoeff h0 h1 i k).field b = responseForm U (layerField h i k) b :=
  responseForm_congr_ae (ae_restrict_of_ae (layerCoeff_ae h0 h1 i k)) b

theorem pairEnergy_layerField {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (i k : Fin d) (x : Vec d)
    (X : BlockVec d) : pairEnergy (layerField h i k x) X =
      (∑ j, layerWeight h i k x j * X.1 j ^ 2) +
        ∑ j, (layerWeight h i k x j)⁻¹ * X.2 j ^ 2 :=
  pairEnergy_diagonal (fun j => (h0.trans_le (le_layerWeight h1 i k x j)).ne') X

/-- The energy density of two square integrable fields is integrable on a set of finite
measure. -/
theorem integrable_weight_mul_sq {U : Set (Vec d)} {w f : Vec d → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) (hf : MemLp f 2 (volume.restrict U)) :
    Integrable (fun x => w x * f x ^ 2) (volume.restrict U) :=
  hf.integrable_sq.bdd_mul hw.aestronglyMeasurable (Filter.Eventually.of_forall hC)

end HDHC.LowerBound
