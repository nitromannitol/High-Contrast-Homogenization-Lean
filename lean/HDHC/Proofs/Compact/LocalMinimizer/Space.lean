module

public import HDHC.Statements.Compact.LocalMinimizer
public import HDHC.Proofs.Cube.PriceForm
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Defs.Compact.SanityCarrier
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The finite-dimensional space of the corrections of a region

Helpers for `LocalMinimizer.Stmt`. The corrections supported in a finite set `Z` of cells are a
finite-dimensional space that does not depend on the cell maps. On pairs (load, coordinates of a
correction) the cost of (7.3) is the value of an explicit symmetric bilinear form, with coefficients
measurable in the cell maps.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC.LocalMin

variable {d n : ℕ} (Z : Finset (Fin d → ℤ))

theorem glueSum_eq_finsetSum {h : (Fin d → ℤ) → Terminal d n → ℝ} (hh : ∀ z ∉ Z, h z = 0)
    (x : Contact d n) :
    glueSum h x = ∑ z ∈ Z, ∑ a, if glue z a = x then h z a else 0 := by
  refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ?_
  simp [hh z hz]

/-- The pairs (voltage, currents) that are corrections supported in `Z`. -/
def corrections (n : ℕ) :
    Submodule ℝ ((Contact d n → ℝ) × ((Fin d → ℤ) → Terminal d n → ℝ)) where
  carrier := {p | IsCorrection (Z : Set (Fin d → ℤ)) p.1 p.2}
  zero_mem' := IsCorrection.zero _
  add_mem' {p p'} hp hp' := by
    have h0 : ∀ z ∉ Z, p.2 z = 0 := fun z hz => hp.current_eq_zero z (by simpa using hz)
    have h0' : ∀ z ∉ Z, p'.2 z = 0 := fun z hz => hp'.current_eq_zero z (by simpa using hz)
    refine ⟨⟨fun z => ?_, fun x => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
    · have h1 := hp.isCurrentField.1 z
      have h2 := hp'.isCurrentField.1 z
      simp only [IsZeroTotal] at h1 h2 ⊢
      simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
    · have h1 := hp.isCurrentField.2 x
      have h2 := hp'.isCurrentField.2 x
      rw [glueSum_eq_finsetSum Z h0] at h1
      rw [glueSum_eq_finsetSum Z h0'] at h2
      rw [glueSum_eq_finsetSum Z (h := (p + p').2) fun z hz => by simp [h0 z hz, h0' z hz]]
      have : ∀ z a, (if glue z a = x then (p + p').2 z a else 0) =
          (if glue z a = x then p.2 z a else 0) + if glue z a = x then p'.2 z a else 0 := by
        intro z a
        split_ifs <;> simp
      simp only [this, Finset.sum_add_distrib, h1, h2, add_zero]
    · simp [hp.current_eq_zero z hz, hp'.current_eq_zero z hz]
    · have h1 := hp.volt_eq_zero z hz
      have h2 := hp'.volt_eq_zero z hz
      change cellVolt p.1 z + cellVolt p'.1 z = 0
      rw [h1, h2, add_zero]
  smul_mem' c p hp := by
    have h0 : ∀ z ∉ Z, p.2 z = 0 := fun z hz => hp.current_eq_zero z (by simpa using hz)
    refine ⟨⟨fun z => ?_, fun x => ?_⟩, fun z hz => ?_, fun z hz => ?_⟩
    · have h1 := hp.isCurrentField.1 z
      simp only [IsZeroTotal] at h1 ⊢
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, mul_zero]
    · have h1 := hp.isCurrentField.2 x
      rw [glueSum_eq_finsetSum Z h0] at h1
      rw [glueSum_eq_finsetSum Z (h := (c • p).2) fun z hz => by simp [h0 z hz]]
      have : ∀ z a, (if glue z a = x then (c • p).2 z a else 0) =
          c * if glue z a = x then p.2 z a else 0 := by
        intro z a
        split_ifs <;> simp
      simp only [this, ← Finset.mul_sum, h1, mul_zero]
    · simp [hp.current_eq_zero z hz]
    · have h1 := hp.volt_eq_zero z hz
      change c • cellVolt p.1 z = 0
      rw [h1, smul_zero]

/-- A correction is determined by its values on the cells of `Z`. -/
def restrictCorr (n : ℕ) :
    corrections Z n →ₗ[ℝ] (Z → FacePlace d n → ℝ) × (Z → Terminal d n → ℝ) where
  toFun p := (fun z s => p.1.1 (z.1, s), fun z a => p.1.2 z.1 a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem volt_apply_of_notMem {p : (Contact d n → ℝ) × ((Fin d → ℤ) → Terminal d n → ℝ)}
    (hp : p ∈ corrections Z n) {x : Contact d n} (hx : x.1 ∉ Z) : p.1 x = 0 :=
  congrFun (hp.volt_eq_zero x.1 (by simpa using hx)) ⟨x.2.1, true, x.2.2⟩

theorem restrictCorr_injective : Function.Injective (restrictCorr Z n) := by
  refine fun p p' h => Subtype.ext (Prod.ext (funext fun x => ?_) (funext fun z => ?_))
  · by_cases hx : x.1 ∈ Z
    · exact congrFun (congrFun (congrArg Prod.fst h) ⟨x.1, hx⟩) x.2
    · rw [volt_apply_of_notMem Z p.2 hx, volt_apply_of_notMem Z p'.2 hx]
  · by_cases hz : z ∈ Z
    · exact congrFun (congrArg Prod.snd h) ⟨z, hz⟩
    · rw [p.2.current_eq_zero z (by simpa using hz), p'.2.current_eq_zero z (by simpa using hz)]

instance : FiniteDimensional ℝ (corrections Z n) :=
  FiniteDimensional.of_injective (restrictCorr Z n) (restrictCorr_injective Z)

/-- A basis of the corrections of the region. -/
noncomputable def corrBasis (n : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (corrections Z n))) ℝ (corrections Z n) :=
  Module.finBasis ℝ (corrections Z n)

/-- Loads on the cells of `Z` and coordinates of a correction. -/
abbrev Coords (n : ℕ) :=
  (Z → BlockVec d) × (Fin (Module.finrank ℝ (corrections Z n)) → ℝ)

/-- The correction with the given coordinates. -/
noncomputable def corrOf (n : ℕ) : (Fin (Module.finrank ℝ (corrections Z n)) → ℝ) →ₗ[ℝ]
    (Contact d n → ℝ) × ((Fin d → ℤ) → Terminal d n → ℝ) :=
  (corrections Z n).subtype.comp (corrBasis Z n).equivFun.symm.toLinearMap

theorem corrOf_mem (c : Fin (Module.finrank ℝ (corrections Z n)) → ℝ) :
    corrOf Z n c ∈ corrections Z n :=
  ((corrBasis Z n).equivFun.symm c).2

theorem exists_corrOf_eq {p : (Contact d n → ℝ) × ((Fin d → ℤ) → Terminal d n → ℝ)}
    (hp : p ∈ corrections Z n) : ∃ c, corrOf Z n c = p :=
  ⟨(corrBasis Z n).equivFun ⟨p, hp⟩, by simp [corrOf]⟩

theorem corrOf_injective : Function.Injective (corrOf (d := d) Z n) :=
  Subtype.val_injective.comp (corrBasis Z n).equivFun.symm.injective

variable {Z}

/-- The voltage of the correction on the cell `z`. -/
noncomputable def voltMap (z : Fin d → ℤ) : Coords Z n →ₗ[ℝ] (Terminal d n → ℝ) :=
  { toFun := fun v => cellVolt (corrOf Z n v.2).1 z
    map_add' := fun v w => by simp only [Prod.snd_add, map_add, Prod.fst_add]; rfl
    map_smul' := fun c v => by
      simp only [Prod.smul_snd, map_smul, Prod.smul_fst, RingHom.id_apply]; rfl }

/-- The pair of the flat load plus the correction on the cell `z`, with the scaled current. -/
noncomputable def cellPair (U : ℝ) (z : Z) :
    Coords Z n →ₗ[ℝ] (Terminal d n → ℝ) × (Terminal d n → ℝ) where
  toFun v := (cellFlatVolt (v.1 z).1 + cellVolt (corrOf Z n v.2).1 z,
    (√U)⁻¹ • (flatCurrent (v.1 z).2 + (corrOf Z n v.2).2 z))
  map_add' v w := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp only [Prod.snd_add, map_add, Prod.fst_add, Pi.add_apply, Pi.add_apply, cellVolt,
        cellFlatVolt, vecDot, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Prod.snd_add, map_add, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        flatCurrent, vecDot, add_mul, Finset.sum_add_distrib]
      ring
  map_smul' c v := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp only [Prod.smul_snd, map_smul, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cellVolt, cellFlatVolt, vecDot, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]
    · simp only [Prod.smul_snd, map_smul, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        flatCurrent, vecDot, RingHom.id_apply]
      have : ∑ i, c * (v.1 z).2 i * x.normal i = c * ∑ i, (v.1 z).2 i * x.normal i := by
        simp only [Finset.mul_sum, mul_assoc]
      rw [this]
      ring

/-- The area term of the cell `z`. -/
noncomputable def areaForm (z : Fin d → ℤ) : LinearMap.BilinForm ℝ (Coords Z n) :=
  ∑ a : Terminal d n, contactArea d n •
    (LinearMap.mul ℝ ℝ).compl₁₂ ((LinearMap.proj a).comp (voltMap z))
      ((LinearMap.proj a).comp (voltMap z))

theorem areaForm_apply (z : Fin d → ℤ) (v w : Coords Z n) :
    areaForm z v w = ∑ a, contactArea d n * (voltMap z v a * voltMap z w a) := by
  simp only [areaForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_eq_mul]
  rfl

theorem areaForm_self (z : Fin d → ℤ) (v : Coords Z n) :
    areaForm z v v = areaNormSq (voltMap z v) := by
  rw [areaForm_apply, areaNormSq]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, sq]

/-- The quadratic form of (7.3) on loads and coordinates of corrections. -/
noncomputable def costForm (U s : ℝ) (M : Z → CellMap d n) :
    LinearMap.BilinForm ℝ (Coords Z n) :=
  ∑ z : Z, ((CubeQ1.priceForm (M z)).compl₁₂ (cellPair U z) (cellPair U z) + s • areaForm z.1)

theorem costForm_apply (U s : ℝ) (M : Z → CellMap d n) (v w : Coords Z n) :
    costForm U s M v w = ∑ z : Z,
      (CubeQ1.priceForm (M z) (cellPair U z v) (cellPair U z w) + s * areaForm z.1 v w) := by
  simp only [costForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul]

theorem costForm_comm (U s : ℝ) (M : Z → CellMap d n) (v w : Coords Z n) :
    costForm U s M v w = costForm U s M w v := by
  simp only [costForm_apply, areaForm_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [CubeQ1.priceForm_comm]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ => by rw [mul_comm (voltMap z.1 v a)]))

theorem isZeroTotal_cellPair (U : ℝ) (z : Z) (v : Coords Z n) :
    IsZeroTotal (cellPair U z v).2 := by
  have h1 := WalkW10.sum_flatCurrent (n := n) (v.1 z).2
  have h2 := (corrOf_mem Z v.2).isCurrentField.1 z.1
  simp only [IsZeroTotal] at h1 h2 ⊢
  simp only [cellPair, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, h1, h2, add_zero, mul_zero]

/-- For irreducible networks the form is the cost of (7.3). -/
theorem costForm_self_eq_regionCost {U s : ℝ} {M : Z → CellMap d n}
    {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z : Z, A z = M z)
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) (v : Coords Z n) :
    costForm U s M v v =
      regionCost Z U s A v.1 (corrOf Z n v.2).1 (corrOf Z n v.2).2 := by
  rw [costForm_apply, regionCost]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← CubeQ1.price_eq_priceForm (hM z).1 (hM z).2 _ (isZeroTotal_cellPair U z v),
    areaForm_self, hA z]
  rfl

theorem costForm_nonneg {U s : ℝ} (hs : 0 ≤ s) {M : Z → CellMap d n}
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) (v : Coords Z n) :
    0 ≤ costForm U s M v v := by
  rw [costForm_apply]
  refine Finset.sum_nonneg fun z _ => add_nonneg
    (CubeQ1.priceForm_self_nonneg (hM z).1 (hM z).2 _ (isZeroTotal_cellPair U z v))
    (mul_nonneg hs ?_)
  rw [areaForm_self]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)

/-- The form is positive definite on the corrections. -/
theorem eq_zero_of_costForm_self_eq_zero {U s : ℝ} (hU : 0 < U) (hs : 0 < s)
    {M : Z → CellMap d n} (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z))
    {c : Fin (Module.finrank ℝ (corrections Z n)) → ℝ}
    (h0 : costForm U s M (0, c) (0, c) = 0) : c = 0 := by
  rw [costForm_apply] at h0
  have hp : ∀ z : Z, 0 ≤ CubeQ1.priceForm (M z) (cellPair U z (0, c)) (cellPair U z (0, c)) :=
    fun z => CubeQ1.priceForm_self_nonneg (hM z).1 (hM z).2 _ (isZeroTotal_cellPair U z _)
  have ha : ∀ z : Z, 0 ≤ areaForm z.1 ((0, c) : Coords Z n) (0, c) := fun z => by
    rw [areaForm_self]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    add_nonneg (hp z) (mul_nonneg hs.le (ha z))).1 h0
  have hvolt : ∀ z : Z, cellVolt (corrOf Z n c).1 z = 0 := by
    intro z
    have h2 := ((add_eq_zero_iff_of_nonneg (hp z) (mul_nonneg hs.le (ha z))).1
      (h1 z (Finset.mem_univ z))).2
    have h3 := (mul_eq_zero.1 h2).resolve_left hs.ne'
    rw [areaForm_self, areaNormSq] at h3
    funext a
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (contactArea_pos d n).le (sq_nonneg _)).1 h3 a (Finset.mem_univ a)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h4).resolve_left (contactArea_pos d n).ne'))
  have hcur : ∀ z : Z, (corrOf Z n c).2 z = 0 := by
    intro z
    have h2 := ((add_eq_zero_iff_of_nonneg (hp z) (mul_nonneg hs.le (ha z))).1
      (h1 z (Finset.mem_univ z))).1
    have h3 := (CubeQ1.const_of_priceForm_self_eq_zero (hM z).1 (hM z).2
      (isZeroTotal_cellPair U z _) h2).2
    have h4 : (√U)⁻¹ • (flatCurrent (0 : Vec d) + (corrOf Z n c).2 z) = 0 := h3
    have h5 : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
      funext x
      simp [flatCurrent, vecDot]
    rw [h5, zero_add, smul_eq_zero] at h4
    exact h4.resolve_left (inv_ne_zero (Real.sqrt_pos.2 hU).ne')
  apply corrOf_injective Z
  rw [map_zero]
  refine Prod.ext (funext fun x => ?_) (funext fun z => ?_)
  · by_cases hx : x.1 ∈ Z
    · exact congrFun (hvolt ⟨x.1, hx⟩) ⟨x.2.1, true, x.2.2⟩
    · exact volt_apply_of_notMem Z (corrOf_mem Z c) hx
  · by_cases hz : z ∈ Z
    · exact hcur ⟨z, hz⟩
    · exact (corrOf_mem Z c).current_eq_zero z (by simpa using hz)

/-! ## The normal equations -/

/-- The matrix of the form on the corrections. -/
noncomputable def gram (U s : ℝ) (M : Z → CellMap d n) :
    Matrix (Fin (Module.finrank ℝ (corrections Z n)))
      (Fin (Module.finrank ℝ (corrections Z n))) ℝ :=
  Matrix.of fun j k => costForm U s M (0, Pi.single j 1) (0, Pi.single k 1)

/-- The form is linear in the coordinates of the second correction. -/
theorem costForm_inr (U s : ℝ) (M : Z → CellMap d n) (v : Coords Z n)
    (c : Fin (Module.finrank ℝ (corrections Z n)) → ℝ) :
    costForm U s M v (0, c) = ∑ j, c j * costForm U s M v (0, Pi.single j 1) := by
  have h : ((costForm U s M v).comp (LinearMap.inr ℝ _ _)) c =
      ∑ j, c j • (costForm U s M v).comp (LinearMap.inr ℝ _ _) (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' c]
    rw [map_sum]
    simp only [map_smul]
  simpa only [LinearMap.comp_apply, LinearMap.inr_apply, smul_eq_mul] using h

theorem isUnit_det_gram {U s : ℝ} (hU : 0 < U) (hs : 0 < s) {M : Z → CellMap d n}
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) : IsUnit (gram U s M).det := by
  have key : ∀ c, gram U s M *ᵥ c = 0 → c = 0 := by
    intro c hc
    refine eq_zero_of_costForm_self_eq_zero hU hs hM ?_
    rw [costForm_inr]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : costForm U s M (0, c) (0, Pi.single j 1) = (gram U s M *ᵥ c) j := by
      rw [costForm_comm, costForm_inr]
      simp only [mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
    rw [h1, hc, Pi.zero_apply, mul_zero]
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  exact fun v w h => sub_eq_zero.1 (key _ (by rw [mulVec_sub]; exact sub_eq_zero.2 h))

/-- The coordinates of the minimizer, linear in the loads. -/
noncomputable def solCoeff (U s : ℝ) (M : Z → CellMap d n) :
    (Z → BlockVec d) →ₗ[ℝ] (Fin (Module.finrank ℝ (corrections Z n)) → ℝ) :=
  -(Matrix.mulVecLin (gram U s M)⁻¹).comp
    (LinearMap.pi fun k => (costForm U s M (0, Pi.single k 1)).comp (LinearMap.inl ℝ _ _))

theorem costForm_sol_eq_zero {U s : ℝ} (hU : 0 < U) (hs : 0 < s) {M : Z → CellMap d n}
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) (D : Z → BlockVec d)
    (c : Fin (Module.finrank ℝ (corrections Z n)) → ℝ) :
    costForm U s M (D, solCoeff U s M D) (0, c) = 0 := by
  rw [costForm_inr]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : gram U s M *ᵥ solCoeff U s M D =
      -fun k => costForm U s M (0, Pi.single k 1) (D, 0) := by
    have : solCoeff U s M D =
        -((gram U s M)⁻¹ *ᵥ fun k => costForm U s M (0, Pi.single k 1) (D, 0)) := rfl
    rw [this, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_gram hU hs hM),
      one_mulVec]
  have h2 := congrFun h1 j
  have h3 : (D, solCoeff U s M D) = ((D, 0) : Coords Z n) + (0, solCoeff U s M D) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have h4 : costForm U s M (0, Pi.single j 1) (0, solCoeff U s M D) =
      (gram U s M *ᵥ solCoeff U s M D) j := by
    rw [costForm_inr]
    simp only [mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
  rw [costForm_comm, h3, map_add, h4, h2, Pi.neg_apply, add_neg_cancel, mul_zero]

/-- The cost of a correction is that of the minimizer plus the form of the difference. -/
theorem costForm_eq_add {U s : ℝ} (hU : 0 < U) (hs : 0 < s) {M : Z → CellMap d n}
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) (D : Z → BlockVec d)
    (c : Fin (Module.finrank ℝ (corrections Z n)) → ℝ) :
    costForm U s M (D, c) (D, c) =
      costForm U s M (D, solCoeff U s M D) (D, solCoeff U s M D) +
        costForm U s M (0, c - solCoeff U s M D) (0, c - solCoeff U s M D) := by
  set v : Coords Z n := (D, solCoeff U s M D) with hv
  set w : Coords Z n := (0, c - solCoeff U s M D) with hw
  have h : (D, c) = v + w := by
    rw [hv, hw, Prod.mk_add_mk, add_zero, add_sub_cancel]
  have h1 : costForm U s M v w = 0 := costForm_sol_eq_zero hU hs hM D _
  have h2 : costForm U s M w v = 0 := by rw [costForm_comm, h1]
  rw [h]
  simp only [map_add, LinearMap.add_apply, h1, h2, add_zero, zero_add]

/-! ## Measurability -/

variable {α : Type*} [MeasurableSpace α]

theorem measurable_linearMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E →ₗ[ℝ] ℝ) {u : α → E}
    (hu : Measurable u) : Measurable fun a => f (u a) :=
  f.continuous_of_finiteDimensional.measurable.comp hu

theorem measurable_costForm (U s : ℝ) {M : α → Z → CellMap d n}
    (hM : ∀ z i j, Measurable fun a => M a z i j) {v w : α → Coords Z n} (hv : Measurable v)
    (hw : Measurable w) : Measurable fun a => costForm U s (M a) (v a) (w a) := by
  have hp1 : ∀ (z : Z) x {u : α → Coords Z n}, Measurable u →
      Measurable fun a => (cellPair U z (u a)).1 x := fun z x _ hu =>
    measurable_linearMap_comp ((LinearMap.proj x).comp ((LinearMap.fst ℝ _ _).comp
      (cellPair U z))) hu
  have hp2 : ∀ (z : Z) x {u : α → Coords Z n}, Measurable u →
      Measurable fun a => (cellPair U z (u a)).2 x := fun z x _ hu =>
    measurable_linearMap_comp ((LinearMap.proj x).comp ((LinearMap.snd ℝ _ _).comp
      (cellPair U z))) hu
  have hvolt : ∀ (z : Fin d → ℤ) x {u : α → Coords Z n}, Measurable u →
      Measurable fun a => voltMap z (u a) x := fun z x _ hu =>
    measurable_linearMap_comp ((LinearMap.proj x).comp (voltMap z)) hu
  simp only [costForm_apply, areaForm_apply]
  refine Finset.measurable_sum _ fun z _ => Measurable.add ?_ (Measurable.const_mul ?_ _)
  · exact CubeQ1.measurable_priceForm (hM z) (fun x => hp1 z x hv) (fun x => hp2 z x hv)
      (fun x => hp1 z x hw) fun x => hp2 z x hw
  · exact Finset.measurable_sum _ fun x _ => ((hvolt _ x hv).mul (hvolt _ x hw)).const_mul _

theorem measurable_solCoeff (U s : ℝ) {M : α → Z → CellMap d n}
    (hM : ∀ z i j, Measurable fun a => M a z i j) {D : α → Z → BlockVec d} (hD : Measurable D)
    (j : Fin (Module.finrank ℝ (corrections Z n))) :
    Measurable fun a => solCoeff U s (M a) (D a) j := by
  have hgram : Measurable fun a => gram U s (M a) :=
    Measurable.of_eval_matrix _ fun j k =>
      measurable_costForm U s hM measurable_const measurable_const
  have hinv : ∀ i k, Measurable fun a => (gram U s (M a))⁻¹ i k := fun _ _ =>
    (CubeQ1.measurable_matrix_inv.comp hgram).eval_matrix
  change Measurable fun a => -∑ k, (gram U s (M a))⁻¹ j k *
    costForm U s (M a) (0, Pi.single k 1) (D a, 0)
  exact (Finset.measurable_sum _ fun k _ => (hinv j k).mul
    (measurable_costForm U s hM measurable_const (hD.prodMk measurable_const))).neg

end HDHC.LocalMin
