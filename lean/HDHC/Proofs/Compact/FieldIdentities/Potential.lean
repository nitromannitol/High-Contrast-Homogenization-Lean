module

public import HDHC.Defs.Compact.Fields
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Compact.FieldRegularity.Interp
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The potential of a voltage: shifts and measurability

Used for node C4, parts 1 and 2. A lattice shift of a voltage, up to a constant, shifts its
potential up to a constant, and the gradient of the potential is jointly measurable in the sample
and the point.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace HDHC

variable {d n : ℕ}

namespace PairFields

open FieldInterp

/-! ## The values at the corners -/

/-- `φ`, where `a · x + φ` is the voltage `v`. -/
noncomputable def corrector (a : Vec d) (v : Contact d n → ℝ) : Contact d n → ℝ :=
  fun y => v y - vecDot a y.point

/-- The value of `𝓟v` at the corner `q`. -/
noncomputable def cornerValue (v : Contact d n → ℝ) (q : Fin d → ℤ) : ℝ :=
  (2 ^ d : ℝ)⁻¹ * ∑ z ∈ cornerCells q, areaMean (cellVolt v z)

theorem potential_eq (a : Vec d) (v : Contact d n → ℝ) :
    potential a v = cornerInterp (cornerValue (corrector a v)) := rfl

theorem areaMean_add_const (hd : 1 ≤ d) (f : Terminal d n → ℝ) (κ : ℝ) :
    areaMean (fun a => f a + κ) = areaMean f + κ := by
  have h2 : (2 * (d : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  simp only [areaMean, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_contactArea]
  rw [inv_mul_cancel_left₀ h2]

theorem card_cornerCells (q : Fin d → ℤ) : (cornerCells q).card = 2 ^ d := by
  rw [cornerCells, Pi.card_Icc]
  simp

theorem cornerCells_add (q w : Fin d → ℤ) :
    cornerCells (q + w) = (cornerCells q).map (Equiv.addRight w).toEmbedding := by
  ext z
  simp only [Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, cornerCells,
    Finset.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.neg_apply]
  constructor <;> intro h <;>
    exact ⟨fun i => by have := h.1 i; omega, fun i => by have := h.2 i; omega⟩

theorem glue_add (z w : Fin d → ℤ) (a : Terminal d n) :
    glue (z + w) a = shiftContact w (glue z a) := by
  unfold glue shiftContact
  split_ifs
  · rfl
  · simp [sub_add_eq_add_sub]

theorem point_shiftContact (w : Fin d → ℤ) (y : Contact d n) :
    (shiftContact w y).point = y.point + intVec w := by
  funext i
  simp only [Contact.point, shiftContact, Pi.add_apply, intVec, Int.cast_add]
  ring

/-- A shift of a voltage up to a constant shifts the potential up to a constant. -/
theorem potential_shift (hd : 1 ≤ d) (a : Vec d) (w : Fin d → ℤ) {v v' : Contact d n → ℝ}
    {κ : ℝ} (h : ∀ y, v' y = v (shiftContact w y) + κ) :
    ∃ κ' : ℝ, ∀ y, potential a v' y = potential a v (y + intVec w) + κ' := by
  set κ' := κ + vecDot a (intVec w) with hκ
  have hc : ∀ y, corrector a v' y = corrector a v (shiftContact w y) + κ' := by
    intro y
    simp only [corrector, h, point_shiftContact, hκ, vecDot, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have hf : ∀ q, cornerValue (corrector a v') q = cornerValue (corrector a v) (q + w) + κ' := by
    intro q
    have h1 : ∀ z, areaMean (cellVolt (corrector a v') z) =
        areaMean (cellVolt (corrector a v) (z + w)) + κ' := by
      intro z
      rw [← areaMean_add_const hd]
      congr 1
      funext b
      simp only [cellVolt, hc, glue_add]
    simp only [cornerValue, h1, Finset.sum_add_distrib, Finset.sum_const, card_cornerCells,
      nsmul_eq_mul, cornerCells_add, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    rw [mul_add, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨κ', fun y => ?_⟩
  set z : Fin d → ℤ := fun i => ⌊y i + 1 / 2⌋ with hz
  have hy : y - intVec z ∈ closedCell d := by
    intro i
    have h1 := Int.floor_le (y i + 1 / 2)
    have h2 := Int.lt_floor_add_one (y i + 1 / 2)
    simp only [hz, Pi.sub_apply, intVec, abs_le]
    constructor <;> linarith
  have hy' : y + intVec w - intVec (z + w) ∈ closedCell d := by
    have e : y + intVec w - intVec (z + w) = y - intVec z := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply, intVec, Int.cast_add]; ring
    rw [e]; exact hy
  rw [potential_eq, potential_eq, cornerInterp_eq_cellPoly _ hy, cornerInterp_eq_cellPoly _ hy']
  have hmap : corners (z + w) = (corners z).map (Equiv.addRight w).toEmbedding := by
    ext q
    simp only [Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, mem_corners,
      Pi.add_apply, Pi.neg_apply]
    exact forall_congr' fun i => by omega
  have hw : ∀ q, cellWeight (z + w) (q + w) (y + intVec w) = cellWeight z q y := by
    intro q
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [cornerSign, Pi.add_apply, intVec, Int.cast_add]
    ring
  simp only [cellPoly, hmap, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.coe_addRight, hw, hf,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_cellWeight, one_mul]

theorem gradField_shift (hd : 1 ≤ d) (a : Vec d) (w : Fin d → ℤ) {v v' : Contact d n → ℝ}
    {κ : ℝ} (h : ∀ y, v' y = v (shiftContact w y) + κ) (y : Vec d) :
    gradField a v' y = gradField a v (y + intVec w) := by
  obtain ⟨κ', hp⟩ := potential_shift hd a w h
  have e : potential a v' = fun y => potential a v (y + intVec w) + κ' := funext hp
  funext i
  simp only [gradField, e, fderiv_add_const, fderiv_comp_add_right]

/-! ## Measurability -/

theorem measurable_cornerValue {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Contact d n → ℝ}
    (hv : ∀ y, Measurable fun x => v x y) (q : Fin d → ℤ) :
    Measurable fun x => cornerValue (v x) q := by
  unfold cornerValue areaMean cellVolt
  simp only [smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum _ fun z _ => ?_)
  exact measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul (hv _))

/-- The interpolation near the cell `w`, as a function of the corner values and the point. -/
noncomputable def patchSum (w : Fin d → ℤ) (c : nearCorners (intVec w) → ℝ) (y : Vec d) : ℝ :=
  ∑ q : nearCorners (intVec w), weight (q : Fin d → ℤ) y * c q

theorem continuous_patchSum (w : Fin d → ℤ) : Continuous (Function.uncurry (patchSum w)) := by
  unfold patchSum
  refine continuous_finsetSum _ fun q _ => ?_
  exact ((continuous_weight _).comp continuous_snd).mul ((continuous_apply q).comp continuous_fst)

theorem cornerInterp_eventuallyEq_patchSum (f : (Fin d → ℤ) → ℝ) {w : Fin d → ℤ} {y : Vec d}
    (hy : ∀ i, |y i - w i| < 1) :
    cornerInterp f =ᶠ[nhds y] patchSum w fun q => f q := by
  have hopen : IsOpen {y : Vec d | ∀ i, |y i - w i| < 1} := by
    have : {y : Vec d | ∀ i, |y i - w i| < 1} = ⋂ i, {y : Vec d | |y i - w i| < 1} := by
      ext y; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    fun_prop
  refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun y hy => ?_
  rw [cornerInterp_eq_sum_near f (y₀ := intVec w) hy]
  exact (Finset.sum_coe_sort (nearCorners (intVec w)) fun q => weight q y * f q).symm

/-- The gradient of the potential is jointly measurable in the sample and the point. -/
theorem measurable_gradField_param {Ω : Type*} [MeasurableSpace Ω] (a : Vec d)
    {v : Ω → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) :
    Measurable fun p : Ω × Vec d => gradField a (v p.1) p.2 := by
  have hc : ∀ y, Measurable fun x => corrector a (v x) y := fun y => (hv y).sub_const _
  have hcm : ∀ w : Fin d → ℤ, Measurable fun x => fun q : nearCorners (intVec w) =>
      cornerValue (corrector a (v x)) (q : Fin d → ℤ) := fun w =>
    Measurable.of_eval fun q =>
      measurable_cornerValue (v := fun x => corrector a (v x)) hc (q : Fin d → ℤ)
  have hG : ∀ w : Fin d → ℤ, Measurable fun p : Ω × Vec d => fun i => fderiv ℝ
      (patchSum w fun q => cornerValue (corrector a (v p.1)) q) p.2 (Pi.single i 1) := by
    intro w
    refine Measurable.of_eval fun i => ?_
    have h1 := measurable_fderiv_apply_const_with_param ℝ (continuous_patchSum (d := d) w)
      (Pi.single i 1)
    have h2 : Measurable fun p : Ω × Vec d =>
        ((fun q : nearCorners (intVec w) => cornerValue (corrector a (v p.1)) q), p.2) :=
      ((hcm w).comp measurable_fst).prodMk measurable_snd
    have h3 := h1.comp h2
    simp only [Function.comp_def] at h3
    exact h3
  have hcell : Measurable fun p : Ω × Vec d => fun i => ⌊p.2 i + 1 / 2⌋ :=
    Measurable.of_eval fun i =>
      Int.measurable_floor.comp (((measurable_pi_apply i).comp measurable_snd).add_const _)
  have hGc := measurable_from_prod_countable_right
    (f := fun q : (Fin d → ℤ) × (Ω × Vec d) => fun i => fderiv ℝ
      (patchSum q.1 fun r => cornerValue (corrector a (v q.2.1)) r) q.2.2 (Pi.single i 1)) hG
  have e : (fun p : Ω × Vec d => gradField a (v p.1) p.2) = fun p => fun i => fderiv ℝ
      (patchSum (fun i => ⌊p.2 i + 1 / 2⌋) fun q => cornerValue (corrector a (v p.1)) q) p.2
      (Pi.single i 1) := by
    funext p i
    have hy : ∀ i, |p.2 i - (⌊p.2 i + 1 / 2⌋ : ℝ)| < 1 := by
      intro i
      have h1 := Int.floor_le (p.2 i + 1 / 2)
      have h2 := Int.lt_floor_add_one (p.2 i + 1 / 2)
      rw [abs_lt]
      constructor <;> linarith
    have heq := cornerInterp_eventuallyEq_patchSum (cornerValue (corrector a (v p.1)))
      (w := fun i => ⌊p.2 i + 1 / 2⌋) (y := p.2) hy
    exact congrArg (fun T : Vec d →L[ℝ] ℝ => T (Pi.single i 1)) (heq.fderiv_eq (𝕜 := ℝ))
  rw [e]
  have h4 := hGc.comp (hcell.prodMk measurable_id)
  simp only [Function.comp_def, id_eq] at h4
  exact h4

end PairFields

end HDHC
