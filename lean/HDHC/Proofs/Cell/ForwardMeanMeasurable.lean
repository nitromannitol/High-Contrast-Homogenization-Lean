module

public import HDHC.Bridge.Descendants
public import HDHC.Proofs.Cell.RobinMeasurable
public import HDHC.Statements.Cell.ForwardMeanMeasurable

/-!
# `HDHC.ForwardMeanMeasurable.Stmt`: the means of the forward extension are measurable

The mean over `D` is a continuous function of the solution in `H¹(C_0)`, and the solution in `C_z`
is that of `C_0` for the translated field.

Hypotheses as in `RobinMeasurable.proof_of`.
-/

public section

open MeasureTheory

namespace HDHC

namespace C3

variable {d : ℕ}

theorem toSet_subset_of_isTriadicDescendant {Q D : Cube d} (h : IsTriadicDescendant Q D)
    (hQ : 0 < Q.side) : D.toSet ⊆ Q.toSet := by
  induction h with
  | refl => exact subset_rfl
  | @third R h e ih =>
    intro x hx
    refine ih fun i => ?_
    have hR := h.side_pos hQ
    have h1 := hx i
    have h2 : ((e i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (e i).2
    have h3 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Cube.third] at h1
    have h4 := mul_le_mul_of_nonneg_right h2 (div_nonneg hR.le zero_le_three)
    have h5 := mul_nonneg h3 (div_nonneg hR.le zero_le_three)
    constructor <;> linarith only [h1.1, h1.2, h4, h5]

/-- The mean over a subset of `O` is a continuous function on `H¹(O)`. -/
theorem continuous_volumeAverage_val {O : Box d} {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUO : U ⊆ O.toSet) :
    Continuous fun z : H1Space O.toSet => volumeAverage U (val z).toFun := by
  have : IsFiniteMeasure (volume.restrict O.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 O.volume_ne_top⟩
  have h : ∀ z : H1Space O.toSet, ∫ x in U, (val z).toFun x =
      inner ℝ (indicatorConstLp 2 (μ := volume.restrict O.toSet) hU (measure_ne_top _ _)
        (1 : ℝ)) z.1.fst := by
    intro z
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_restrict_of_subset hUO, val_toFun]
  have hfst : Continuous fun z : H1Space O.toSet => z.1.fst :=
    (WithLp.prod_continuous_ofLp 2 _ _).fst.comp continuous_subtype_val
  unfold volumeAverage
  simp only [h]
  exact continuous_const.mul (continuous_const.inner hfst)

end C3

open C3

theorem ForwardMeanMeasurable.proof_of (hC : CellContacts.Stmt) (hE : TraceExists.Stmt)
    (hU : TraceUnique.Stmt) (hF : ForwardExtension.Stmt) : ForwardMeanMeasurable.Stmt := by
  intro d _ n f D hD
  have hO := isNondegenerate_cell0 d
  have h𝒦 := isValid_contacts0 hC d n
  obtain ⟨T⟩ := nonempty_traceData (cell0 d) hO hE hU
  obtain ⟨sol, hsol, hm⟩ := exists_measurable_solution hC T f
  have hsub : D.toSet ⊆ (cell0 d).toSet :=
    toSet_subset_of_isTriadicDescendant hD one_pos
  refine ⟨fun a => volumeAverage D.toSet (val (sol a)).toFun,
    hm _ (continuous_volumeAverage_val D.measurableSet hsub), fun a z u g h => ?_⟩
  set v : Vec d := intVec z with hv
  -- move the extension in `C_z` back to `C_0`
  have key : ∀ (O : Box d) (𝒦 : ContactSystem d (Terminal d n)),
      O = shiftBox (unitCell z).toBox (-v) →
      𝒦 = shiftContacts ((unitCell z).contacts n (mesh n)⁻¹) (-v) →
      ∃ w : H1Function O.toSet, IsForwardExtension O 𝒦 (fun y => a.field (y - -v)) f w
        (fun y => g (y - -v)) ∧ ∀ y, w.toFun y = u.toFun (y - -v) := by
    rintro O 𝒦 rfl rfl
    have hsh : ∃ w : H1Function (shiftBox (unitCell z).toBox (-v)).toSet,
        (∀ y, w.toFun y = u.toFun (y - -v)) ∧ ∀ y, w.grad y = u.grad (y - -v) :=
      exists_shift_h1 (O := (unitCell z).toBox) u (-v)
    obtain ⟨w, h1, h2⟩ := hsh
    exact ⟨w, isForwardExtension_shift h h1 h2, h1⟩
  have hbox : cell0 d = shiftBox (unitCell z).toBox (-v) := by
    rw [toBox_unitCell, shiftBox_neg]
  have hcon : contacts0 d n = shiftContacts ((unitCell z).contacts n (mesh n)⁻¹) (-v) := by
    rw [contacts_unitCell]
    refine congrArg (fun p => ContactSystem.mk p (contacts0 d n).cond) (funext fun x => ?_)
    ext y
    change y ∈ (contacts0 d n).patch x ↔ y - -v - v ∈ (contacts0 d n).patch x
    rw [sub_neg_eq_add, add_sub_cancel_right]
  obtain ⟨w, hw, hwu⟩ := key _ _ hbox hcon
  have hfield : (fun y => a.field (y - -v)) =ᵐ[volume] (translateCoeff z a).field := by
    filter_upwards [translateField_ae z a.1] with y hy
    change _ = translateField z a.1 y
    rw [hy, sub_neg_eq_add]
    rfl
  have hw' := isForwardExtension_congr_coeff (ae_restrict_of_ae hfield) hw
  have huniq := (((hF d (cell0 d) hO _ (isEllipticOn_field (translateCoeff z a) _) _ _ h𝒦 f).2
    w _ hw').1 _ _ (hsol (translateCoeff z a))).1
  have hset : (D.affineImage (intVec z) 1).toSet = (shiftBox D.toBox v).toSet := by
    have : (D.affineImage (intVec z) 1).toBox = shiftBox D.toBox v := by
      ext i <;> simp [Cube.toBox, Cube.affineImage, shiftBox, hv] <;> ring
    rw [← Cube.toBox_toSet, this]
  have hvol : volume (shiftBox D.toBox v).toSet = volume D.toSet := by
    have he : (shiftBox D.toBox v).toSet = (fun y => y - v) ⁻¹' D.toSet := by
      ext y
      exact mem_shiftBox_toSet
    rw [he]
    exact (measurePreserving_sub_right (volume : Measure (Vec d)) v).measure_preimage
      D.measurableSet.nullMeasurableSet
  have hint : ∫ y in (shiftBox D.toBox v).toSet, u.toFun y =
      ∫ x in D.toSet, (val (sol (translateCoeff z a))).toFun x := by
    rw [setIntegral_shiftBox]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huniq] with x hx
    rw [← hx, hwu, sub_neg_eq_add]
  unfold volumeAverage
  rw [hset, hvol, hint]

end HDHC
