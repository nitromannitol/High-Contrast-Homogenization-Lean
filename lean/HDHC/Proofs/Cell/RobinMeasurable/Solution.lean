module

public import HDHC.Defs.Foundation
public import HDHC.Defs.SanityField
public import HDHC.Proofs.Cell.ForwardExtension.Form
public import HDHC.Proofs.Cell.RobinMeasurable.Selection
public import HDHC.Proofs.Foundation.ResponseMeasurable.Representative
public import HDHC.Statements.Cell.CellContacts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The forward extension in the unit cell is a measurable function of the field

Helper for `HDHC.RobinMeasurable.Stmt` and `HDHC.ForwardMeanMeasurable.Stmt`. The solution is taken
in `H¹(C_0)`, which does not depend on the field, and the form is measurable for `coeffSigma d C_0`
through a jointly measurable representative of the field.
-/

public section

open MeasureTheory

namespace HDHC.C3

variable {d : ℕ}

/-- A coefficient field is elliptic on every cube. -/
theorem isEllipticOn_field (a : CoeffSpace d) (Q : Cube d) :
    IsEllipticOn Q.toBox.toSet a.field := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
    exact (h.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
  · obtain ⟨lam, Lam, -, -, h⟩ := a.exists_elliptic Q
    exact ⟨lam, Lam, h⟩

theorem isNondegenerate_toBox {Q : Cube d} (hQ : 0 < Q.side) : Q.toBox.IsNondegenerate :=
  fun i => by
    change Q.center i - Q.side / 2 < Q.center i + Q.side / 2
    linarith

/-- The flux `∫_{C} ∇w · 𝐚 ∇z` over a cube is measurable for the σ-field of the field there. -/
theorem measurable_flux (Q : Cube d) (z w : H1Space Q.toBox.toSet) :
    Measurable[coeffSigma d Q.toSet] fun a : CoeffSpace d => flux a.field z w := by
  obtain ⟨M, hM, hMa⟩ := F2.exists_measurable_representative (d := d) Q.isOpen
  let _ : MeasurableSpace (CoeffSpace d) := coeffSigma d Q.toSet
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by
    rw [Measure.restrict_apply_univ, lt_top_iff_ne_top]
    exact Q.volume_ne_top⟩
  have hz : ∀ i, AEStronglyMeasurable (fun x => (val z).grad x i) (volume.restrict Q.toSet) :=
    fun i => ((val z).gradMemL2 i).aestronglyMeasurable
  have hw : ∀ i, AEStronglyMeasurable (fun x => (val w).grad x i) (volume.restrict Q.toSet) :=
    fun i => ((val w).gradMemL2 i).aestronglyMeasurable
  have h : Measurable fun p : CoeffSpace d × Vec d =>
      ∑ i, (hw i).mk _ p.2 * ∑ j, M p i j * (hz j).mk _ p.2 := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    refine ((hw i).stronglyMeasurable_mk.measurable.comp measurable_snd).mul ?_
    exact Finset.measurable_fun_sum _ fun j _ =>
      (hM i j).mul ((hz j).stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq : (fun a : CoeffSpace d => flux a.field z w) = fun a =>
      ∫ x in Q.toSet, ∑ i, (hw i).mk _ x * ∑ j, M (a, x) i j * (hz j).mk _ x := by
    funext a
    refine integral_congr_ae ?_
    filter_upwards [hMa a, ae_all_iff.2 fun i => (hz i).ae_eq_mk,
      ae_all_iff.2 fun i => (hw i).ae_eq_mk] with x hx hzx hwx
    rw [← hx]
    simp only [vecDot, matVecMul, Matrix.of_apply, ← hzx, ← hwx]
  rw [heq]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q.toSet)).measurable

/-- The unit cell `C_0` as a box. -/
noncomputable abbrev cell0 (d : ℕ) : Box d := (unitCell (0 : Fin d → ℤ)).toBox

/-- The contacts of `C_0` at mesh `3^{-n}`, with conductance `3^n`. -/
noncomputable abbrev contacts0 (d n : ℕ) : ContactSystem d (Terminal d n) :=
  (unitCell (0 : Fin d → ℤ)).contacts n (mesh n)⁻¹

theorem isNondegenerate_cell0 (d : ℕ) : (cell0 d).IsNondegenerate :=
  isNondegenerate_toBox one_pos

theorem isValid_contacts0 (hC : CellContacts.Stmt) (d n : ℕ) :
    (contacts0 d n).IsValid (cell0 d) :=
  (hC d (unitCell 0) one_pos n (mesh n)⁻¹ (by unfold mesh; positivity)).1

/-- For a fixed voltage, the forward extension in `C_0` can be chosen so that every continuous
function of it, as a point of `H¹(C_0)`, is measurable for the σ-field of the field in `C_0`. -/
theorem exists_measurable_solution [NeZero d] {n : ℕ} (hC : CellContacts.Stmt)
    (D : TraceData (cell0 d)) (f : Terminal d n → ℝ) :
    ∃ sol : CoeffSpace d → H1Space (cell0 d).toSet,
      (∀ a : CoeffSpace d, IsForwardExtension (cell0 d) (contacts0 d n) a.field f
        (val (sol a)) (D.T (sol a))) ∧
      ∀ F : H1Space (cell0 d).toSet → ℝ, Continuous F →
        Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] fun a => F (sol a) := by
  have hO := isNondegenerate_cell0 d
  have h𝒦 := isValid_contacts0 hC d n
  have ha : ∀ a : CoeffSpace d, IsEllipticOn (cell0 d).toSet a.field := fun a =>
    isEllipticOn_field a _
  set ℓ := (load (cell0 d) (contacts0 d n) f).comp D.T with hℓ
  have hco := fun a => isCoercive_form D hO h𝒦 (ha a)
  choose sol hsol using fun a => (existsUnique_of_isCoercive (hco a) ℓ).exists
  refine ⟨sol, fun a => ?_, fun F hF => ?_⟩
  · refine (isForwardExtension_iff D (ha a) f _ _).2 ⟨D.isTrace _, fun w => ?_⟩
    rw [toSpace_val]
    exact hsol a w
  · let _ : MeasurableSpace (CoeffSpace d) := coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet
    refine measurable_comp_solution (fun a => form D (contacts0 d n) a.field (ha a))
      (fun v w => ?_) hco ℓ sol hsol F hF
    simp only [form_apply]
    exact (measurable_flux _ v w).add measurable_const

end HDHC.C3
