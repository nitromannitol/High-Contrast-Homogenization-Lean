module

public import HDHC.Statements.Cell.RobinNetwork
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Defs.Network.Facts

/-!
# Helpers for `PatchTests`, `NonlinearTest`, `RobinClass`: the Robin map of a cell

The field of `CoeffSpace` is elliptic on every subset of a unit cell, the Robin map of a cell is an
irreducible network, and pairings with a network do not see constants.
-/

public section

open MeasureTheory Matrix

namespace HDHC.PatchTestsAux

variable {d : ℕ}

theorem isEllipticOn_of_subset_cell (a : CoeffSpace d) (z : Fin d → ℤ) {U : Set (Vec d)}
    (hU : MeasurableSet U) (hsub : U ⊆ (unitCell z).toBox.closedSet) :
    IsEllipticOn U a.field := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
    exact (h.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
  · obtain ⟨lam, Lam, -, -, h⟩ := a.2 (‖intVec z‖ + 1) (by positivity)
    refine ⟨lam, Lam, ?_⟩
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hU] with x hx hxU
    refine hx (mem_ball_zero_iff.2 ?_)
    have h1 : ‖x - intVec z‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      have h2 := hsub hxU i
      simp only [Cube.toBox, unitCell] at h2
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
      constructor <;> linarith [h2.1, h2.2]
    have h3 := norm_le_norm_add_norm_sub' x (intVec z)
    linarith

theorem measurableSet_boxSet (O : Box d) : MeasurableSet O.toSet := by
  have h : O.toSet = Set.univ.pi fun i => Set.Ioo (O.lo i) (O.hi i) := by
    ext x; simp [Box.toSet, Set.mem_pi]
  rw [h]
  exact MeasurableSet.univ_pi fun i => measurableSet_Ioo

theorem unitCell_nondegenerate (z : Fin d → ℤ) : (unitCell z).toBox.IsNondegenerate := fun i => by
  simp only [Cube.toBox, unitCell]; linarith

theorem isEllipticOn_cell (a : CoeffSpace d) (z : Fin d → ℤ) :
    IsEllipticOn (unitCell z).toBox.toSet a.field :=
  isEllipticOn_of_subset_cell a z (measurableSet_boxSet _)
    fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

/-- The Robin map of a cell is an irreducible network. -/
theorem robin_isNetwork (hN : RobinNetwork.Stmt) (hC : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) {n : ℕ} {Λ : CellMap d n}
    (hΛ : IsCellRobinMap a.field z Λ) : IsNetwork Λ ∧ IsIrreducible Λ := by
  have hσ : 0 < (mesh n)⁻¹ := inv_pos.2 (mesh_pos n)
  obtain ⟨h1, h2, -⟩ := (hN d (unitCell z).toBox (unitCell_nondegenerate z) a.field
    (isEllipticOn_cell a z) (Terminal d n) ((unitCell z).contacts n (mesh n)⁻¹)
    (hC d (unitCell z) one_pos n (mesh n)⁻¹ hσ).1).2 Λ hΛ
  exact ⟨h1, h2⟩

section Constants

variable {X V : Type*} [Fintype X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {P : Matrix X X ℝ}

theorem pairing_sub_const_right (hP : IsNetwork P) (g f : X → V) (m : V) :
    pairing P g (fun x => f x - m) = pairing P g f := by
  simp only [pairing, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_self]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_mul, hP.row_sum, zero_mul]

theorem pairing_const_right (hP : IsNetwork P) (g : X → V) (m : V) :
    pairing P g (fun _ => m) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_mul, hP.row_sum, zero_mul]

theorem energy_sub_const (hP : IsNetwork P) (f : X → V) (m : V) :
    energy P (fun x => f x - m) = energy P f := by
  rw [hP.energy_eq, hP.energy_eq]; simp

end Constants

end HDHC.PatchTestsAux
