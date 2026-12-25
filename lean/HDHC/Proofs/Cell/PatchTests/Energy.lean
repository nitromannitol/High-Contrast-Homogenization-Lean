module

public import HDHC.Statements.Cell.RobinEnergy
public import HDHC.Proofs.Cell.PatchTests.Grid
public import HDHC.Defs.SanityField

/-!
# Helpers for `PatchTests`: the energy of the cell, summed over the patches

Proof of Lemma 3.1, the bound `lim Σ_i S_i(R_N z) ≤ N S(z)`: the energy of the forward extension is
split over the patches by their bounded overlap.
-/

public section

open MeasureTheory Matrix

namespace HDHC.PatchTestsAux

variable {d n k N N' : ℕ} {z : Fin d → ℤ}

theorem integrable_dirichlet (a : CoeffSpace d) (z : Fin d → ℤ)
    (u : H1Function (unitCell z).toBox.toSet) :
    IntegrableOn (fun y => vecDot (u.grad y) (matVecMul (a.field y) (u.grad y)))
        (unitCell z).toBox.toSet ∧
      ∀ᵐ y ∂volume.restrict (unitCell z).toBox.toSet,
        0 ≤ vecDot (u.grad y) (matVecMul (a.field y) (u.grad y)) := by
  obtain ⟨hmeas, lam, Lam, hell⟩ := isEllipticOn_cell a z
  refine ⟨?_, ?_⟩
  · have e : (fun y => vecDot (u.grad y) (matVecMul (a.field y) (u.grad y))) =
        fun y => ∑ i, ∑ j, a.field y i j * (u.grad y j * u.grad y i) := by
      funext y
      simp only [vecDot, matVecMul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine Integrable.bdd_mul (c := Lam) ?_ (hmeas i j) ?_
    · exact (u.gradMemL2 j).integrable_mul (u.gradMemL2 i)
    · filter_upwards [hell] with y hy
      exact hy.abs_entry_le i j
  · filter_upwards [hell] with y hy
    refine le_trans ?_ (hy.2.2.1 (u.grad y))
    exact mul_nonneg hy.1.le (vecNormSq_nonneg _)

/-- The energy that `CutLimit` gives for the patch `O` and the data `f`, `u`, `g`. -/
@[expose] noncomputable def patchEnergy (a : CoeffSpace d) (z : Fin d → ℤ) (n : ℕ) (O : Box d)
    (f : Terminal d n → ℝ) (u : H1Function (unitCell z).toSet) (g : Vec d → ℝ) : ℝ :=
  (∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a.field y) (u.grad y))) +
    ∑ x : cutTerminals (unitCell z) n O,
      (mesh n)⁻¹ * ∫ y in (unitCell z).square x.1, (f x.1 - g y) ^ 2
        ∂(unitCell z).toBox.surface

/-- The patch energies of one voltage add up to at most `N` times its energy. -/
theorem sum_patchEnergy_le (hE : RobinEnergy.Stmt) (hC : CellContacts.Stmt) [NeZero d]
    {ι : Type*} [Fintype ι] {ψ : ι → Vec d → ℝ} {O : ι → Box d}
    (hc : IsPatchCover (unitCell z) N N' (mesh k) ψ O) (a : CoeffSpace d) {Λ : CellMap d n}
    (hΛ : IsCellRobinMap a.field z Λ) (f : Terminal d n → ℝ)
    (u : H1Function (unitCell z).toSet) (g : Vec d → ℝ)
    (hu : IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a.field
      f u g) :
    ∑ i, patchEnergy a z n (O i) f u g ≤ N * energy Λ f := by
  have hσ : 0 < (mesh n)⁻¹ := inv_pos.2 (mesh_pos n)
  obtain ⟨-, he, -⟩ := hE d (unitCell z).toBox (unitCell_nondegenerate z) a.field
    (isEllipticOn_cell a z) (Terminal d n) ((unitCell z).contacts n (mesh n)⁻¹)
    (hC d (unitCell z) one_pos n (mesh n)⁻¹ hσ).1 Λ hΛ f u g hu
  obtain ⟨hint, h0⟩ := integrable_dirichlet a z u
  rw [he, mul_add]
  simp only [patchEnergy, Finset.sum_add_distrib]
  refine add_le_add (sum_setIntegral_le hc hint h0) ?_
  exact sum_cutTerminals_le hc (f := fun x => (mesh n)⁻¹ *
      ∫ y in (unitCell z).square x, (f x - g y) ^ 2 ∂(unitCell z).toBox.surface)
    fun x => mul_nonneg hσ.le (integral_nonneg fun y => sq_nonneg _)

end HDHC.PatchTestsAux
