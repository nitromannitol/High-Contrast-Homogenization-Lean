module

public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.CellFour.DescendantTest.Growth
public import HDHC.Proofs.CellFour.DescendantTest.Mean
public import HDHC.Statements.CellFour.ContactRefinement

/-!
# A solution in the unit cell as a limit of forward extensions

Helpers for `HDHC.DescendantTest.Stmt` and `HDHC.DescendantFlux.Stmt`.
-/

@[expose] public section

open MeasureTheory Filter

namespace HDHC.CellB.DescendantTest

variable {d m : ℕ}

/-- The Robin maps and the terminal voltages at all meshes, with the limits that
`ContactRefinement.Stmt` gives. The area mean of the voltages does not depend on the mesh. -/
theorem exists_refinement (hCR : ContactRefinement.Stmt) [NeZero d] (a : CoeffSpace d)
    (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
    (hu : ∀ i, IsWeakSolution a.field (u i)) :
    ∃ (g : Fin m → Vec d → ℝ) (Λ : ∀ k, CellMap d k) (z : ∀ k, Terminal d k → Volt m),
      (∀ i, IsTrace (unitCell 0).toBox (u i) (g i)) ∧
      (∀ k, IsCellRobinMap a.field 0 (Λ k)) ∧ (∀ k, areaMean (z k) = traceMean g) ∧
      (∀ (W : Vec d → Volt m → Volt m) (l₀ l₁ : ℝ), IsSmoothMap W →
        (∀ i, HasLinearGrowth (closedCell d) l₀ l₁ fun x b => W x b i) →
          Tendsto (fun k => pairing (Λ k) (fun x => W x.point (z k x)) (z k)) atTop
            (nhds (∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, testDensity a.field W u x))) ∧
      Tendsto (fun k => energy (Λ k) (z k)) atTop
        (nhds (gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u)) := by
  have hnd := nondegenerate_unitCell (d := d)
  have hell := C6.isEllipticOn_coeff a (unitCell (0 : Fin d → ℤ)).toBox
  choose g hg using fun i => (TraceExists.proof d _ hnd).1 (u i)
  have hV := fun k => (CellContacts.proof d (unitCell 0) one_pos k _ (inv_pos.2 (mesh_pos k))).1
  choose Λ hΛ using fun k =>
    (RobinNetwork.proof d _ hnd a.field hell (Terminal d k) _ (hV k)).1.exists
  let z : ∀ k, Terminal d k → Volt m := fun k x => WithLp.toLp 2 fun i =>
    ((unitCell 0).toBox.surface.real ((unitCell 0).square x))⁻¹ *
      ∫ y in (unitCell 0).square x, g i y ∂(unitCell 0).toBox.surface
  choose ue ge hue using fun k (i : Fin m) =>
    (ForwardExtension.proof d _ hnd a.field hell (Terminal d k) _ (hV k) fun x => z k x i).1
  obtain ⟨-, -, h3, h4⟩ := hCR d a.field hell m u g hu hg Λ hΛ z (fun _ _ _ => rfl) ue ge hue
  exact ⟨g, Λ, z, hg, hΛ, fun k => areaMean_averages
    (fun i => (hg i).memL2.integrable one_le_two) fun _ _ => rfl, h3, h4⟩

end HDHC.CellB.DescendantTest
