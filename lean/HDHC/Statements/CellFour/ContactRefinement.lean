module

public import HDHC.Defs.Cell.RefinedFields

/-!
# Refining the contacts for a fixed solution

Node D-refine. A descendant `D` of side `s` is brought to the cell at the origin by `dilateCoeff`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Let `div 𝐚 ∇u_i = 0` in the cell, `g` the trace of `u`, `z_e` the averages of `g` over the
squares of side `e = 3^{-k}`, `u_e` the forward extension of `z_e` with trace `g_e`, and `Λ_e` the
Robin map at mesh `e`. As `e → 0`: `u_e → u` in `H¹`, `e⁻¹ ∫ |z_e - g_e|² → 0`, and `⟨W(·, z_e),
Λ_e z_e⟩ → ∫ ∇[W(y, u)] : 𝐚 ∇u` for smooth `W` of linear growth; for `W(y, a) = a` this is the
convergence of the energies. -/
def ContactRefinement.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (a : CoeffField d), IsEllipticOn (unitCell (0 : Fin d → ℤ)).toSet a →
    ∀ (m : ℕ) (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
      (g : Fin m → Vec d → ℝ), (∀ i, IsWeakSolution a (u i)) →
      (∀ i, IsTrace (unitCell 0).toBox (u i) (g i)) →
    ∀ (Λ : ∀ k, CellMap d k), (∀ k, IsCellRobinMap a 0 (Λ k)) →
    ∀ (z : ∀ k, Terminal d k → Volt m), (∀ k x i, z k x i =
      ((unitCell 0).toBox.surface.real ((unitCell 0).square x))⁻¹ *
        ∫ y in (unitCell 0).square x, g i y ∂(unitCell 0).toBox.surface) →
    ∀ (ue : ℕ → Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
      (ge : ℕ → Fin m → Vec d → ℝ),
      (∀ k i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts k (mesh k)⁻¹) a
        (fun x => z k x i) (ue k i) (ge k i)) →
      (∀ i, TendstoH1 (fun k => ue k i) (u i)) ∧
      (∀ i, Filter.Tendsto (fun k => ∑ x : Terminal d k, (mesh k)⁻¹ *
        ∫ y in (unitCell 0).square x, (z k x i - ge k i y) ^ 2 ∂(unitCell 0).toBox.surface)
          Filter.atTop (nhds 0)) ∧
      (∀ (W : Vec d → Volt m → Volt m) (l₀ l₁ : ℝ), IsSmoothMap W →
        (∀ i, HasLinearGrowth (closedCell d) l₀ l₁ fun x b => W x b i) →
          Filter.Tendsto (fun k => pairing (Λ k) (fun x => W x.point (z k x)) (z k)) Filter.atTop
            (nhds (∫ x in (unitCell (0 : Fin d → ℤ)).toSet, testDensity a W u x))) ∧
      Filter.Tendsto (fun k => energy (Λ k) (z k)) Filter.atTop
        (nhds (gradEnergy (unitCell (0 : Fin d → ℤ)).toSet a u))

end HDHC
