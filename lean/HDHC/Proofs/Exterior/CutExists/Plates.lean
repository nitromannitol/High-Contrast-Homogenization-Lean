module

public import HDHC.Defs.Exterior.NodalClass
import HDHC.Proofs.Walk.EquilibriumFunction
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.PlateVoltage
import HDHC.Proofs.Walk.PairMass.Network

/-!
# The plates of an irreducible field are unique, so the pair mass is determined

Helper of the target `CutExists.Stmt`: far from the gaps the modified mass is the mass of the
statement, because both are (5.4) for the same maps.
-/

public section

open Matrix MeasureTheory

namespace HDHC.ExtG

open HDHC.W3 HDHC.WalkW5

variable {d n : ℕ}

/-- A field of irreducible networks has only one plate at a given center. -/
theorem plate_unique (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n} (hnet : ∀ c, IsNetwork (A c))
    (hirr : ∀ c, IsIrreducible (A c)) {z : Fin d → ℤ} {g g' : Contact d n → ℝ}
    (hg : IsPlate (globalNet A) z g) (hg' : IsPlate (globalNet A) z g') : g = g' := by
  have := infinite_contact (n := n) hd
  have h10 : (10 : ℝ) * d < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith only [this]
  set E : Set (Contact d n) := {p | ‖p.point - intVec z‖ ≤ 10 * d} with hE
  set E₀ : Set (Contact d n) := {p | ‖p.point - intVec z‖ < 100 * d} with hE₀
  have hfin : E₀.Finite :=
    (finite_contacts_dist z (100 * d)).subset fun x (hx : _ < _) => hx.le
  obtain ⟨u, -, hu⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) Unit
    (fun _ => globalNet A) (fun _ => isRegular_globalNet hnet)
    (fun _ => globalNet_const_of_energy hd hnet hirr) (fun _ _ _ => measurable_const) E E₀
    (fun x (hx : _ ≤ _) => lt_of_le_of_lt hx h10) hfin
  have key : ∀ w, IsPlate (globalNet A) z w → w = u () := fun w hw =>
    (hu ()).2.1 w hw.one (fun p hp => hw.zero p (not_lt.1 hp))
      fun p hp => hw.harmonic p (not_le.1 hp.2) hp.1
  rw [key g hg, key g' hg']

/-- Two masses (5.4) with all assignments for the same two irreducible fields are equal. -/
theorem pairMass_unique (hd : 1 ≤ d) {A D : (Fin d → ℤ) → CellMap d n}
    (hA : ∀ c, IsNetwork (A c) ∧ IsIrreducible (A c))
    (hD : ∀ c, IsNetwork (D c) ∧ IsIrreducible (D c)) {m m' : Contact d n → ℝ}
    (h : IsPairMass A D m) (h' : IsPairMass A D m') : m = m' := by
  obtain ⟨M, hmap, hp, hpT, hb, rfl⟩ := h
  obtain ⟨M', hmap', hp', hpT', hb', rfl⟩ := h'
  have hM : M.map = M'.map := funext fun α => funext fun z => by rw [hmap, hmap']
  have hgood : ∀ α z c, IsNetwork (M.map α z c) ∧ IsIrreducible (M.map α z c) := by
    intro α z c
    rw [hmap]
    unfold assignedMap
    split_ifs
    exacts [hD c, hA c, hA c]
  have h1 : M.plate = M'.plate := funext fun α => funext fun z => by
    refine plate_unique hd (fun c => (hgood α z c).1) (fun c => (hgood α z c).2) (hp α z) ?_
    rw [hM]
    exact hp' α z
  have h2 : M.plateT = M'.plateT := funext fun α => funext fun z => by
    refine plate_unique hd (fun c => (hgood α z c).1.transpose)
      (fun c => (hgood α z c).2.transpose) (hpT α z) ?_
    rw [hM]
    exact hpT' α z
  funext x
  unfold MassData.mass
  rw [hM, h1, h2, hb, hb']

end HDHC.ExtG
