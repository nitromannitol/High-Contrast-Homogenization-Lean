module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Proofs.Exterior.CutTransfer.Companion
public import HDHC.Proofs.Exterior.CutTransfer.Field
public import HDHC.Proofs.Exterior.Neighborhood
import HDHC.Proofs.Exterior.CutExists.Flat

/-!
# The field at level one near the gaps

Helpers for nodes E44 and E45. On the gaps and the collars the field of a cut, multiplied by `√U`,
agrees with a network field at level one, `ExtG.oneField`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC.ExtG

variable {d n : ℕ}

theorem sqrt_flatMap {U : ℝ} (hU : 1 ≤ U) : √U • flatMap d n U = flatMap d n 1 := by
  have h : √U ≠ 0 := (Real.sqrt_pos.2 (zero_lt_one.trans_le hU)).ne'
  rw [flatMap_eq, flatMap_eq, smul_smul, mul_inv_cancel₀ h, Real.sqrt_one, inv_one]

section Cut

variable {S : Type} [MeasurableSpace S] {D : ThinData n S}

open Classical in
/-- `√U D_0` in the gaps and `√U D_C` on all other cells. -/
noncomputable def oneField (C : ThinCut D) (x : Sample 4 S) (z : Fin 4 → ℤ) :
    CellMap 4 n :=
  if z ∈ D.gaps C.lam C.r₀ then √D.F.U • flatMap 4 n D.F.U else √D.F.U • D.companion (x z)

variable (C : ThinCut D) (x : Sample 4 S)

theorem field_companion {z : Fin 4 → ℤ} (h : z ∉ D.gaps C.lam C.r₀)
    (h' : z ∈ latticeNbhd C.r₁ (D.gaps C.lam C.r₀)) :
    C.field (C.restrict x) z = D.companion (x z) := by
  rw [ThinCut.field, dite_eq_right h, ite_eq_left h', ThinCut.restrict]

theorem field_far {z : Fin 4 → ℤ} (h' : z ∉ latticeNbhd C.r₁ (D.gaps C.lam C.r₀)) :
    C.field (C.restrict x) z = D.env.field x z := by
  have h : z ∉ D.gaps C.lam C.r₀ := fun h => h' (ExtF.subset_nbhd _ _ h)
  rw [ThinCut.field, dite_eq_right h, ite_eq_right h', ThinCut.restrict, WalkEnv.field]

theorem oneField_eq {z : Fin 4 → ℤ} (h' : z ∈ latticeNbhd C.r₁ (D.gaps C.lam C.r₀)) :
    oneField C x z = √D.F.U • C.field (C.restrict x) z := by
  by_cases h : z ∈ D.gaps C.lam C.r₀
  · rw [oneField, ite_eq_left h, ThinCut.field, dite_eq_left h]
  · rw [oneField, ite_eq_right h, field_companion C x h h']

/-- `√U D` is a network field at level one, with the weights of the cut. -/
theorem isNetworkField_oneField {c κ κ' : ℝ} (hU : 1 ≤ D.F.U)
    (hflat : IsRegularCellMap 1 c 1 (flatMap 4 n 1))
    (hx : ∀ z, IsLevelOnePair D.F.U c (D.V.weight (x z)) κ (D.env.map (x z)) (D.companion (x z)))
    {c' : ℝ} (hC : IsNetworkField D.F.U c' κ' (C.field (C.restrict x)) (C.weights (C.restrict x))) :
    IsNetworkField 1 c (max 1 κ) (oneField C x) (C.weights (C.restrict x)) := by
  refine ⟨le_rfl, hC.one_le_H, fun z => ?_, fun z a => ?_⟩
  · by_cases h : z ∈ D.gaps C.lam C.r₀
    · rw [oneField, ite_eq_left h, ThinCut.weights, dite_eq_left h, sqrt_flatMap hU]
      exact hflat
    · rw [oneField, ite_eq_right h, ThinCut.weights, dite_eq_right h]
      exact (hx z).regular
  · have hω := (contactArea_pos 4 n).le
    by_cases h : z ∈ D.gaps C.lam C.r₀
    · rw [oneField, ite_eq_left h, sqrt_flatMap hU]
      exact (flatMap_diag_le le_rfl a).trans (le_mul_of_one_le_left hω (le_max_left _ _))
    · rw [oneField, ite_eq_right h]
      exact ((hx z).rate_le a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hω)

end Cut

end HDHC.ExtG
