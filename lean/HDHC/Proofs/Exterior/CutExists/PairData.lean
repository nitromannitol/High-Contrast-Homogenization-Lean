module

public import HDHC.Defs.Exterior.NodalClass
public import HDHC.Proofs.Exterior.PairEnvironment.Mass

/-!
# The data of the mass (5.4) with all assignments, for one sample

Helpers of the target `CutExists.Stmt`: for given plates the data of `PairEnvironment` are a plate
mass for every field that takes each cell from one of the two maps, and their mass is the pair mass
of the two fields.
-/

public section

open Matrix

namespace HDHC.ExtG

open HDHC.X9

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- The data of all assignments are a plate mass for the field that uses the second map on the
cells of `K` and the first map elsewhere. -/
theorem isPlateMass_pairData {N : ℕ} (σ : Fin N → PlateAssignment d) (hσ : ∀ α, ∃ i, σ i = α)
    (A D : S → CellMap d n) (h hT : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ)
    (x : Sample d S) (hp : ∀ α z, IsPlate (globalNet (pairField A D α z x)) z (h α z x))
    (hpT : ∀ α z, IsPlate (globalNet fun c => (pairField A D α z x c)ᵀ) z (hT α z x))
    (K : Set (Fin d → ℤ)) [DecidablePred (· ∈ K)] (H : (Fin d → ℤ) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hH : ∀ z, 0 ≤ H z)
    (hm : ∀ z, IsPlateMap (c * H z ^ c) (A (x z)) ∧ IsPlateMap (c * H z ^ c) (D (x z))) :
    (pairData σ A D h hT x).IsPlateMass c (fun z => if z ∈ K then D (x z) else A (x z)) H := by
  refine
    { plateMap := fun α z z' =>
        pairField_cases (IsPlateMap (c * H z' ^ c)) (σ α) z x z' (hm z').1 (hm z').2
      plate := fun α z => hp (σ α) z
      plateT := fun α z => hpT (σ α) z
      actual := fun z => ?_
      base_nonneg := fun _ _ => le_rfl
      base_sum_le := fun z => ?_ }
  · obtain ⟨i, hi⟩ := hσ fun w => decide (z + w.1 ∈ K)
    refine ⟨i, fun z' hz' => ?_⟩
    have hmem : z' - z ∈ latticeBox (100 * d + 1) (0 : Fin d → ℤ) := by
      simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hz' ⊢
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := hz'.1 j
        simp only [Pi.zero_apply, Pi.sub_apply]
        omega
      · have := hz'.2 j
        simp only [Pi.zero_apply, Pi.sub_apply]
        omega
    have hz : z + (z' - z) = z' := add_sub_cancel z z'
    change assignedMap (fun c => A (x c)) (fun c => D (x c)) (σ i) z z' = _
    unfold assignedMap
    rw [dite_eq_left hmem, hi]
    simp only [hz, decide_eq_true_eq]
  · change ∑ _a : Terminal d n, (0 : ℝ) ≤ _
    rw [Finset.sum_const_zero]
    exact mul_nonneg hc (Real.rpow_nonneg (hH z) _)

omit [MeasurableSpace S] in
/-- The mass of the data of all assignments, listed by `Fintype.equivFin`, is the pair mass. -/
theorem isPairMass_pairData (σ : Fin (assignmentCount d) → PlateAssignment d)
    (hσ : σ = (Fintype.equivFin (PlateAssignment d)).symm) (A D : S → CellMap d n)
    (h hT : PlateAssignment d → (Fin d → ℤ) → Sample d S → Contact d n → ℝ)
    (x : Sample d S) (hp : ∀ α z, IsPlate (globalNet (pairField A D α z x)) z (h α z x))
    (hpT : ∀ α z, IsPlate (globalNet fun c => (pairField A D α z x c)ᵀ) z (hT α z x)) :
    IsPairMass (fun z => A (x z)) (fun z => D (x z)) (pairData σ A D h hT x).mass := by
  refine ⟨pairData σ A D h hT x, fun α z => ?_, fun α z => hp (σ α) z, fun α z => hpT (σ α) z,
    rfl, rfl⟩
  change pairField A D (σ α) z x = _
  rw [hσ]
  rfl

end HDHC.ExtG
