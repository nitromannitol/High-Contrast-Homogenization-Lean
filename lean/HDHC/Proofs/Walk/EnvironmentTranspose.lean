module

public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Statements.Walk.EnvironmentTranspose

/-!
# The environment of the reversed walk

Target `EnvironmentTranspose.Stmt`.

The speed mass of the transposed environment is the same: the two families of plates change their
roles. The same holds for the data of an admissible mass.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace HDHC

private theorem speedMass_transpose {d n k : ℕ} {c : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (h : IsSpeedMass c k A H m) :
    IsSpeedMass c k (fun z => (A z)ᵀ) H m where
  area_le := h.area_le
  mass_le := h.mass_le
  plates := h.plates_transpose
  plates_transpose := by
    simp only [transpose_transpose]
    exact h.plates

private theorem admissible_transpose {d n N : ℕ} {U c : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {D : MassData d n N} (hD : D.IsAdmissible U c A H) :
    ∃ D' : MassData d n N, D'.IsAdmissible U c (fun z => (A z)ᵀ) H ∧ D'.mass = D.mass := by
  refine ⟨⟨fun α z z' => (D.map α z z')ᵀ, D.plateT, D.plate, D.base⟩, ?_, ?_⟩
  · exact
      { plateMap := fun α z z' => (hD.plateMap α z z').transpose
        plate := hD.plateT
        plateT := fun α z => by simpa only [transpose_transpose] using hD.plate α z
        actual := fun z => by
          obtain ⟨α, hα⟩ := hD.actual z
          exact ⟨α, fun z' hz' => congrArg Matrix.transpose (hα z' hz')⟩
        base_nonneg := hD.base_nonneg
        base_sum_le := hD.base_sum_le
        companion := fun α z z' => (hD.companion α z z').transpose
        base_le := fun z v => by
          rw [localNormSq, energy_transpose]
          exact hD.base_le z v }
  · funext y
    simp only [MassData.mass, transpose_transpose]
    congr 3
    funext z
    exact Finset.sum_congr rfl fun α _ => add_comm _ _

theorem EnvironmentTranspose.proof : EnvironmentTranspose.Stmt := by
  intro d n s S _ E K U h
  refine ⟨?_, fun hm => ?_⟩
  · exact
      { isProbabilityMeasure := h.isProbabilityMeasure
        stationary := h.stationary
        rangeDependent := h.rangeDependent
        measurable_map := fun a b => h.measurable_map b a
        measurable_weight := h.measurable_weight
        isNetworkField := by
          filter_upwards [h.isNetworkField] with x hx
          exact hx.transpose
        moment := h.moment
        measurable_mass := h.measurable_mass
        mass_shift := h.mass_shift
        mass_local := h.mass_local
        isSpeedMass := by
          filter_upwards [h.isSpeedMass] with x hx
          exact speedMass_transpose hx }
  · filter_upwards [hm] with x ⟨D, hD, hmass⟩
    obtain ⟨D', hD', heq⟩ := admissible_transpose hD
    exact ⟨D', hD', hmass.trans heq.symm⟩

end HDHC
