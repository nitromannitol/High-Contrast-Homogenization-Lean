module

public import HDHC.Proofs.Foundation.CellWeightLocal.Weights
public import HDHC.Proofs.Foundation.ResponseMeasurable
public import HDHC.Statements.Foundation.CellWeightLocal

/-!
# `HDHC.CellWeightLocal.Stmt`: the weights `H_C` are local and stationary
-/

public section

open MeasureTheory

namespace HDHC

namespace F2

variable {d : ℕ}

private theorem affineImage_neg (Q : Cube d) (c : Vec d) :
    (Q.affineImage c 1).affineImage (-c) 1 = Q := by
  ext i <;> simp [Cube.affineImage]

/-- `H_{C_z}(𝐚) = H_{C_0}(𝐚(· + z))`. -/
theorem cellWeight_unitCell (E₀ : BlockMat d) (γ : ℝ) (z : Fin d → ℤ) (a : CoeffSpace d) :
    cellWeight E₀ γ (unitCell z) a = cellWeight E₀ γ (unitCell 0) (translateCoeff z a) := by
  have hz : (unitCell (0 : Fin d → ℤ)).affineImage (intVec z) 1 = unitCell z := by
    ext i <;> simp [unitCell, Cube.affineImage, intVec]
  have hz' : (unitCell z).affineImage (-intVec z) 1 = unitCell (0 : Fin d → ℤ) := by
    rw [← hz, affineImage_neg]
  unfold cellWeight
  congr 1
  simp only [responseMatrix_translateCoeff]
  apply le_antisymm
  · refine iSup₂_le fun Q' h => ?_
    have h' := h.affineImage (-intVec z) 1
    rw [hz'] at h'
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (Q' : Cube d)
      (_ : IsTriadicDescendant (unitCell 0) Q') => ENNReal.ofReal (Q'.side ^ γ *
        blockRelNorm (responseMatrix (Q'.affineImage (intVec z) 1).toSet a.field) E₀)) _ h')
    have := affineImage_neg Q' (-intVec z)
    rw [neg_neg] at this
    simp only [this]
    simp [Cube.affineImage]
  · refine iSup₂_le fun Q' h => ?_
    have h' := h.affineImage (intVec z) 1
    rw [hz] at h'
    refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (Q' : Cube d)
      (_ : IsTriadicDescendant (unitCell z) Q') => ENNReal.ofReal (Q'.side ^ γ *
        blockRelNorm (responseMatrix Q'.toSet a.field) E₀)) _ h')
    simp [Cube.affineImage]

/-- `H_Q` is measurable for the σ-field of the field in `Q`. -/
theorem measurable_cellWeight_local [NeZero d] (E₀ : BlockMat d) (γ : ℝ) (Q : Cube d)
    (hQ : 0 < Q.side) : Measurable[coeffSigma d Q.toSet] (cellWeight E₀ γ Q) :=
  measurable_cellWeight E₀ γ Q fun Q' h α β =>
    (ResponseMeasurable.proof d Q' (h.side_pos hQ) α β).mono
      (coeffSigma_le_of_subset (descendant_toSet_subset h hQ)) le_rfl

end F2

theorem CellWeightLocal.proof : CellWeightLocal.Stmt := fun _ _ E₀ γ =>
  ⟨F2.measurable_cellWeight_local E₀ γ, F2.cellWeight_unitCell E₀ γ⟩

end HDHC
