module

public import HDHC.Defs.Linear

/-!
# Block forms in coordinates

Helpers for the finite cube problem, node D2.8-wp: a block form as a double sum over the coordinates
of the load, the entries of a matrix built by `blockMatOf`, and the form of a scaled matrix.
-/

@[expose] public section

namespace HDHC

variable {d : ℕ}

/-- The coordinates of a load. -/
def blockCoordOf (b : BlockVec d) : BlockCoord d → ℝ := Sum.elim b.1 b.2

theorem blockForm_eq_sum (E : BlockMat d) (b : BlockVec d) :
    blockForm E b =
      ∑ α, ∑ β, blockCoordOf b α * (blockMatEntry E α β * blockCoordOf b β) := by
  simp only [blockForm, blockVecDot, blockMatVecMul, vecDot, matVecMul, Pi.add_apply, blockCoordOf,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, blockMatEntry, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  ring

theorem blockMatEntry_blockMatOf (f : BlockCoord d → BlockCoord d → ℝ) (α β : BlockCoord d) :
    blockMatEntry (blockMatOf f) α β = f α β := by
  cases α <;> cases β <;> rfl

theorem blockForm_blockScale (t : ℝ) (E : BlockMat d) (b : BlockVec d) :
    blockForm (blockScale t E) b = t * blockForm E b := by
  have h : ∀ α β, blockMatEntry (blockScale t E) α β = t * blockMatEntry E α β := by
    intro α β
    cases α <;> cases β <;> rfl
  simp only [blockForm_eq_sum, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A load is the sum of its coordinates times the basis loads. -/
theorem sum_blockCoordOf_smul_blockBasis (b : BlockVec d) :
    ∑ α, blockCoordOf b α • blockBasis α = b := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_ <;> funext i <;>
    simp [blockCoordOf, blockBasis, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

end HDHC
