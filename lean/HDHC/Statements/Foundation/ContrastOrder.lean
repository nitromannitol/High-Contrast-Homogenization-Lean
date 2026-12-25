module

public import HDHC.Defs.Foundation

/-!
# The contrast is monotone, homogeneous and continuous

Θ-form.
-/

@[expose] public section

namespace HDHC

/-- On symmetric positive definite matrices the contrast is increasing in the order of forms, is
homogeneous of degree two, and is continuous. -/
def ContrastOrder.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (E : BlockMat d), IsSymmetricBlockMat E → BlockPosDef E →
    (∀ F : BlockMat d, IsSymmetricBlockMat F → BlockMatLoewnerLE E F →
      blockContrast E ≤ blockContrast F) ∧
    (∀ t : ℝ, 0 < t → blockContrast (blockScale t E) = t ^ 2 * blockContrast E) ∧
    ∀ F : ℕ → BlockMat d, (∀ n, IsSymmetricBlockMat (F n)) →
      (∀ α β : BlockCoord d, Filter.Tendsto (fun n => blockMatEntry (F n) α β) Filter.atTop
        (nhds (blockMatEntry E α β))) →
      Filter.Tendsto (fun n => blockContrast (F n)) Filter.atTop (nhds (blockContrast E))

end HDHC
