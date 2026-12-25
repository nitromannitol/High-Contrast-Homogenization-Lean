module

public import HDHC.Bridge.Descendants
public import HDHC.Bridge.ScaleMoments
public import HDHC.Proofs.Foundation.CellWeightMoments
public import HDHC.Proofs.Foundation.FiniteResponse
public import HDHC.Proofs.Foundation.LengthBound
public import HDHC.Proofs.Foundation.MeanSubadditive
public import HDHC.Proofs.Foundation.NormalizedBound
public import HDHC.Proofs.Foundation.ReferenceContrastGeOne
public import HDHC.Proofs.Foundation.ResponseDilation
public import HDHC.Proofs.Foundation.ResponseMeasurable
public import HDHC.Proofs.Foundation.ResponseRescaling
public import HDHC.Statements.Foundation.Check

/-!
# The foundation without open hypotheses

The conditional theorems of the foundation are applied to the proofs of their hypotheses. As a
result each main upper bound follows from its bound on `Θ_L` alone.
-/

public section

namespace HDHC

variable {d : ℕ}

/-- A descendant of a descendant is a descendant. -/
theorem IsTriadicDescendant.trans {Q R T : Cube d} (h : IsTriadicDescendant Q R)
    (h' : IsTriadicDescendant R T) : IsTriadicDescendant Q T := by
  induction h' with
  | refl => exact h
  | third _ e ih => exact ih.third e

theorem MeanSubadditive.proof : MeanSubadditive.Stmt :=
  MeanSubadditive.proof_of ResponseMeasurable.proof

theorem FiniteResponse.proof : FiniteResponse.Stmt :=
  FiniteResponse.proof_of ResponseMeasurable.proof CellWeightMoments.proof

theorem NormalizedBound.proof : NormalizedBound.Stmt :=
  NormalizedBound.proof_of ResponseRescaling.proof

theorem NormalizedBoundAE.proof : NormalizedBoundAE.Stmt :=
  NormalizedBoundAE_of NormalizedBound.proof CellWeightMoments.proof

theorem DescendantDilation.proof : DescendantDilation.Stmt :=
  DescendantDilation_of ResponseDilation.proof

/-- The upper bound for `d ≥ 4` from its bound on `Θ_L`. -/
theorem UpperBoundHigh.proof_of (h : ContrastBoundHigh.Stmt) : UpperBoundHigh.Stmt :=
  UpperBoundHigh.of_contrastBound h FiniteResponse.proof LengthBound.proof
    ReferenceContrastGeOne.proof

/-- The upper bound for `d = 2` from its bound on `Θ_L`. -/
theorem UpperBoundPlane.proof_of (h : ContrastBoundPlane.Stmt) : UpperBoundPlane.Stmt :=
  UpperBoundPlane.of_contrastBound h FiniteResponse.proof LengthBound.proof
    ReferenceContrastGeOne.proof

/-- The upper bound for `d = 3` from its bound on `Θ_L`. -/
theorem UpperBoundThree.proof_of (h : ContrastBoundThree.Stmt) : UpperBoundThree.Stmt :=
  UpperBoundThree.of_contrastBound h FiniteResponse.proof LengthBound.proof
    ReferenceContrastGeOne.proof

end HDHC
