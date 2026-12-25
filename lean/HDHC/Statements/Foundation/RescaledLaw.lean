module

public import HDHC.Defs.Foundation

/-!
# The law of the field in the units of Section 2
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The change of units `𝐚 ↦ t (𝐚 - H)` is measurable for the σ-field of every set, commutes with
integer translations, preserves (P1) and (P2), and preserves
the finiteness of `𝔼 A(Q)` and `Θ_L`. -/
def RescaledLaw.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (t : ℝ) (ht : 0 < t) (H : Mat d) (hH : IsSkewMat H),
    (∀ U : Set (Vec d), Measurable[coeffSigma d U, coeffSigma d U] (rescaleCoeff t ht H hH)) ∧
    (∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      rescaleCoeff t ht H hH (translateCoeff z a) = translateCoeff z (rescaleCoeff t ht H hH a)) ∧
    ∀ P : Measure (CoeffSpace d), IsProbabilityMeasure P →
      (IsStationaryLaw P → IsStationaryLaw (P.map (rescaleCoeff t ht H hH))) ∧
      (IsUnitRangeLaw P → IsUnitRangeLaw (P.map (rescaleCoeff t ht H hH))) ∧
      (∀ Q : Cube d, 0 < Q.side → HasFiniteResponse P Q.toSet →
        HasFiniteResponse (P.map (rescaleCoeff t ht H hH)) Q.toSet) ∧
      ∀ L : ℕ, 0 < L → HasFiniteResponse P (centeredCube d L).toSet →
        sampleContrast (P.map (rescaleCoeff t ht H hH)) L = sampleContrast P L

end HDHC
