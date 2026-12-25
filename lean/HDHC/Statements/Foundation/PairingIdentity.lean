module

public import HDHC.Defs.Foundation

/-!
# The `𝕁`-pairing of compatible pairs
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- A pair `X = (p + ∇u, q + F)` with the data `b = (p, q)` of (1.1) and a compatible pair `Y`
on `Q` satisfy `∫_Q X · 𝕁 Y = b · 𝕁 ∫_Q Y`. The integrals exist. -/
def PairingIdentity.Stmt : Prop :=
  ∀ (d : ℕ) [NeZero d] (Q : Cube d), 0 < Q.side → ∀ (b : BlockVec d) (u : H10Function Q.toSet)
    (F : Vec d → Vec d), IsSolenoidalZeroNormalTrace Q.toSet F →
    ∀ Y : Vec d → BlockVec d, IsCompatiblePair Q.toSet Y →
      IsCompatiblePair Q.toSet (fun x => (b.1 + u.grad x, b.2 + F x)) ∧
      IntegrableOn (fun x => blockVecDot (b.1 + u.grad x, b.2 + F x) (swapPair (Y x))) Q.toSet ∧
      IntegrableOn Y Q.toSet ∧
      ∫ x in Q.toSet, blockVecDot (b.1 + u.grad x, b.2 + F x) (swapPair (Y x)) =
        blockVecDot b (swapPair (∫ x in Q.toSet, Y x))

end HDHC
