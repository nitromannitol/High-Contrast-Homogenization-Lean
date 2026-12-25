module

public import HDHC.Defs.Network.Class
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The linear conditions behind one change of contrast

These definitions belong to the proof of P4.1(iii) only; the statement of the result does not use
them.

A directed cycle is replaced by a permutation `σ` of the terminals. Its map `permNetwork σ` sends
`f` to `f - f ∘ σ`. A simple directed cycle is the case of a cyclic permutation, and every
permutation is a product of disjoint cycles.
-/

@[expose] public section

namespace HDHC

noncomputable section

/-- The network of a permutation: `f ↦ f - f ∘ σ`. -/
def permNetwork {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) :
    Matrix X X ℝ := 1 - Equiv.Perm.permMatrix ℝ σ

/-- The data of one condition (15): voltages `z`, `f`, a test function `G` and the number `δ`. -/
structure ReductionTest (d n m : ℕ) where
  z : Terminal d n → Volt m
  f : Terminal d n → Volt m
  G : Vec d → Volt m → Volt m
  δ : ℝ

namespace ReductionTest

variable {d n m : ℕ}

/-- The data allowed in (15): centered voltages and test functions with voltage Lipschitz constant
`1/4`. In the proof `κ = (B₁ λ)⁻¹`. -/
structure IsAdmissible (κ : ℝ) (D : ReductionTest d n m) : Prop where
  mean_z : areaMean D.z = 0
  mean_f : areaMean D.f = 0
  nonneg : 0 ≤ D.δ
  isTest : IsTestFunction κ (1 / 4) D.δ D.G

/-- The part of (15) without `T`, with the right side moved to the left:
`32 E_P(z) + t ⟨f, P z⟩ + δ² - b ‖f‖²_ω`. In the proof `t = λ/ρ` and `b = B₁⁻¹`. -/
def bias (P : CellMap d n) (t b : ℝ) (D : ReductionTest d n m) : ℝ :=
  32 * energy P D.z + t * pairing P D.f D.z + D.δ ^ 2 - b * areaNormSq D.f

/-- The voltage `f + z + G(·, f)`, against which `T f` is tested. -/
def source (D : ReductionTest d n m) (x : Terminal d n) : Volt m :=
  D.f x + D.z x + D.G x.point (D.f x)

/-- The part of (15) with `T`: `E_T(f) + ⟨z + G(·, f), T f⟩`. It is linear in `T`. -/
def load (D : ReductionTest d n m) (T : CellMap d n) : ℝ := pairing T D.source D.f

end ReductionTest

end

end HDHC
