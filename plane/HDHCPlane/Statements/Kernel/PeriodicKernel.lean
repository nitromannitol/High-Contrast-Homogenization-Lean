import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:kernel` (iii): the periodized kernel

Part.

Inputs: GaussKernel.
-/

open MeasureTheory

namespace HDHC.Plane

/-- S15 (iii). There are numerical constants `c₀ ∈ (0, 1)` and `C` with
`c₀ ≤ ∑_{n ∈ ℤ²} g_t(x + n) ≤ C` for `t ≥ 1`. -/
def PeriodicKernel.Stmt : Prop :=
  ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ t : ℝ, 1 ≤ t → ∀ x,
    Summable (fun n : Fin 2 → ℤ => gauss q t (x + intVec n)) ∧
    c₀ ≤ ∑' n : Fin 2 → ℤ, gauss q t (x + intVec n) ∧
    ∑' n : Fin 2 → ℤ, gauss q t (x + intVec n) ≤ C

end HDHC.Plane
