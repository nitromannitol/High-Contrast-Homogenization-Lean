module

public import HDHC.Defs.Walk.Chain
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Equilibrium functions

The finite problem in the proof of (5.2).
-/

@[expose] public section

open scoped ENNReal NNReal

namespace HDHC

/-- On an infinite network on which only constants have zero energy, for finite sets `D ⊆ D₀` there
is exactly one `h` with `h = 1` on `D`, `h = 0` off `D₀` and `𝖠h = 0` on `D₀ \ D`. It has `0 ≤ h ≤
1` and `h 𝖠h ≥ 0`. For a measurable family of networks it is a measurable function of the parameter.
-/
def EquilibriumFunction.Stmt : Prop :=
  ∀ (ι V Ω : Type) [Countable ι] [Countable V] [Infinite V] [MeasurableSpace Ω]
    (L : Ω → RateNetwork ι V), (∀ ω, (L ω).IsRegular) →
    (∀ ω (v : V → ℝ), (L ω).energySum v = 0 → ∀ x y, v x = v y) →
    (∀ c x y, Measurable fun ω => (L ω).rate c x y) →
    ∀ D D₀ : Set V, D ⊆ D₀ → D₀.Finite →
      ∃ h : Ω → V → ℝ, (∀ x, Measurable fun ω => h ω x) ∧ ∀ ω,
        ((∀ x ∈ D, h ω x = 1) ∧ (∀ x ∉ D₀, h ω x = 0) ∧ ∀ x ∈ D₀ \ D, (L ω).op (h ω) x = 0) ∧
        (∀ g : V → ℝ, (∀ x ∈ D, g x = 1) → (∀ x ∉ D₀, g x = 0) →
          (∀ x ∈ D₀ \ D, (L ω).op g x = 0) → g = h ω) ∧
        ∀ x, 0 ≤ h ω x ∧ h ω x ≤ 1 ∧ 0 ≤ h ω x * (L ω).op (h ω) x

end HDHC
