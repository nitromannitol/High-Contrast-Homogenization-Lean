module

public import HDHC.Defs.Walk.Record
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numbers of the induction in three dimensions, and the interiors of the grid boxes -/

@[expose] public section

namespace HDHC

noncomputable section

/-- `c_β = (β - 1/2)² / β`. -/
def threeGap (β : ℝ) : ℝ := (β - 1 / 2) ^ 2 / β

/-- `ρ = c_β / 64`; the side of the grid is `l = ⌈U^{1/2 + ρ}⌉`. -/
def threeRho (β : ℝ) : ℝ := threeGap β / 64

/-- `κ = ρ / 40 = (β - 1/2)² / (2560 β)`; the first time is `T_* U^κ`. -/
def threeKappa (β : ℝ) : ℝ := threeRho β / 40

/-- `η = κ / (10⁵ (h + 10))` with `h = m₀ + 4`, for the derivative order `m₀`. -/
def threeEta (β : ℝ) (m₀ : ℕ) : ℝ := threeKappa β / (10 ^ 5 * (m₀ + 14))

/-- The side `l = ⌈U^{1/2 + ρ}⌉` of the grid. -/
def threeSide (β U : ℝ) : ℕ := ⌈U ^ (1 / 2 + threeRho β)⌉₊

/-- The interior `B_j` of side `l - 1` of the box `j` of the grid of side `l` with the phase `b`:
one layer is removed in each direction. -/
def gridInterior {d : ℕ} (l : ℕ) (b j : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {z | ∀ i, l * j i + b i ≤ z i ∧ z i < l * j i + b i + (l - 1)}

end

end HDHC
