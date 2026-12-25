module

public import HDHC.Defs.Exterior.Trial

/-!
# The trial and the exact difference
-/

@[expose] public section


namespace HDHC

/-- E27, in one sample and for every `d ≥ 2`. The levels are `U_0 < … < U_k = V`; the data `X i` are
those of C10 for the level `U_i` with the cutoff `θ_(U_i)`; the load `(p, q)` and the bump `ρ` are
common. Then `Y⁰`, the flat pair plus the corrections of C10 with the closing (b), is admissible.
With `ξ_0 = 1 - Σ θ_i` for the flat pair and `ξ_i = θ_i - 1_{i = k}`, the difference `Y⁰ - X_V` is
the sum of the terms of all strips and of `ℛ = (-P^V Φ_V, -face P^V J_V)`. The identities are exact,
not only modulo constants. The terms of a strip vanish on the cells at distance at least `r₀` from
the support of `ξ_i`. -/
def TrialDifference.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ (n k : ℕ) (m : Fin (k + 1) → ℕ)
    (X : ∀ i, CutData d n (m i)) (ρ : Vec d → ℝ) (p q : Vec d) (z₀ : Fin d → ℤ) (L : ℕ), 1 ≤ L →
    (∀ i, (X i).IsAdmissible ∧ (X i).ρ = ρ ∧ (X i).a = p ∧ (X i).c = q) →
    (∀ i, ∀ y ∉ innerBox z₀ L r₀, (X i).θ y = 0) →
    let ξ₀ : Vec d → ℝ := fun y => 1 - ∑ i, (X i).θ y
    let ξ : Fin (k + 1) → Vec d → ℝ := fun i y => (X i).θ y - if i = Fin.last k then 1 else 0
    let Z : ∀ i, CutData d n (m i) := fun i => (X i).withCutoff (ξ i)
    let T := X (Fin.last k)
    let f : (Fin d → ℤ) → Terminal d n → ℝ := fun z a =>
      flatVolt p z a + ∑ i, cellVolt ((X i).voltage (X i).meanPot) z a
    let h : (Fin d → ℤ) → Terminal d n → ℝ := fun z a =>
      flatCurrent q a + ∑ i, (X i).current z a
    IsAdmissiblePair (cubeCells z₀ L) (p, q) f h ∧
    (∀ z a, f z a - T.v (glue z a) =
      kernelMean ρ 1 ξ₀ (intVec z + a.point) * cellFlatVolt p a + ∑ i, (Z i).stripVolt z a -
        T.meanPot (intVec z + a.point)) ∧
    (∀ z a, h z a - T.H z a =
      kernelMean ρ 1 ξ₀ (intVec z + a.point) * flatCurrent q a + ∑ i, (Z i).stripCurrent z a -
        faceFlux T.meanFlux z a) ∧
    ∀ i z, (∀ y, eucDist y (intVec z) ≤ r₀ → ξ i y = 0) →
      (Z i).stripVolt z = 0 ∧ (Z i).stripCurrent z = 0

end HDHC
