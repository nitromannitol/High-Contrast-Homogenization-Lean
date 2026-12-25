module

public import HDHC.Defs.Walk.Observation

/-!
# The multilinear interpolation of a voltage
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

/-- (6.8): on the closed cell `C_z`, `𝓟v` differs from the area mean `b` of `v` over `𝒯_{N_2(z)}` by
at most `c H^c (U E^{(2)}(v))^{1/2}`, with the same bound for its Lipschitz constant and for the
area norm of `v - b`; and `|𝓟v| ≤ c(d) ‖v‖_{m, N_2(z)}` if `m ≥ ω`. Also `𝓟f = f` for affine `f`,
and `0 ≤ χ ≤ 1` with `χ = 1` on the closed cells of `O`, `χ = 0` on the closed cells off `N_1(O)`,
and a Lipschitz bound. -/
def InterpolationBounds.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c₀ : ℝ,
    (∀ (n : ℕ) (p y : Vec d) (e : ℝ),
      interp (fun x : Contact d n => vecDot p x.point + e) y = vecDot p y + e) ∧
    (∀ (O : Set (Fin d → ℤ)) (y : Vec d), 0 ≤ cellCutoff O y ∧ cellCutoff O y ≤ 1 ∧
      (∀ z, y - intVec z ∈ closedCell d →
        (z ∈ O → cellCutoff O y = 1) ∧ (z ∉ latticeNbhd 1 O → cellCutoff O y = 0)) ∧
      ∀ y', |cellCutoff O y - cellCutoff O y'| ≤ c₀ * eucDist y y') ∧
    (∀ (n : ℕ) (m v : Contact d n → ℝ), (∀ x, contactArea d n ≤ m x) →
      ∀ z y, y - intVec z ∈ closedCell d →
        |interp v y| ≤ c₀ * √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m x * v x ^ 2)) ∧
    ∀ c₁ : ℝ, 1 ≤ c₁ → ∃ c : ℝ, 1 ≤ c ∧
      ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
        IsNetworkField U c₁ κ₀ A H → ∀ (v : Contact d n → ℝ) (z : Fin d → ℤ) (h : ℝ),
          WeightBound H 2 z h →
          let b := boxMean (latticeBox 2 z) v
          let e := c * h ^ c * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v)
          (∀ y, y - intVec z ∈ closedCell d → |interp v y - b| ≤ e ∧
            ∀ y', y' - intVec z ∈ closedCell d →
              |interp v y - interp v y'| ≤ e * eucDist y y') ∧
          √(areaNormSq fun a => cellVolt v z a - b) ≤ e

end HDHC
