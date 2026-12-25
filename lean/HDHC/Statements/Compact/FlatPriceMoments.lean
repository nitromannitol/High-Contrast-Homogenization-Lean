module

public import HDHC.Defs.Compact.Minimum

/-!
# All moments of the minimum at flat price
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

/-- The competitor zero: at every radius `r` for which `r A_U` has shortest radius at least one, all
moments of the minimum are at most `C_K U 𝒢_U(b)`. -/
def FlatPriceMoments.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (c q : ℝ), 3 ≤ d → 1 ≤ c → 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ (r Γ : ℝ) (x₀ : Vec d) (θ : Vec d → ℝ) (b : BlockVec d), 0 < r → HasRadiusGE (r • F.A) 1 →
      IsCutoff (r • F.A) x₀ 0 θ →
      lqNorm q (fun x => localMin F x r x₀ θ b Γ) V.law ≤
        ENNReal.ofReal ((2 * K) ^ C * (F.U * F.form b))

end HDHC
