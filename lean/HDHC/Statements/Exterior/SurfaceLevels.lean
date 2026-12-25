module

public import HDHC.Defs.Exterior.SurfaceLevel

/-!
# The levels of a law of coefficient fields
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- Every law with (P1)-(P3) and every `V ≤ R = 4Π` give a level `Λ_V` with the class constant `c`,
at every mesh `n ≥ 1`. The numbers `𝔟`, `c` depend on `d` and `γ` only. The data of a cell are the
Robin map and the weight `H_C`; the network is `LevelNetworks` with the path of length one or zero
and the least index `i` with `2^i ≥ c' H^{c'}`. -/
def SurfaceLevels.Stmt : Prop :=
  ∀ (d : ℕ) (γ : ℝ), 3 ≤ d → 0 ≤ γ → γ < 1 →
    ∃ (𝔟 : CompactBase) (c : ℝ), 2000 ≤ 𝔟.compare ∧ 1 ≤ c ∧
    ∀ (K : ℝ) (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (Sc : CoeffSpace d → ℝ),
      1 < K → SatisfiesP123 P E₀ γ K Ψ Sc →
      ∀ (H₀ : Mat d) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀) (V : ℝ),
        1 ≤ V → V ≤ 4 * referenceContrast E₀ → ∀ n : ℕ, 1 ≤ n →
          ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (data : CoeffSpace d → S)
            (W : CellEnv d S) (F : Level d n S),
            IsSurfaceLevel 𝔟 K c (normalizedLaw P E₀ H₀ hH₀ ht) (4 * referenceContrast E₀) V data
              W F

end HDHC
