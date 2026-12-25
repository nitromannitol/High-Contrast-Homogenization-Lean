module

public import HDHC.Defs.Cube.Surface
public import HDHC.Defs.Exterior.Class

/-!
# A level that comes from a law of coefficient fields

The sections 5 to 9 speak about an array of cell data with a law, `CellEnv`, and about levels.
`IsSurfaceLevel` connects them with a law of fields in the units of Section 2: the data of the cell
`C_z` are one measurable function `data` of the field in this cell.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The level `F` in the environment `W` gives the maps `Λ_V` for the law `Q` of normalized fields,
with the top level `R`: the array is the image of the field, the maps at the top level are the Robin
maps, and `𝒬_R ≤ κ √(R/V) 𝒬_V`, (4.3). -/
structure IsSurfaceLevel (𝔟 : CompactBase) (K c : ℝ) (Q : Measure (CoeffSpace d)) (R V : ℝ)
    (data : CoeffSpace d → S) (W : CellEnv d S) (F : Level d n S) : Prop where
  measurable_data : Measurable[coeffSigma d (unitCell 0).toSet] data
  law_eq : W.law = Q.map fun a z => data (translateCoeff z a)
  cellEnv : IsCellEnv 𝔟 K W
  level : IsLevel W c F
  level_eq : F.U = V
  top : V = R → ∀ᵐ a ∂Q, ∀ z, IsCellRobinMap a.field z (F.net (data (translateCoeff z a)))
  price_le : ∀ᵐ a ∂Q, ∀ (z : Fin d → ℤ) (Λ : CellMap d n), IsCellRobinMap a.field z Λ →
    ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
      price Λ f h ≤ 𝔟.compare * √(R / V) * price (F.net (data (translateCoeff z a))) f h

/-- For every law with (P1)-(P3), every `V ≤ R = 4Π` and every fine mesh there is such a level, with
lower levels in the class `𝒩`. The constants `𝔟`, `c` come before the law. For `d ≥ 5`, or `d = 3`,
and the class of all levels every mesh `n ≥ 1` is allowed. -/
def HasSurfaceFamily (d : ℕ) (γ : ℝ) (𝔟 : CompactBase) (𝒩 : LevelClass d) (c : ℝ) : Prop :=
  ∀ (K : ℝ) (P : Measure (CoeffSpace d)) (E₀ : BlockMat d) (Ψ : ℝ → ℝ) (Sc : CoeffSpace d → ℝ),
    1 < K → SatisfiesP123 P E₀ γ K Ψ Sc →
    ∀ (H₀ : Mat d) (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀) (V : ℝ),
      1 ≤ V → V ≤ 4 * referenceContrast E₀ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
        ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (data : CoeffSpace d → S)
          (W : CellEnv d S) (F : Level d n S),
          IsSurfaceLevel 𝔟 K c (normalizedLaw P E₀ H₀ hH₀ ht) (4 * referenceContrast E₀) V data W
            F ∧ HasChildren 𝔟 𝒩 c W K F

end

end HDHC
