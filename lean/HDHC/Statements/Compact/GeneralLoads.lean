module

public import HDHC.Defs.Compact.Patches
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Smooth loads for a general cost
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- The modes `ζ(ξ) cos(π n · ξ)` and `ζ(ξ) sin(π n · ξ)` in the coordinates `ξ = L⁻¹ (y - x_k)`. -/
noncomputable def patchMode {d : ℕ} (ζ : Vec d → ℝ) (L : Mat d) (k n : Fin d → ℤ) (i : Bool)
    (y : Vec d) : ℝ :=
  let ξ := L⁻¹ *ᵥ (y - patchCenter L k)
  ζ ξ * if i then Real.cos (Real.pi * vecDot (intVec n) ξ) else
    Real.sin (Real.pi * vecDot (intVec n) ξ)


/-- C2g. The corrections `Y_{k,n,i,j} = (y, j)` for the modes and an orthonormal basis `e_j` of
loads are given; in the uses they are the minimizers of D7. Each is a function of the networks
`net (x z)` in the region of its patch, and so is `𝖸_k(b)`. The family `𝖸` depends on them only. For
every cost that is a sum over the cells of quadratic forms `𝒬` with a moment bound for the modes
there are variables `Z_k` with (7.4). `C2` and `C3a` are instances. The last clause is the locality
of `Z_k`: it depends on the cells on which the corrections and the forms near the patch depend. -/
def GeneralLoads.Stmt : Prop :=
  ∀ (d m₀ : ℕ), 1 ≤ d → ∃ ζ : Vec d → ℝ, ContDiff ℝ ∞ ζ ∧
      tsupport ζ ⊆ ellipsoid 0 ((1 / 2 : ℝ) • 1) ∧ (∀ ξ, 0 ≤ ζ ξ ∧ ζ ξ ≤ 1) ∧
    ∀ (G : ℝ) (prof : ℝ → ℝ → ℝ), 0 ≤ G → ∃ prof' : ℝ → ℝ → ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (Q : Measure (Sample d S))
      [IsProbabilityMeasure Q] (net : S → CellMap d n) (K T : ℝ) (L : Mat d)
      (form : BlockVec d → ℝ) (e : Fin (2 * d) → BlockVec d), 1 < K → 1 ≤ T → L.PosDef → HasRadiusGE L 1 →
      (∀ r : Fin (2 * d) → ℝ, form (∑ j, r j • e j) = ∑ j, r j ^ 2) →
      let Γ := (2 * K) ^ G
      let h := m₀ + d + 1
      ∀ (y : (Fin d → ℤ) → (Fin d → ℤ) × Bool × Fin (2 * d) → Sample d S → Contact d n → ℝ)
        (j : (Fin d → ℤ) → (Fin d → ℤ) × Bool × Fin (2 * d) → Sample d S → (Fin d → ℤ) →
          Terminal d n → ℝ),
        (∀ k ν y', Measurable fun x => y k ν x y') → (∀ k ν z a, Measurable fun x => j k ν x z a) →
        (∀ k ν x, IsCorrection (patchCells L Γ k) (y k ν x) (j k ν x)) →
        (∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M) →
        (∀ k ν (x x' : Sample d S), (∀ z ∈ patchCells L Γ k, net (x z) = net (x' z)) →
          y k ν x = y k ν x' ∧ j k ν x = j k ν x') →
        ∃ Y : LoadFamily d n S, IsLoadFamily Q net L Γ h Y ∧
          ∀ 𝒬 : Sample d S → (Fin d → ℤ) → QuadraticForm ℝ
              (((Terminal d n → ℝ) × (Terminal d n → ℝ)) × (Terminal d n → ℝ) × (Terminal d n → ℝ)),
          (∀ z X, Measurable fun x => 𝒬 x z X) →
          (∀ x z X, IsZeroTotal X.1.2 → IsZeroTotal X.2.2 → 0 ≤ 𝒬 x z X) →
          let cost : Sample d S → (Vec d → BlockVec d) → (Contact d n → ℝ) →
              ((Fin d → ℤ) → Terminal d n → ℝ) → ℝ≥0∞ := fun x b y' j' =>
            ∑' z, ENNReal.ofReal (𝒬 x z ((cellFlatVolt (b (intVec z)).1,
              flatCurrent (b (intVec z)).2), cellVolt y' z, j' z))
          (∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∀ k n', lqNorm q (fun x => (volume (ellipsoid 0 L))⁻¹ *
              ∑ i, ∑ l, cost x (fun y' => patchMode ζ L k n' i y' • e l) (y k (n', i, l) x)
                (j k (n', i, l) x)) Q ≤
            lossFactor K T (prof q δ) δ * ENNReal.ofReal ((1 + (latticeSize n' : ℝ)) ^ (2 * m₀))) →
          ∃ Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞, IsTameFamily Q prof' K T Z ∧
            HasLoadBound Q form L h Y Z cost ∧
            ∀ (k : Fin d → ℤ) (x x' : Sample d S),
              (∀ ν, y k ν x = y k ν x' ∧ j k ν x = j k ν x') →
              (∀ z ∈ patchCells L Γ k ∪ cellsMeeting (patch L k), 𝒬 x z = 𝒬 x' z) → Z k x = Z k x'

end HDHC
