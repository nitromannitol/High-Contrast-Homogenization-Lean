module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Defs.Exterior.ThinBox

/-!
# The transfer of functions across the gaps
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- E44, (11.3), for a cut and `O` the cells at distance at most `k'` from the gaps, which contain
all changes of the mass. The commutators of `𝒯 = transfer O` with the two networks and masses
vanish off a neighborhood of the gaps and collars. For the network they are at most `H_*^C U^{1/4}`
times the roots of the energies, not `U^{1/2}` as in (6.9), because `𝖠'` is at level one where the
cutoff is not zero; so the collars must be wide. The number `h` is a bound for the weights near
`z`. Inputs: `LevelOneCompanion`, (4.2) at level one, (6.8). -/
def CutTransfer.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∀ (c : ℝ) (k' : ℕ), 1 ≤ c → ∃ (R₁ ρ : ℕ) (B : ℝ), 1 ≤ B ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∀ C : ThinCut D, 2 ≤ C.r₀ → R₁ ≤ C.r₁ → IsCut c k' C →
        ∀ᵐ x ∂D.V.law, ∀ (y a : Contact 4 n → ℝ) (z : Fin 4 → ℤ) (h : ℝ),
          (∀ z' ∈ latticeBox ρ z, D.V.weight (x z') ≤ h) →
          let O := latticeNbhd k' (D.gaps C.lam C.r₀)
          let A := D.env.field x
          let A' := C.field (C.restrict x)
          let m' := C.mass (C.restrict x)
          let E := fun v => ∑ z' ∈ latticeBox ρ z, cellE A z' v
          let E' := fun v => ∑ z' ∈ latticeBox ρ z, cellE A' z' v
          let N := fun (m : Contact 4 n → ℝ) v =>
            ∑ z' ∈ latticeBox ρ z, faceSum z' fun i => m i * v i ^ 2
          |transferCell O A' A z y a| ≤ B * h ^ B * D.F.U ^ (1 / 4 : ℝ) * √(E y * E' a) ∧
          |transferCell O (fun i => (A' i)ᵀ) (fun i => (A i)ᵀ) z y a| ≤
            B * h ^ B * D.F.U ^ (1 / 4 : ℝ) * √(E y * E' a) ∧
          cellE A' z (transfer O y) ≤ B * h ^ B * √D.F.U * E y ∧
          |transferMass O m' (D.m x) z y a| ≤ B * h ^ B * √(N (D.m x) y * N m' a) ∧
          faceSum z (fun i => m' i * transfer O y i ^ 2) ≤ B * h ^ B * N (D.m x) y ∧
          (z ∉ latticeNbhd (C.r₁ + ρ) (D.gaps C.lam C.r₀) → transferCell O A' A z y a = 0 ∧
            transferCell O (fun i => (A' i)ᵀ) (fun i => (A i)ᵀ) z y a = 0 ∧
            transferMass O m' (D.m x) z y a = 0)

end HDHC
