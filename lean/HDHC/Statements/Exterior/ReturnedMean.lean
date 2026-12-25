module

public import HDHC.Defs.Exterior.Trial

/-!
# Returning the last mean, algebra
-/

@[expose] public section

open scoped ContDiff

namespace HDHC

/-- E30a, in one sample and for every `d ≥ 2`. The lengths are `2^j l`, `j = 0, 1, …`; the skew
matrix `K' j` may depend on the length. The tensor `s_j` of a band is skew, with the row divergence
`(P_{2^j l} - P_{2^{j+1} l}) J`; the band with a smooth multiplier `r` that vanishes near the
boundary of the cube and outside is a correction on the cube; and
`ℛ + Σ_{j < N} (r_j f_j, face div(r_j s_j))` is the same sum with `r_j - 1` in place of `r_j` plus
the pair `ℛ` of the length `2^N l`. The text lets `N` tend to infinity; here `N` is finite and the
last pair is priced in `BandTail`. -/
def ReturnedMean.Stmt : Prop :=
  ∀ (d n : ℕ) (ρ χ : Vec d → ℝ) (a c : Vec d) (v : Contact d n → ℝ)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (A : Mat d) (l : ℝ) (K' : ℕ → Mat d), 2 ≤ d →
    IsBump ρ → IsBump χ → IsCurrentField H → A.PosDef → 0 < l → (∀ j, IsSkewMat (K' j)) →
    let Φ := potential a v
    let J := fluxField ρ c H
    let f : ℕ → Vec d → ℝ := fun j => bandPot χ A (2 ^ j * l) Φ
    let s : ℕ → Vec d → Mat d := fun j => bandTensor χ A (2 ^ j * l) (K' j) Φ J
    let P : ℕ → Mat d := fun j => (2 ^ j * l) • A
    (∀ j, ContDiff ℝ ∞ (f j) ∧ (∀ i, ContDiff ℝ ∞ fun y => s j y i) ∧
      ∀ y, IsSkewMat (s j y) ∧
        rowDiv (s j) y = kernelMean χ (P j) J y - kernelMean χ (P (j + 1)) J y) ∧
    (∀ (j : ℕ) (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) (r : Vec d → ℝ), 0 < w → ContDiff ℝ ∞ r →
      (∀ y ∉ innerBox z₀ L w, r y = 0) →
      IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ)) (bandVolt (n := n) r (f j))
        (bandCurrent r (s j))) ∧
    ∀ (r : ℕ → Vec d → ℝ), (∀ j, ContDiff ℝ ∞ (r j)) → ∀ (N : ℕ) (z : Fin d → ℤ)
      (x : Terminal d n),
      -kernelMean χ (P 0) Φ (intVec z + x.point) +
          ∑ j ∈ Finset.range N, cellVolt (bandVolt (r j) (f j)) z x =
        ∑ j ∈ Finset.range N, cellVolt (bandVolt (fun y => r j y - 1) (f j)) z x -
          kernelMean χ (P N) Φ (intVec z + x.point) ∧
      -faceFlux (kernelMean χ (P 0) J) z x +
          ∑ j ∈ Finset.range N, bandCurrent (r j) (s j) z x =
        ∑ j ∈ Finset.range N, bandCurrent (fun y => r j y - 1) (s j) z x -
          faceFlux (kernelMean χ (P N) J) z x

end HDHC
