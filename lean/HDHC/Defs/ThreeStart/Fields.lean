module

public import HDHC.Defs.Compact.Fields

/-!
# The continuous fields of the minimizing pair, for an environment with a mass

The objects are those of `Defs/Compact/Fields.lean`. There the network is a `Level`; here it is a
`WalkEnv`, as in the other statements of this part. `Proofs/ThreeStart/Levels.lean` contains the
passage from one to the other.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

namespace WalkEnv

variable (E : WalkEnv d n S)

/-- The two solutions `u_+`, `u_-` whose sum is the voltage of `X_U` for the load `b`, (6.20). -/
structure IsMinPair (U : ℝ) (T Km : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) : Prop where
  forward : E.IsSolution U (splitSlope T Km b.1 b.2 1) u₁
  adjoint : E.transpose.IsSolution U (splitSlope T Km b.1 b.2 (-1)) u₂

/-- `|P^χ_L F(y)|² + |P^χ_L J(y)|²` for the fields of the pair `X_U` with the load `b`. -/
def fieldSq (U : ℝ) (ρ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) (x : Sample d S) : ℝ :=
  vecNormSq (kernelMean χ L (gradField b.1 (u₁ x + u₂ x)) y) +
    vecNormSq (kernelMean χ L (fluxField ρ b.2 fun z =>
      E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z) y)

/-- `𝔼 H_z^a (|P^χ_L F(y)|² + |P^χ_L J(y)|²)`, the second moment with a power of the weight of the
cell `z` inserted. -/
def fieldMean (U : ℝ) (ρ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (χ : Vec d → ℝ) (L : Mat d) (a : ℝ) (y : Vec d) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (E.weights x z ^ a * E.fieldSq U ρ b u₁ u₂ χ L y x) ∂E.law

end WalkEnv

theorem IsKernel.mono {m m' : ℕ} (h : m ≤ m') {χ : Vec d → ℝ} (hχ : IsKernel m' χ) :
    IsKernel m χ :=
  ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.support, fun k hk => hχ.deriv_le k (hk.trans h)⟩

/-- `TAIL(ζ)` for kernels of low order contains the case of higher order. -/
theorem HasTail.mono {𝔟 : CompactBase} {h h' : ℕ} (hh : h ≤ h') {ζ c : ℝ}
    (H : HasTail d 𝔟 h ζ c) : HasTail d 𝔟 h' ζ c := by
  intro ρ hρ M₁ a hM ha
  obtain ⟨C, hC, H⟩ := H ρ hρ M₁ a hM ha
  exact ⟨C, hC, fun n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu A l χ hA hA' hl hr hχ =>
    H n S V K hn hK hV F hF b u₁ u₂ hb hu A l χ hA hA' hl hr (hχ.mono (by omega))⟩

end

end HDHC
