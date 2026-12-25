module

public import HDHC.Defs.Compact.Patches

/-!
# Random loads
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- C3c. The load `b` is random with a deterministic compact support. The hypotheses are bounds for
the means of the patch integrals by deterministic numbers `g_k`, and polynomial bounds for a higher
moment. In the latter `N_k` is the sum over the cells with center in `D_k`. The correction depends
on the power `a` of the weights and on the loss `δ`. -/
def RandomLoads.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ),
    3 ≤ d → 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ →
    CompactBound d 𝔟 E₀ β e m₀ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (N : ℕ) (A a ζ M δ : ℝ), 0 ≤ A → 1 ≤ a → 0 < ζ → 0 ≤ M →
      0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t T : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W → IsChainBelow V 𝔟.compare c N F W →
      (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t → 0 < t → F.U ≤ T →
      let L := W.L β e E K
      let h := m₀ + d + 1
      ∀ (b : Sample d S → Vec d → BlockVec d) (D : Set (Vec d)) (g : (Fin d → ℤ) → ℝ≥0∞),
        (∀ y, Measurable fun x => b x y) → IsCompact D → (∀ x, IsLoadField h (b x)) →
        (∀ x, tsupport (b x) ⊆ D) →
        (∀ k, ∫⁻ x, patchIntegral W.form L h (b x) k ∂V.law ≤ g k) →
        (∀ k, lqNorm (1 + ζ) (fun x => patchIntegral W.form L h (b x) k +
            ∑' z : {z : Fin d → ℤ | intVec z ∈ patch L k},
              ENNReal.ofReal (W.form (b x (intVec z)))) V.law ≤
          ENNReal.ofReal ((2 * K * T) ^ M) * g k) →
        ∃ (y : Sample d S → Contact d n → ℝ) (j : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
          (∀ y', Measurable fun x => y x y') ∧ (∀ z a, Measurable fun x => j x z a) ∧
          (∀ᵐ x ∂V.law, IsCorrection (⋃ k ∈ {k | ¬ Disjoint (patch L k) (tsupport (b x))},
            patchCells L ((2 * K) ^ G) k) (y x) (j x)) ∧
          ∫⁻ x, massCost V F (m x) t a x (b x) (y x) (j x) ∂V.law ≤
            lossFactor K T C δ * ∑' k, g k

end HDHC
