module

public import HDHC.Defs.Three.Change

/-!
# The corrected test and its price

1. First part.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC17, steps 0 and 1. On a good event the test is given by corrected data `Y x` with the
following properties: the representation (th:repr) for every slope; the price in any set of cells is
at most the sum of the deterministic numbers `p⁰` over its enlargement, (th:price); the sum of the
costs, which include the adjoint solution, is at most `(2K)^C T^δ B_F`; and for two samples in the
event whose maps and masses agree off `D` the data agree off the enlargement of `D`. This is
`IsLoadFamily.congr_sample`. The last clause but one controls the masses and the weights in a region
that is chosen after `G`.

For a mass test `l = k = 0` and `g = r`; for a unit test `Y` is the test plus the correction C2 at
the level `U`, and `g = y / t`. The case in which the test vanishes at all cells is treated first,
with `Y = 0`: only otherwise is the support of the load near `z₀`. The bounds of C3a are used with
the time `T_* = U S_U²`; the left side decreases in the time. The good event may depend on the test.
-/
def CorrectedObservation.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ (s : WalkConst) (c E M M' δ : ℝ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' → 0 < δ →
    ∃ G : ℝ, 0 ≤ G ∧ ∀ w₀ M₂ : ℝ, 0 < w₀ → 0 < M₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := (2 * K * F.U) ^ M
      ∀ t : ℝ, F.U * r ^ 2 ≤ t → t ≤ T → ∀ (side : Bool) (o : Observation d) (B : ℝ),
        F.IsTest side (m₀ + d + 2) r T t o B → ∀ z₀ : Fin d → ℤ,
        o.SupportedIn (latticeBall z₀ (T ^ M')) →
        let W := F.sideEnv V m κ₀ side
        let Γ := (2 * K) ^ G • F.L β e E K
        ∃ (good : Set (Sample d S)) (Y : Sample d S → CorrectedData d n)
          (p₀ : (Fin d → ℤ) → ℝ≥0∞) (B₀ : Finset (Fin d → ℤ)),
          MeasurableSet good ∧
          (∀ z, Measurable fun x => (Y x).cost κ₀ F.U t (W.field x) (m x) z) ∧
          V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
          ∑' z, p₀ z ≤ lossFactor K T C δ * ENNReal.ofReal B ∧
          (∀ x ∈ good,
            (∀ z, IsZeroTotal ((Y x).k z)) ∧
            (∀ z ∉ B₀, (Y x).l z = 0 ∧ (Y x).k z = 0 ∧ ∀ a, (Y x).g (z, a) = 0) ∧
            (∀ p, W.observe F.U p t o x =
              ∑ z ∈ B₀, (Y x).term F.U (W.field x) (m x) (W.volt p t x) (W.corr p t x) z) ∧
            (∀ Q : Set (Fin d → ℤ),
              ∑' z : Q, ENNReal.ofReal ((Y x).price F.U t (W.field x) (m x) z) ≤
                lossFactor K T C δ * ∑' z : enlargeCells Γ Q, p₀ z) ∧
            ∑' z, ENNReal.ofReal ((Y x).cost κ₀ F.U t (W.field x) (m x) z) ≤
              lossFactor K T C δ * ENNReal.ofReal B ∧
            ∀ z ∈ latticeBall z₀ (T ^ M₂), faceSum z (m x) ≤ (2 * K) ^ C * T ^ δ ∧
              V.weight (x z) ≤ (2 * K) ^ C * T ^ δ) ∧
          ∀ x₁ ∈ good, ∀ x₂ ∈ good, ∀ D : Set (Fin d → ℤ),
            ContainsChanges D (F.field x₁) (F.field x₂) (m x₁) (m x₂) → ∀ z ∉ enlargeCells Γ D,
              (Y x₁).l z = (Y x₂).l z ∧ (Y x₁).k z = (Y x₂).k z ∧
              ∀ a, (Y x₁).g (z, a) = (Y x₂).g (z, a)

end HDHC
