module

public import HDHC.Defs.Exterior.Class

/-!
# The time at the last lengths
-/

@[expose] public section

namespace HDHC

/-- E24d. If `m_U^+ > U^{1-θ₀}` and `U ≥ (2K)^C`, then `S_U U^{s₀/2} ≤ U^{1/2+s₀}`, and the first
time `T₀ = U S_U² U^{-δ₉/3}` of C16b, `δ₉ = ε₀/10`, as well as `U max(S_U², l²)` for `l ≤ 2
U^{1/2+s₀}`, are at most `U^{2+α}`, with `(T₀ / U^{2+α})^{1/2} ≤ U^{-α/3}`. So the first dyadic
multiple `t` of `T₀` with `t ≥ U^{2+α}` is less than `2 U^{2+α}` and is allowed in C18.2. -/
def LastTime.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 3 ≤ d → IsThreshold d 𝔟 E₀ →
    ∀ c E : ℝ, 1 ≤ c → E₀ (1 / 4) c ≤ E → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → (2 * K) ^ C ≤ F.U →
      F.U ^ (1 - Exterior.the) < opNorm F.M →
      let r := F.radius Exterior.bet (1 / 4) E K
      let T₀ := F.U * r ^ 2 * F.U ^ (-(Exterior.eps / 30))
      let τ := F.U ^ (2 + Exterior.alp)
      r * F.U ^ (Exterior.sig / 2) ≤ F.U ^ (1 / 2 + Exterior.sig) ∧ T₀ ≤ τ ∧ F.U * r ^ 2 ≤ τ ∧
        F.U * (2 * F.U ^ (1 / 2 + Exterior.sig)) ^ 2 ≤ τ ∧ √(T₀ / τ) ≤ F.U ^ (-(Exterior.alp / 3))

end HDHC
