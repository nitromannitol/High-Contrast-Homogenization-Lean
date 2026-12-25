module

public import HDHC.Proofs.Compact.FieldBounds.Environment
public import HDHC.Proofs.Compact.FirstDecay
public import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The two continuous fields: bounds for an admissible mass

Node C4, part 3, with the hypotheses on a walk environment that `OneLevelCube.Stmt` and
`FieldMeans.Stmt` have: the mass is admissible, and `DEC` is not assumed. `DEC` is Lemma 6.2, so
`LimitVoltage.Stmt` is a hypothesis.

Main results: `WalkEnv.exists_hasDecay_of_limitVoltage`, `WalkEnv.fieldBounds_of_limitVoltage`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open PairBounds

/-- For `d ≥ 3` and an admissible mass there is a first time with `DEC`, with the exponent
`a = 1/4` and constants that depend on `d` and the walk constants only. -/
theorem WalkEnv.exists_hasDecay_of_limitVoltage (hlim : LimitVoltage.Stmt) (d : ℕ) (hd : 3 ≤ d)
    (s : WalkConst) : ∃ (C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
        ∃ T₀ : ℝ, HasDecay E K U T₀ (1 / 4) C₀ δ₁ cw := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (1 / 4 : ℝ) < min 1 (((d : ℝ) - 2) / 2) := lt_min (by norm_num) (by linarith)
  have hθ : ((d : ℝ) + 1) / (d - 2) < 5 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨ks, H⟩ := firstDecay_of hlim EnvironmentTranspose.proof d (1 / 4) hd (by norm_num) ha
    s 5 hθ
  obtain ⟨C₀, δ₁, cw, hδ, -, H⟩ := H ks le_rfl
  refine ⟨C₀, δ₁, cw, hδ, fun n S _ _ E K U hK hU hE hm => ?_⟩
  have h0 : 0 ≤ ((2 * K) ^ ks) ^ (20 : ℝ) * U ^ (5 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
      (Real.rpow_nonneg (by linarith) _)
  exact ⟨_, H n S E K U hK hU hE hm _ le_rfl (by linarith)⟩

/-- **C4.3**, (7.6), for a walk environment with an admissible mass. -/
theorem WalkEnv.fieldBounds_of_limitVoltage (hlim : LimitVoltage.Stmt) (d : ℕ) (hd : 3 ≤ d)
    (s : WalkConst) : ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ (k r₀ : ℕ) (r δ : ℝ), 0 ≤ r → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ T Km, E.IsMeanMatrix U T Km → ∀ b u₁ u₂, E.IsMinPair U T Km b u₁ u₂ →
      ∀ (j : Fin k → Fin d) (z z' : Fin d → ℤ), z' ∈ latticeBox r₀ z →
        let X : Sample d S → ℝ≥0∞ := fun x =>
          cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z) j z
        ∫⁻ x, ENNReal.ofReal (E.weight (x z') ^ r) * X x ∂E.law ≤
            lossFactor K U C δ * ENNReal.ofReal (U * (meanForm T Km b.1 b.2 / √U)) ∧
          lqNorm (p₁ / 2) X E.law ≤
            ENNReal.ofReal ((2 * K * U) ^ C) * ENNReal.ofReal (meanForm T Km b.1 b.2 / √U) := by
  obtain ⟨C₀, δ₁, cw, hδ₁, D⟩ := WalkEnv.exists_hasDecay_of_limitVoltage hlim d hd s
  obtain ⟨p₁, hp₁, H⟩ :=
    WalkEnv.fieldBounds d s (1 / 4) C₀ δ₁ cw (le_trans (by norm_num) hd) (by norm_num) hδ₁
  refine ⟨p₁, hp₁, fun ρ hρ k r₀ r δ hr hδ => ?_⟩
  obtain ⟨C, hC, H⟩ := H ρ hρ k r₀ r δ hr hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hM b u₁ u₂ hu j z z' hz' X
  obtain ⟨T₀, hdec⟩ := D n S E K U hK hU hE hm
  exact H n S E K U T₀ hK hU hE T Km hM hdec b u₁ u₂ hu j z z' hz'

end HDHC
