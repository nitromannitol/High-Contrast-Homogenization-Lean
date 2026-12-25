module

public import HDHC.Statements.Compact.FirstDecay
public import HDHC.Statements.Walk.EnvironmentTranspose
public import HDHC.Statements.Walk.LimitVoltage

/-!
# DEC from Lemma 6.2
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

theorem firstDecay_of (hlim : LimitVoltage.Stmt) (ht : EnvironmentTranspose.Stmt) :
    FirstDecay.Stmt := by
  intro d a hd ha ha1 s θ₀ hθ
  obtain ⟨σ, δ₁, hσ, -, hδ, hδ1, hlim⟩ := hlim d a hd ha ha1
  obtain ⟨c, ks, hlim⟩ := hlim s θ₀ hθ
  refine ⟨ks, fun k hk => ?_⟩
  obtain ⟨cw, c₄, hlim⟩ := hlim k hk
  refine ⟨max 2 (max c c₄), δ₁, cw, hδ, hδ1, fun n S _ _ E K U hK hU hE hm T₀ hT hT' => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have hKU : (1 : ℝ) ≤ 2 * K * U := by nlinarith
  have h3 : (3 : ℝ) ≤ (2 * K) ^ max 2 (max c c₄) := by
    calc (3 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have hcc : (2 * K) ^ c ≤ (2 * K) ^ max 2 (max c c₄) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  have h4 : (2 * K * U) ^ c₄ ≤ (2 * K * U) ^ max 2 (max c c₄) :=
    Real.rpow_le_rpow_of_exponent_le hKU ((le_max_right _ _).trans (le_max_right _ _))
  have key : ∀ E' : WalkEnv d n S, E'.IsEnvironment s K U → E'.HasAdmissibleMass s U →
      ∀ p, ∃ u, IsDecayVoltage E' K U T₀ a (max 2 (max c c₄)) δ₁ cw p u := by
    intro E' hE' hm' p
    obtain ⟨u, hu⟩ := hlim n S E' K U hK hU hE' hm' p T₀ hT hT'
    refine ⟨u, hu.isSolution, hu.energy_lt_top, fun j => (hu.energy_le j).trans ?_,
      fun j => (hu.decay j).trans ?_, hu.slope_le.trans ?_,
      fun a' r δ k h1 h2 => hu.weighted a' r δ k h1 (h2.trans hσ),
      fun h0 => (hu.higher h0).trans ?_⟩
    · gcongr
      simpa using ENNReal.ofReal_le_ofReal h3
    · gcongr
      have h5 : (2 : ℝ) ^ (-(σ * j)) ≤ 2 ^ (-(a * j)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (neg_le_neg (mul_le_mul_of_nonneg_right hσ.le (Nat.cast_nonneg j)))
      have h6 : (0 : ℝ) < 2 ^ (-(a * j)) := by positivity
      nlinarith
    · gcongr
    · exact ENNReal.ofReal_le_ofReal h4
  rintro E' (rfl | rfl)
  · exact key _ hE hm
  · exact key _ (ht d n s S E K U hE).1 ((ht d n s S E K U hE).2 hm)

end HDHC
