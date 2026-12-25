module

public import HDHC.Statements.Compact.FirstDecay
public import HDHC.Statements.Compact.LevelDecay
public import HDHC.Statements.Compact.LevelEnvironment

/-!
# Levels with a mass, from `LevelEnvironment`
-/

@[expose] public section

namespace HDHC

/-- Every level of the class `c` has a mass and a rate bound with `IsMassLevel`. -/
theorem isMassLevel_of (h : LevelEnvironment.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 1 ≤ d)
    (hc : 1 ≤ c) : ∃ s : WalkConst,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ := by
  obtain ⟨s, h⟩ := h d 𝔟 c hd hc
  refine ⟨s, fun n S _ _ V K hn hK hV F hF => ?_⟩
  obtain ⟨m, κ₀, h1, h2⟩ := h n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  exact ⟨m, κ₀, hV, hF, h1, h2⟩

theorem levelDecay_of (h : LevelEnvironment.Stmt) (hdec : FirstDecay.Stmt) : LevelDecay.Stmt := by
  intro d 𝔟 c a θ₀ hd hc ha ha1 hθ
  obtain ⟨s, h⟩ := isMassLevel_of h d 𝔟 c (by omega) hc
  obtain ⟨ks, hdec⟩ := hdec d a hd ha ha1 s θ₀ hθ
  obtain ⟨C₀, δ₁, cw, h1, h2, hdec⟩ := hdec (max ks 0) (le_max_left _ _)
  refine ⟨s, 20 * max ks 0, C₀, δ₁, cw, by positivity, h1, h2,
    fun n S _ _ V K hn hK hV F hF => ?_⟩
  obtain ⟨m, κ₀, hm⟩ := h n S V K hn hK hV F hF
  have hB : (2 * K) ^ (20 * max ks 0) = ((2 * K) ^ max ks 0) ^ (20 : ℝ) := by
    rw [← Real.rpow_mul (by linarith), mul_comm 20 (max ks 0)]
  have hU : 0 ≤ F.U ^ θ₀ := Real.rpow_nonneg (by linarith [hF.one_le]) _
  refine ⟨m, κ₀, hm, hdec n S _ K F.U hK.le hF.one_le hm.environment hm.admissible _
    (by rw [hB]) ?_⟩
  rw [hB]
  have : 0 ≤ ((2 * K) ^ max ks 0) ^ (20 : ℝ) * F.U ^ θ₀ :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _) hU
  linarith

end HDHC
