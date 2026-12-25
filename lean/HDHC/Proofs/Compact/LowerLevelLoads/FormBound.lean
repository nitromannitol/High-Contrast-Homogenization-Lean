module

public import HDHC.Proofs.Walk.Closing
public import HDHC.Statements.Compact.LevelEnvironment
public import HDHC.Statements.ThreeStart.StartSolutions

/-!
# The Euclidean length of a load against the form of its level

Helper of `LowerLevelLoads.Stmt` (node C3a), of use wherever a load is normalized by the form
`𝒢_U` of a level: the lower bound of (6.22), from `MeanComparison` for the environment of the level.
The environment is `LevelEnvironment.Stmt`, and the solutions are `StartSolutions.Stmt`; both are
hypotheses.
-/

public section

open MeasureTheory Matrix

namespace HDHC.LoadK6

/-- `|p|² + |q|² ≤ (2K)^κ U 𝒢_U(p, q)`, with `κ` depending on `d`, `𝔟`, `c` only. -/
theorem exists_level_normSq_le (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c) : ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → ∀ b : BlockVec d,
      vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ κ * F.U * F.form b := by
  obtain ⟨s, hs⟩ := hlev d 𝔟 c (by omega) hc
  obtain ⟨c₀, hc₀⟩ := hsol d s hd
  obtain ⟨κ, hκ⟩ := MeanComparison.proof d s c₀ (by omega)
  refine ⟨max κ 0, le_max_right _ _, fun n S _ _ V K hn hK hV F hF b => ?_⟩
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have hU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have hsols := hc₀ n S _ K F.U hK.le hF.one_le hE hm
  have h := hF.isMeanMatrix
  have hmean : (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km :=
    ⟨h.posDef, h.skew, h.current, h.current_transpose, by
      rintro E' (rfl | rfl) p u hu
      · exact h.energy _ (Or.inl rfl) p u hu
      · exact h.energy _ (Or.inr rfl) p u hu⟩
  have h1 := ((hκ n S _ K F.U hK.le hF.one_le hE hsols F.T F.Km hmean).1 b.1 b.2).1
  change (2 * K) ^ (-κ) * (vecNormSq b.1 + vecNormSq b.2) / F.U ≤ F.form b at h1
  have h2K : 0 < 2 * K := by linarith
  have h2K1 : 1 ≤ 2 * K := by linarith
  set X := vecNormSq b.1 + vecNormSq b.2 with hX
  have hX0 : 0 ≤ X := by
    have : ∀ w : Vec d, 0 ≤ vecNormSq w := fun w => by
      simp only [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    exact add_nonneg (this _) (this _)
  have hf : 0 ≤ F.form b :=
    le_trans (div_nonneg (mul_nonneg (Real.rpow_nonneg h2K.le _) hX0) hU.le) h1
  rw [div_le_iff₀ hU, Real.rpow_neg h2K.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2K _)] at h1
  calc X ≤ (2 * K) ^ κ * (F.form b * F.U) := h1
    _ ≤ (2 * K) ^ max κ 0 * (F.form b * F.U) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
          (mul_nonneg hf hU.le)
    _ = (2 * K) ^ max κ 0 * F.U * F.form b := by ring

end HDHC.LoadK6
