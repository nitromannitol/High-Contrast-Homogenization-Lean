module

public import HDHC.Statements.Compact.LevelEnvironment
public import HDHC.Statements.ThreeStart.LongTail
public import HDHC.Statements.ThreeStart.StartTail

/-!
# Assembly: from environments to levels

TAIL(1/25) for a `Level` from `LongTail`, which is for a `WalkEnv`. A level with a mass is an
environment, `LevelEnvironment`; the mean matrices, the solutions and the two fields do not depend
on the mass.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The mean matrices do not depend on the mass and the rate bound. -/
theorem Level.isMeanMatrix_walkEnv {F : Level d n S} {V : CellEnv d S}
    (h : (F.bareEnv V).IsMeanMatrix F.U F.T F.Km) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) :
    (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km where
  posDef := h.posDef
  skew := h.skew
  current := h.current
  current_transpose := h.current_transpose
  energy := by
    rintro E' (rfl | rfl) p u hu
    · exact h.energy (F.bareEnv V) (Or.inl rfl) p u hu
    · exact h.energy (F.bareEnv V).transpose (Or.inr rfl) p u hu

/-- The minimizing pairs do not depend on the mass and the rate bound. -/
theorem IsMinimizer.isMinPair {F : Level d n S} {V : CellEnv d S} {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (h : IsMinimizer V F b u₁ u₂)
    (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) :
    (F.walkEnv V m κ₀).IsMinPair F.U F.T F.Km b u₁ u₂ := ⟨h.forward, h.adjoint⟩

/-- The two definitions of the fields agree. -/
theorem Level.fieldSq_walkEnv (F : Level d n S) (V : CellEnv d S)
    (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (χ : Vec d → ℝ) (L : Mat d) (y : Vec d)
    (x : Sample d S) :
    (F.walkEnv V m κ₀).fieldSq F.U ρ b u₁ u₂ χ L y x =
      vecNormSq (kernelMean χ L (minGrad b u₁ u₂ x) y) +
        vecNormSq (kernelMean χ L (minFlux F ρ b u₁ u₂ x) y) := by
  have h : (fun z => (F.walkEnv V m κ₀).physCurrent F.U u₁ x z -
      (F.walkEnv V m κ₀).transpose.physCurrent F.U u₂ x z) = pairCurrent F (u₁ x) (u₂ x) x := by
    funext z
    exact (smul_sub _ _ _).symm
  rw [WalkEnv.fieldSq, h]
  rfl

theorem startTail_of (hlev : LevelEnvironment.Stmt) (h : LongTail.Stmt) : StartTail.Stmt := by
  intro 𝔟 c hc ρ hρ M₁ a hM ha
  obtain ⟨s, hs⟩ := hlev 3 𝔟 c (by norm_num) hc
  obtain ⟨C, h⟩ := h s ρ M₁ a hρ hM ha
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu A l χ hA hA' hl hr hχ x z
  obtain ⟨m, κ₀, hE, hm⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have h1 := h n S (F.walkEnv V m κ₀) K F.U hK.le hF.one_le hE hm F.T F.Km
    (Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀) b u₁ u₂ (hu.isMinPair m κ₀) A l χ hA hA' hl
    hr hχ x z
  have hb' : meanForm F.T F.Km b.1 b.2 / √F.U = 1 := hb
  rw [hb', mul_one] at h1
  simp only [WalkEnv.fieldMean, Level.fieldSq_walkEnv] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hKU : 1 ≤ 2 * K * F.U := by nlinarith [hF.one_le]
  rw [show (-1 - 1 / 25 : ℝ) = -(26 / 25) by norm_num]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hKU (le_max_left _ _))
    (Real.rpow_nonneg (by linarith) _)

end HDHC
