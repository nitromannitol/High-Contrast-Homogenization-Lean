module

public import HDHC.Statements.Compact.CellSamples
public import HDHC.Proofs.Compact.CellSamples.Environment

/-!
# Convolutions and cell samples

`CellSamples.proof`: It is the case of a level of `WalkEnv.cellSamples`, which holds for every walk
environment with mean matrices and the decay `DEC`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem CellSamples.proof : CellSamples.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ M cw hd _ ha hδ₁ ρ hρ δ hδ
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨C, hC, H⟩ := WalkEnv.cellSamples d s a C₀ δ₁ cw hd1 ha hδ₁ ρ hρ 0 δ le_rfl hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K _ hK F m κ₀ T₀ hm _ _ hdec b u₁ u₂ hb hu L l χ y hL hl hrad hχ ψ
  have hmean : (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km := by
    have h := hm.level.isMeanMatrix
    refine ⟨h.posDef, h.skew, h.current, h.current_transpose, fun E' hE' p u hu => ?_⟩
    rcases hE' with rfl | rfl
    · exact h.energy _ (Or.inl rfl) p u hu
    · exact h.energy _ (Or.inr rfl) p u hu
  have hpair : (F.walkEnv V m κ₀).IsMinPair F.U F.T F.Km b u₁ u₂ := ⟨hu.forward, hu.adjoint⟩
  have hH : ∀ x, pairCurrent F (u₁ x) (u₂ x) x = (F.walkEnv V m κ₀).pairCurrent F.U u₁ u₂ x :=
    fun x => funext fun z => smul_sub _ _ _
  have h := H n S (F.walkEnv V m κ₀) K F.U T₀ hK.le hm.level.one_le hm.environment F.T F.Km
    hmean hdec b u₁ u₂ hpair L l χ y hL hl hrad hχ 0
  have hform : meanForm F.T F.Km b.1 b.2 / √F.U = 1 := hb
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul, hform, mul_one, ← hH] at h
  unfold meanNormSq minFlux
  exact le_trans (le_lintegral_add _ _) h

end HDHC
