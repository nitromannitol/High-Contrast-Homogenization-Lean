module

public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Proofs.Compact.FieldBounds.Environment

/-!
# The two continuous fields: bounds

`FieldBounds.proof`: It is the case of a level of `WalkEnv.fieldBounds`, which holds for every walk
environment with mean matrices and the decay `DEC`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem FieldBounds.proof : FieldBounds.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ M cw hd _ ha hδ₁
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨p₁, hp₁, H⟩ := WalkEnv.fieldBounds d s a C₀ δ₁ cw hd1 ha hδ₁
  refine ⟨p₁, hp₁, fun ρ hρ k r₀ r δ hr hδ => ?_⟩
  obtain ⟨C, hC, H⟩ := H ρ hρ k r₀ r δ hr hδ
  refine ⟨C, hC, fun n S _ _ V K _ hK F m κ₀ T₀ hm _ _ hdec b u₁ u₂ hb hu => ?_⟩
  have hmean : (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km := by
    have h := hm.level.isMeanMatrix
    refine ⟨h.posDef, h.skew, h.current, h.current_transpose, fun E' hE' p u hu => ?_⟩
    rcases hE' with rfl | rfl
    · exact h.energy _ (Or.inl rfl) p u hu
    · exact h.energy _ (Or.inr rfl) p u hu
  have hpair : (F.walkEnv V m κ₀).IsMinPair F.U F.T F.Km b u₁ u₂ := ⟨hu.forward, hu.adjoint⟩
  have hH : ∀ x, pairCurrent F (u₁ x) (u₂ x) x = (F.walkEnv V m κ₀).pairCurrent F.U u₁ u₂ x :=
    fun x => funext fun z => smul_sub _ _ _
  refine ⟨fun y => ?_, WalkEnv.measurable_pairGrad hpair, fun j z z' hz' => ?_⟩
  · have h := WalkEnv.measurable_pairFlux hpair hρ y
    unfold minFlux
    simp only [hH]
    exact h
  · have h := H n S (F.walkEnv V m κ₀) K F.U T₀ hK.le hm.level.one_le hm.environment F.T F.Km
      hmean hdec b u₁ u₂ hpair j z z' hz'
    have hform : meanForm F.T F.Km b.1 b.2 / √F.U = 1 := hb
    simp only [hform, mul_one, ENNReal.ofReal_one, ← hH] at h
    exact h

end HDHC
