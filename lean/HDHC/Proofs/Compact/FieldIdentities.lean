module

public import HDHC.Statements.Compact.FieldIdentities
public import HDHC.Proofs.Compact.FieldIdentities.Environment

/-!
# The two continuous fields: identities

`FieldIdentities.proof`: It is the case of a level of `WalkEnv.fieldIdentities`, which holds for
every walk environment with mean matrices.
-/

public section

open MeasureTheory Matrix

namespace HDHC

theorem FieldIdentities.proof : FieldIdentities.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ M cw hd _ _ _ ρ hρ n S _ _ V K _ hK F m κ₀ T₀ hm _ _ _ b u₁ u₂ _ hu
  have hmean : (F.walkEnv V m κ₀).IsMeanMatrix F.U F.T F.Km := by
    have h := hm.level.isMeanMatrix
    refine ⟨h.posDef, h.skew, h.current, h.current_transpose, fun E' hE' p u hu => ?_⟩
    rcases hE' with rfl | rfl
    · exact h.energy _ (Or.inl rfl) p u hu
    · exact h.energy _ (Or.inr rfl) p u hu
  have hpair : (F.walkEnv V m κ₀).IsMinPair F.U F.T F.Km b u₁ u₂ := ⟨hu.forward, hu.adjoint⟩
  have hH : (fun x => pairCurrent F (u₁ x) (u₂ x) x) =
      (F.walkEnv V m κ₀).pairCurrent F.U u₁ u₂ :=
    funext fun x => funext fun z => smul_sub _ _ _
  have h := WalkEnv.fieldIdentities (le_trans (by norm_num) hd) hK.le hm.level.one_le
    hm.environment hmean hpair hρ
  simp only [← hH] at h
  exact h

end HDHC
