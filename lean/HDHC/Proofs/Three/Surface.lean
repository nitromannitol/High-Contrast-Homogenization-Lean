module

public import HDHC.Proofs.Exterior.Surface
public import HDHC.Statements.Cube.SurfaceEstimateThree
public import HDHC.Statements.Three.CompactThree
public import HDHC.Statements.Three.LargeLevelsThree
public import HDHC.Statements.ThreeStart.StartTail

/-!
# Assembly of the surface estimate in three dimensions

Case 1, the levels below `(2K)^{C₀}`, is `OneLevelCube` with TAIL(1/25), `cubeBound_of_tail`. For `ε
> 1` the case `ε = 1` is used.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- AC16 for every level with children: Cases 1 and 2 together, for every `ε > 0`. -/
theorem levelCubeThree_of (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt)
    (htr : OneLevelCube.Stmt) (hwell : CubeWellPosed.Stmt) (htail : StartTail.Stmt)
    (hshape : ShapeAxioms.Stmt) (hcompact : CompactThree.Stmt) (hlarge : LargeLevelsThree.Stmt)
    {ε : ℝ} (hε : 0 < ε) {𝔟 : CompactBase} (hκ : 2000 ≤ 𝔟.compare) {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv 3 S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level 3 n S, IsLevel V c F →
      HasChildren 𝔟 (LevelClass.all 3) c V K F → HasCubeBound ((2 * K) ^ C) (1 + ε) V F := by
  obtain ⟨E₀, hE₀⟩ := hshape 3 𝔟 le_rfl hκ
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨m₀, hm₀, hC⟩ := hcompact (1 / 2 + min ε 1 / 3) (by linarith) (by linarith)
  obtain ⟨C₀, C₁, hC₀, hC₁, hlarge⟩ := hlarge (min ε 1) 𝔟 E₀ m₀ c hm0 hm1 hκ hE₀ hm₀
    (hC 𝔟 E₀ hκ hE₀) hc
  obtain ⟨C₂, hC₂, hsmall⟩ := cubeBound_of_tail hsol hlev htr hwell le_rfl hc
    (by norm_num) (by norm_num) (htail 𝔟 c hc)
  refine ⟨C₁ + (1 + C₀) * C₂, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF hch z₀ L hL b
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU := hF.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hG := Level.meanForm_nonneg hF b
  rcases le_or_gt ((2 * K) ^ C₀) F.U with h | h
  · refine (hlarge n S V K hn hK hV F hF hch h z₀ L hL b).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hG))
    have h1 : (2 * K) ^ C₁ ≤ (2 * K) ^ (C₁ + (1 + C₀) * C₂) :=
      Real.rpow_le_rpow_of_exponent_le h2K (le_add_of_nonneg_right (by positivity))
    have h2 : F.U ^ (1 + min ε 1) ≤ F.U ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hU (by linarith [min_le_left ε 1])
    gcongr
  · refine (hsmall n S V K hn hK hV F hF z₀ L hL b).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hG))
    have h1 : (2 * K * F.U) ^ C₂ ≤ (2 * K) ^ (C₁ + (1 + C₀) * C₂) := by
      calc (2 * K * F.U) ^ C₂ ≤ (2 * K * (2 * K) ^ C₀) ^ C₂ := by gcongr
        _ = (2 * K) ^ ((1 + C₀) * C₂) := by
          rw [Real.rpow_mul h2K0.le, Real.rpow_add h2K0, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    rw [Real.rpow_zero, mul_one]
    have h3 : (0 : ℝ) ≤ (2 * K) ^ (C₁ + (1 + C₀) * C₂) := by positivity
    gcongr
    exact h1.trans (le_mul_of_one_le_right h3 (Real.one_le_rpow hU (by linarith)))

/-- **AC16**: the surface estimate for `d = 3` with the exponent `1 + ε`. -/
theorem SurfaceEstimateThree_of (hmeas : CubeMeasurable.Stmt) (hwell : CubeWellPosed.Stmt)
    (hsol : StartSolutions.Stmt) (hlev : LevelEnvironment.Stmt) (hshape : ShapeAxioms.Stmt)
    (hcompact : CompactThree.Stmt) (htail : StartTail.Stmt) (htr : OneLevelCube.Stmt)
    (hsurf : SurfaceLevels.Stmt) (hch : ChainExistence.Stmt) (hlarge : LargeLevelsThree.Stmt) :
    SurfaceEstimateThree.Stmt := by
  intro ε hε γ hγ hγ1
  obtain ⟨𝔟, c, hκ, hc, hfam⟩ := hasSurfaceFamily_all hsurf hch le_rfl hγ hγ1
  obtain ⟨C, hC, h⟩ := levelCubeThree_of hsol hlev htr hwell htail hshape hcompact hlarge hε hκ hc
  exact surfaceEstimate_of_levels hmeas hwell (by norm_num) (by linarith) hC hfam h

end HDHC
