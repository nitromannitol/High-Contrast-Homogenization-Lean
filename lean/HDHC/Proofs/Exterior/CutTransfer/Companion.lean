module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Proofs.Exterior.CutTransfer.Cell
import HDHC.Proofs.CellFour.LevelOneCompanion
import HDHC.Proofs.Compact.ChainExistence.NetworkEnvironment
import HDHC.Proofs.Walk.ConstantMono

/-!
# The companion at level one of every cell of a sample

Helpers for node E44. In almost every sample the map `D_C` of every cell, multiplied by `√U`, is
regular at level one, and it is close to `𝖠_C` in both orientations.
-/

public section

open Matrix MeasureTheory

namespace HDHC.ExtG

variable {n : ℕ} {S : Type} [MeasurableSpace S]

/-- The properties of the two maps of one cell that the transfer needs: `√U D` is regular at level
one with bounded rates, and `D` is close to `A`, also after transposition. -/
structure IsLevelOnePair (U c H κ : ℝ) (A D : CellMap 4 n) : Prop where
  regular : IsRegularCellMap 1 c H (√U • D)
  rate_le : ∀ a, (√U • D) a a ≤ κ * contactArea 4 n
  close : IsCloseMap (√(√U)) (√U) c A D
  close_transpose : IsCloseMap (√(√U)) (√U) c Aᵀ Dᵀ

/-- The constant may be enlarged. -/
theorem IsLevelOnePair.mono {U c c' H κ : ℝ} {A D : CellMap 4 n} (h : IsLevelOnePair U c H κ A D)
    (hA : IsNetwork A) (hH : 1 ≤ H) (hc : c ≤ c') : IsLevelOnePair U c' H κ A D := by
  have key : ∀ M M' : CellMap 4 n, IsNetwork M → IsCloseMap (√(√U)) (√U) c M M' →
      IsCloseMap (√(√U)) (√U) c' M M' := fun M M' hM h1 =>
    ⟨fun v => (h1.energy_le v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (hM.energy_nonneg v)),
      fun v w => (h1.pairing_le v w).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))⟩
  exact ⟨h.regular.mono_const zero_le_one hH hc, h.rate_le, key _ _ hA h.close,
    key _ _ hA.transpose h.close_transpose⟩

open CompactK1 in
/-- In almost every sample all cells have a companion at level one. The constant `c` depends only on
the constants of the setting. -/
theorem exists_levelOnePair (q : ThinConst) (hq : q.IsValid) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (D : ThinData n S), IsThinSetting q D →
      ∃ κ : ℝ, ∀ᵐ x ∂D.V.law, ∀ z,
        IsLevelOnePair D.F.U c (D.V.weight (x z)) κ (D.env.map (x z)) (D.companion (x z)) := by
  have h𝔟 := hq.compare
  have hC1 : (1 : ℝ) ≤ max q.c q.c₁ := hq.one_le_c.trans (le_max_left _ _)
  have hκ0 : (0 : ℝ) ≤ q.𝔟.compare := by linarith only [h𝔟]
  obtain ⟨cL, hcL, hLOC⟩ := LevelOneCompanion.proof 4 (by norm_num) (max q.c q.c₁) q.𝔟.compare
    hC1 (by linarith only [h𝔟])
  set C : ℝ := max q.c q.c₁ with hC
  set c : ℝ := cL + 2 * q.𝔟.compare with hc
  have hLc : cL ≤ c := by linarith only [hc, hκ0]
  have hsqrt : √q.𝔟.compare ≤ q.𝔟.compare :=
    Real.sqrt_le_iff.2 ⟨hκ0, le_self_pow₀ (by linarith only [h𝔟]) two_ne_zero⟩
  have hκc : q.𝔟.compare ≤ c := by linarith only [hc, hκ0, hcL]
  have hsc : 2 * √q.𝔟.compare ≤ c := by linarith only [hc, hsqrt, hcL]
  refine ⟨c, hcL.trans hLc, fun n S _ D hD => ?_⟩
  have hV := hD.level.massLevel.cellEnv
  have hF := hD.level.massLevel.level
  have hG := hD.level.level_one
  have hG1 := hD.level.one
  have hred := hD.level.reduction
  have hU1 : 1 ≤ D.F.U := hF.one_le
  have hA : ∀ᵐ x ∂D.V.law, IsNetworkField D.F.U q.s.c D.κ₀
      (fun z => (√D.F.U)⁻¹ • D.F.net (x z)) (fun z => D.V.weight (x z)) :=
    hD.level.massLevel.environment.isNetworkField
  refine ⟨√D.F.U * (q.𝔟.compare * √D.F.U * D.κ₀), ?_⟩
  filter_upwards [hA, hV.one_le_weight, hF.inClass, hG.inClass, hred.energy_le, hred.pairing_le,
    hred.price_le] with x hx h1 hFc hGc he hpa hpr z
  set H := D.V.weight (x z) with hH
  have hH1 : 1 ≤ H := h1 z
  have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH1
  have hmono : ∀ c' : ℝ, 1 ≤ c' → c' ≤ C → c' * H ^ c' ≤ C * H ^ C := fun c' h2 h3 =>
    mul_rpow_self_mono (zero_le_one.trans h2) h3 hH1
  have hpos : ∀ c' : ℝ, 1 ≤ c' → 0 < c' * H ^ c' := fun c' h2 =>
    mul_pos (zero_lt_one.trans_le h2) (Real.rpow_pos_of_pos hH0 _)
  have hFC : InClass (√D.F.U) (C * H ^ C) (D.F.net (x z)) :=
    inClass_mono (Real.sqrt_pos.2 (zero_lt_one.trans_le hU1)) (hpos _ hq.one_le_c)
      (hmono _ hq.one_le_c (le_max_left _ _)) (hFc z)
  have hGC : InClass 1 (C * H ^ C) (D.G.net (x z)) := by
    have h := hGc z
    rw [hG1, Real.sqrt_one] at h
    exact inClass_mono one_pos (hpos _ hq.one_le_c₁) (hmono _ hq.one_le_c₁ (le_max_right _ _)) h
  have hcmp : IsCompared q.𝔟.compare 1 D.F.U (D.G.net (x z)) (D.F.net (x z)) := by
    rw [← hG1]
    exact ⟨he z, hpa z, hpr z⟩
  have hL := hLOC n D.F.U H hU1 hH1 (D.F.net (x z)) (D.G.net (x z)) hFC hGC (Or.inl hcmp)
  -- the assertion for one of the two orientations
  have key : ∀ A B : CellMap 4 n,
      ((A = (√D.F.U)⁻¹ • D.F.net (x z) ∧ B = (√D.F.U)⁻¹ • D.G.net (x z)) ∨
        (A = (√D.F.U)⁻¹ • (D.F.net (x z))ᵀ ∧ B = (√D.F.U)⁻¹ • (D.G.net (x z))ᵀ)) →
      IsRegularCellMap 1 c H (√D.F.U • B) ∧
        (∀ a, (√D.F.U • B) a a ≤
          √D.F.U * (q.𝔟.compare * √D.F.U * D.κ₀) * contactArea 4 n) ∧
        IsCloseMap (√(√D.F.U)) (√D.F.U) c A B := by
    intro A B hAB
    obtain ⟨-, k2, k3, k4, k5, k6, -⟩ := hL A B hAB
    have hnA : IsNetwork A := by
      rcases hAB with h | h
      · rw [h.1]; exact (hx.regular z).isNetwork
      · rw [h.1]; exact (hx.regular z).isNetwork.transpose
    have hdA : ∀ a, A a a ≤ D.κ₀ * contactArea 4 n := by
      intro a
      rcases hAB with h | h
      · rw [h.1]; exact hx.rate_le z a
      · rw [h.1]; exact hx.rate_le z a
    have hs0 := Real.sqrt_nonneg D.F.U
    refine ⟨k5.mono_const zero_le_one hH1 hLc, fun a => ?_, fun y => (k2 y).trans ?_,
      fun y w => (k4 y w).trans ?_⟩
    · have h2 := (k3 a).trans (mul_le_mul_of_nonneg_left (hdA a) (mul_nonneg hκ0 hs0))
      refine (mul_le_mul_of_nonneg_left h2 hs0).trans_eq ?_
      ring
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκc hs0) (hnA.energy_nonneg y)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
  obtain ⟨p1, p2, p3⟩ := key _ _ (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨r1, r2, r3⟩ := key _ _ (Or.inr ⟨rfl, rfl⟩)
  rcases hside : D.side with _ | _
  · have e1 : D.env.map (x z) = (√D.F.U)⁻¹ • D.F.net (x z) := by
      simp only [ThinData.env, hside, Level.sideEnv, Level.walkEnv]
    have e2 : D.companion (x z) = (√D.F.U)⁻¹ • D.G.net (x z) := by
      simp [ThinData.companion, hside]
    rw [e1, e2]
    exact ⟨p1, p2, p3, r3⟩
  · have e1 : D.env.map (x z) = (√D.F.U)⁻¹ • (D.F.net (x z))ᵀ := by
      simp only [ThinData.env, hside, Level.sideEnv, Level.walkEnv, WalkEnv.transpose,
        transpose_smul]
    have e2 : D.companion (x z) = (√D.F.U)⁻¹ • (D.G.net (x z))ᵀ := by
      simp [ThinData.companion, hside]
    rw [e1, e2]
    exact ⟨r1, r2, r3, p3⟩

end HDHC.ExtG
