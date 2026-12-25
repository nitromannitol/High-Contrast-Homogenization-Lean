module

public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Proofs.Compact.MassLevel
public import HDHC.Proofs.Network.ClassCellBounds
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.MeanComparison
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Proofs.ThreeStart.Levels
public import HDHC.Statements.ThreeStart.StartSolutions

/-!
# The form of a level from below, two levels, and the price of flat data

Helpers for `FlatPriceMoments.Stmt` and `PreliminaryMoments.Stmt`, of use for every packet of
Sections 7-8.

The lower bound `|b|² ≤ (2K)^C U 𝒢_U(b)` uses that the matrices `T_U`, `K_U` are those of
solutions; so it needs `LevelEnvironment` and `StartSolutions`, which are hypotheses here. The
price of the flat data uses `UnitPriceBounds` and `ClassCellBounds` only.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.LocalMin

variable {d : ℕ}

/-- (6.22) for levels: the form from below, and the form of a lower level of a reduction. -/
theorem exists_level_form_bounds (hlev : LevelEnvironment.Stmt) (hsol : StartSolutions.Stmt)
    (hd : 3 ≤ d) (𝔟 : CompactBase) {c : ℝ} (hc : 1 ≤ c) : ∃ cm : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      (∀ b : BlockVec d, 0 ≤ F.form b ∧
        vecNormSq b.1 + vecNormSq b.2 ≤ (2 * K) ^ cm * (F.U * F.form b)) ∧
      ∀ G : Level d n S, IsLevel V c G → ∀ κ : ℝ, 1 ≤ κ → IsReduction V κ G F →
        ∀ b : BlockVec d, G.form b ≤ κ * (F.U / G.U) * F.form b := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨s, hs⟩ := isMassLevel_of hlev d 𝔟 c hd1 hc
  obtain ⟨c₀, hsol⟩ := hsol d s hd
  obtain ⟨cm, hcm⟩ :=
    MeanComparison.proof_of StationaryParts.proof UnitPriceBounds.proof d s c₀ hd1
  refine ⟨cm, fun n S _ _ V K hn hK hV F hF => ?_⟩
  obtain ⟨m, κ₀, hm⟩ := hs n S V K hn hK hV F hF
  have hS := hsol n S (F.walkEnv V m κ₀) K F.U hK.le hF.one_le hm.environment hm.admissible
  have hM := Level.isMeanMatrix_walkEnv hF.isMeanMatrix m κ₀
  obtain ⟨h1, -, h3⟩ := hcm n S _ K F.U hK.le hF.one_le hm.environment hS F.T F.Km hM
  have hU0 : 0 < F.U := zero_lt_one.trans_le hF.one_le
  have h2K : (0 : ℝ) < 2 * K := by linarith
  refine ⟨fun b => ⟨?_, ?_⟩, fun G hG κ hκ hred b => ?_⟩
  · exact div_nonneg (WalkW10.meanForm_nonneg hF.isMeanMatrix.posDef _ _) (Real.sqrt_nonneg _)
  · have h : (2 * K) ^ (-cm) * (vecNormSq b.1 + vecNormSq b.2) / F.U ≤ F.form b := (h1 b.1 b.2).1
    rw [div_le_iff₀ hU0, Real.rpow_neg h2K.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos h2K cm)] at h
    rwa [mul_comm F.U]
  · obtain ⟨m', κ₀', hm'⟩ := hs n S V K hn hK hV G hG
    have hS' := hsol n S (G.walkEnv V m' κ₀') K G.U hK.le hG.one_le hm'.environment hm'.admissible
    have hM' := Level.isMeanMatrix_walkEnv hG.isMeanMatrix m' κ₀'
    have hG0 : 0 < G.U := zero_lt_one.trans_le hG.one_le
    have hcmp : ∀ᵐ x ∂V.law, ∀ v h : Terminal d n → ℝ, IsZeroTotal h →
        unitPrice F.U (F.field x 0) v h ≤ κ * unitPrice G.U (G.field x 0) v h ∧
        unitPrice G.U (G.field x 0) v h ≤ κ * (F.U / G.U) * unitPrice F.U (F.field x 0) v h := by
      filter_upwards [hred.price_le] with x hx v h hh
      obtain ⟨h4, h5⟩ := hx 0 v h hh
      have hsF : 0 < √F.U := Real.sqrt_pos.2 hU0
      have hsG : 0 < √G.U := Real.sqrt_pos.2 hG0
      have e : ∀ (H : Level d n S), 0 < √H.U →
          unitPrice H.U (H.field x 0) v h = (√H.U)⁻¹ * price (H.net (x 0)) v h := fun H hH =>
        PriceN2.price_smul _ v h (inv_nonneg.2 hH.le)
      have hq : √(F.U / G.U) = √F.U / √G.U := Real.sqrt_div hU0.le _
      have hUZ : F.U / G.U = √F.U * √F.U / (√G.U * √G.U) := by
        rw [Real.mul_self_sqrt hU0.le, Real.mul_self_sqrt hG0.le]
      rw [e F hsF, e G hsG, hUZ]
      rw [hq] at h4 h5
      constructor
      · refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hsF.le)).trans (le_of_eq ?_)
        field_simp
      · refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hsG.le)).trans (le_of_eq ?_)
        field_simp
    exact ((h3 (G.walkEnv V m' κ₀') G.U κ hG.one_le hred.le hκ hm'.environment rfl hS' hcmp
      G.T G.Km hM').1 b.1 b.2).2

/-- The price of the flat data on a cell of a level is at most a power of the weight. -/
theorem exists_flatPrice_bound (hd : 1 ≤ d) {c : ℝ} (hc : 1 ≤ c) : ∃ C a : ℝ, 0 ≤ C ∧ 1 ≤ a ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (F : Level d n S),
    IsLevel V c F → ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) → ∀ p q : Vec d,
      unitPrice F.U (F.field x z) (cellFlatVolt p) (flatCurrent q) ≤
        C * V.weight (x z) ^ a * (vecNormSq p + vecNormSq q) := by
  obtain ⟨cc, hcc, hcell⟩ := ClassCellBounds.proof d hd
  obtain ⟨cu, hcu, hup⟩ := UnitPriceBounds.proof d cc hd
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have ha : 1 ≤ 2 * c * cu :=
    one_le_mul_of_one_le_of_one_le (by linarith) hcu
  refine ⟨2 * cu * c ^ (2 * cu), 2 * c * cu,
    mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hcu)) (Real.rpow_nonneg hc0 _), ha,
    fun n S _ V F hF => ?_⟩
  have hU := hF.one_le
  have hsU : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
  filter_upwards [hF.inClass] with x hx z hH p q
  set H := V.weight (x z) with hHdef
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  set B : ℝ := c * H ^ c with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hH hc0)
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  obtain ⟨hn, hi, hbounds, -⟩ := hcell n F.U B hU hB1 _ (hx z)
  have hn' : IsNetwork (F.field x z) := hn.smul (inv_nonneg.2 hsU.le)
  have hreg : IsRegularCellMap F.U cc (B ^ 2) (F.field x z) := by
    refine ⟨hn', isIrreducible_smul hi (inv_ne_zero hsU.ne'),
      hbounds.mono hn' (by linarith) le_rfl ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hcc)
    exact Real.self_le_rpow_of_one_le hB2 hcc
  have h := (hup n F.U (B ^ 2) hU hB2 _ hreg).2.2.2 (cellFlatVolt p) (flatCurrent q) _
    (Real.sqrt_nonneg _) (WalkW10.hasLipBound_cellFlatVolt p) (WalkW10.sum_flatCurrent q)
  rw [Real.sq_sqrt (vecNormSq_nonneg p), WalkW10.currentNormSq_flatCurrent] at h
  have hpow : (B ^ 2) ^ cu = c ^ (2 * cu) * H ^ (2 * c * cu) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul (zero_le_one.trans hB1), hB,
      Real.mul_rpow hc0 (Real.rpow_nonneg hH0 _), ← Real.rpow_mul hH0]
    norm_num [mul_comm, mul_left_comm, mul_assoc]
  refine h.trans ?_
  rw [hpow]
  have h0 : 0 ≤ cu * (c ^ (2 * cu) * H ^ (2 * c * cu)) :=
    mul_nonneg (zero_le_one.trans hcu)
      (mul_nonneg (Real.rpow_nonneg hc0 _) (Real.rpow_nonneg hH0 _))
  have hp := vecNormSq_nonneg p
  nlinarith

end HDHC.LocalMin
