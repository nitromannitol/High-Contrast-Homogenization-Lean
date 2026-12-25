module

public import HDHC.Proofs.Compact.LowerLevelLoads.Pointwise
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.ConstantMono
public import HDHC.Proofs.Walk.StationaryCancellation.Flat

/-!
# The cost at the upper level of one mode

Helper of `LowerLevelLoads.Stmt` (node C3a): the bound of `formCost_massQ_le` with its hypotheses
verified for the mode of a patch, with (5.7) (`PairMass`) for the mass term and (5.1)
(`UnitPriceBounds`) for the price of the flat pair.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- (5.7) for the structure constants `s`, with the box radius `k` and the constant `cpm`. -/
def PairMassBound (d : ℕ) (s : WalkConst) (k : ℕ) (cpm : ℝ) : Prop :=
  ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
    IsNetworkField U (max s.c 1) κ₀ A H → ∀ D : MassData d n s.N,
      D.IsAdmissible U (max s.c 1) A H →
    ∀ (z : Fin d → ℤ) (h : ℝ), (∀ z' ∈ latticeBox k z, H z' ≤ h) →
    ∀ (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ z', IsZeroTotal (j z')) → (∀ x, glueSum j x = 0) →
      faceSum z (fun x => D.mass x * y x ^ 2) ≤
        cpm * h ^ cpm * ∑ z' ∈ latticeBox k z,
          (U * unitPrice U (A z') (cellVolt y z') (j z') + areaNormSq (cellVolt y z'))

theorem exists_pairMassBound (d : ℕ) (hd : 1 ≤ d) : ∃ k : ℕ, ∀ s : WalkConst,
    ∃ cpm : ℝ, 1 ≤ cpm ∧ PairMassBound d s k cpm := by
  obtain ⟨k, hk⟩ := PairMass.proof d hd
  refine ⟨k, fun s => ?_⟩
  obtain ⟨c, hc1, hc⟩ := hk 0 s.N (max s.c 1) (le_max_right _ _)
  refine ⟨c, hc1, fun n U κ₀ A H hA D hD z h hH y j hj hg => ?_⟩
  have h1 := hc n U κ₀ A H hA D hD z z {z} (fun i => by simp) (by simp) h hH y j
    (fun z' _ => hj z') (fun x _ _ => hg x)
  rwa [Finset.sum_singleton] at h1

/-- The price of the flat pair on one cell of a network field, (5.1). -/
def FlatBound (d : ℕ) (c₁ cup : ℝ) : Prop :=
  ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c₁ H A →
    ∀ p q : Vec d, unitPrice U A (cellFlatVolt p) (flatCurrent q) ≤
      cup * H ^ cup * (vecNormSq p + 2 * vecNormSq q)

theorem exists_flatBound (d : ℕ) (c₁ : ℝ) (hd : 1 ≤ d) :
    ∃ cup : ℝ, 1 ≤ cup ∧ FlatBound d c₁ cup := by
  obtain ⟨c, hc1, hc⟩ := UnitPriceBounds.proof d c₁ hd
  refine ⟨c, hc1, fun n U H hU hH A hA p q => ?_⟩
  have h1 := (hc n U H hU hH A hA).2.2.2 (cellFlatVolt p) (flatCurrent q) _ (Real.sqrt_nonneg _)
    (WalkW10.hasLipBound_cellFlatVolt p) (isZeroTotal_flatCurrent q)
  rwa [Real.sq_sqrt (WalkW10.vecNormSq_nonneg' p), WalkW10.currentNormSq_flatCurrent] at h1

/-- **One mode.** `Y` is any bound for the powers of the weights near the patch. -/
theorem formCost_mode_le (V : CellEnv d S) (F W : Level d n S) {s : WalkConst} {kpm : ℕ}
    {cpm cup : ℝ} (hcpm : 1 ≤ cpm) (hPM : PairMassBound d s kpm cpm) (hcup : 1 ≤ cup)
    (hFB : FlatBound d s.c cup) {m : Contact d n → ℝ} (hm : ∀ y', 0 ≤ m y')
    {x : Sample d S} {κ₀ t a τ Λ κ₂ R Γ : ℝ}
    (hnet : IsNetworkField F.U s.c κ₀ (F.field x) fun z => V.weight (x z))
    (hD : ∃ D : MassData d n s.N,
      D.IsAdmissible F.U s.c (F.field x) (fun z => V.weight (x z)) ∧ m = D.mass)
    (ht : 0 < t) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hκ₂ : 0 ≤ κ₂) (hR : 1 ≤ R)
    (hWU : 0 < W.U) (hUU : W.U ≤ F.U) (hWR : W.U ≤ R ^ 2)
    (htτ : t⁻¹ ≤ τ / (F.U * R ^ 2))
    (hF : ∀ z, IsGoodCell (F.field x z)) (hW : ∀ z, IsGoodCell (W.field x z))
    (hwx : ∀ z, 1 ≤ V.weight (x z))
    (hcomp : ∀ z, ∀ v g : Terminal d n → ℝ, IsZeroTotal g →
      unitPrice F.U (F.field x z) v g ≤ Λ * unitPrice W.U (W.field x z) v g)
    {L : Mat d} (hL : L.PosDef) (hΓ : 1 ≤ Γ) (k : Fin d → ℤ) (en : Fin (2 * d) → BlockVec d)
    (hen : ∀ l, vecNormSq (en l).1 + vecNormSq (en l).2 ≤ κ₂ * W.U) (ν : ModeIndex d)
    (Z : Finset (Fin d → ℤ)) (hZ : (Z : Set (Fin d → ℤ)) = patchCells L Γ k)
    {y : Contact d n → ℝ} {j : (Fin d → ℤ) → Terminal d n → ℝ}
    (hc : IsCorrection (patchCells L Γ k) y j) {Y : ℝ≥0∞}
    (hY : ∀ z ∈ Z.biUnion (latticeBox kpm),
      ENNReal.ofReal (V.weight (x z)) ^ (a + cpm + cup + 1) ≤ Y) :
    formCost (massQ V F m t a x) (modeLoad L k en ν) y j ≤
      ENNReal.ofReal (Λ + (2 * kpm + 1 : ℝ) ^ d * cpm * τ * (2 * Λ + 1 + 4 * cup * κ₂)) *
        (Y * (formCost (fun z => priceQ W.U (W.field x z) fun _ =>
            (W.U * R ^ 2)⁻¹ * contactArea d n) (modeLoad L k en ν) y j +
          ((Z.biUnion (latticeBox kpm)).card : ℝ≥0∞))) := by
  set b := modeLoad L k en ν with hbdef
  set Ab := Z.biUnion (latticeBox kpm) with hAb
  have hcpm0 : 0 ≤ cpm := zero_le_one.trans hcpm
  have hcup0 : 0 ≤ cup := zero_le_one.trans hcup
  have hb0 : ∀ z ∉ Z, b (intVec z) = 0 := fun z hz =>
    modeLoad_eq_zero hL hΓ k en ν fun h => hz (by rwa [← hZ] at h)
  have hcZ : IsCorrection (Z : Set (Fin d → ℤ)) y j := by
    rw [hZ]
    exact hc
  have hZA : ∀ z ∈ Z, z ∈ Ab := fun z hz => Finset.mem_biUnion.2 ⟨z, hz, by
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
    exact ⟨fun i => by omega, fun i => by omega⟩⟩
  by_cases hne : Ab.Nonempty
  swap
  · have h0 : formCost (massQ V F m t a x) b y j = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun z => ?_
      have hz : z ∉ Z := fun h => hne ⟨z, hZA z h⟩
      have h1 : cellPair b y j z = 0 := by
        rw [cellPair, hb0 z hz, hcZ.volt_eq_zero z hz, hcZ.current_eq_zero z hz]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext c₁
          simp [cellFlatVolt, vecDot]
        · funext c₁
          simp [flatCurrent, vecDot]
      rw [h1, map_zero, ENNReal.ofReal_zero]
    rw [h0]
    exact zero_le
  set H : ℝ := Ab.sup' hne fun z => V.weight (x z) with hH
  have hHle : ∀ z ∈ Ab, V.weight (x z) ≤ H := fun z hz =>
    Finset.le_sup' (fun z => V.weight (x z)) hz
  obtain ⟨z₀, hz₀, hHz⟩ := Finset.exists_mem_eq_sup' hne fun z => V.weight (x z)
  have hH1 : 1 ≤ H := by
    rw [hH, hHz]
    exact hwx z₀
  have hθ : ∀ z : Fin d → ℤ,
      vecNormSq (b (intVec z)).1 + vecNormSq (b (intVec z)).2 ≤ κ₂ * W.U := by
    intro z
    set θ := patchMode loadPlateau L k ν.1 ν.2.1 (intVec z) with hθ
    have h1 : |θ| ≤ 1 := by
      rw [hθ]
      change |loadPlateau (patchCoord L k (intVec z)) *
        trig ν.2.1 ν.1 (patchCoord L k (intVec z))| ≤ 1
      rw [abs_mul, abs_of_nonneg (loadPlateau_nonneg _)]
      exact (mul_le_mul (loadPlateau_le_one _) (abs_trig_le _ _ _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have h2 : b (intVec z) = θ • en ν.2.2 := rfl
    have h3 : ∀ w : Vec d, vecNormSq (θ • w) = θ ^ 2 * vecNormSq w := by
      intro w
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : θ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h1
    rw [h2, Prod.smul_fst, Prod.smul_snd, h3, h3, ← mul_add]
    exact (mul_le_of_le_one_left (add_nonneg (WalkW10.vecNormSq_nonneg' _)
      (WalkW10.vecNormSq_nonneg' _)) h4).trans (hen _)
  have hflat : ∀ z ∈ Ab, ∀ p q : Vec d,
      unitPrice F.U (F.field x z) (cellFlatVolt p) (flatCurrent q) ≤
        cup * H ^ cup * (vecNormSq p + 2 * vecNormSq q) := by
    intro z hz p q
    refine (hFB n F.U (V.weight (x z)) hnet.one_le_U (hwx z) (F.field x z) (hnet.regular z)
      p q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (hwx z)) (hHle z hz) hcup0) hcup0) ?_)
    exact add_nonneg (WalkW10.vecNormSq_nonneg' _)
      (mul_nonneg zero_le_two (WalkW10.vecNormSq_nonneg' _))
  have hmass : ∀ z ∈ Z, faceSum z (fun y' => m y' * y y' ^ 2) ≤
      cpm * H ^ cpm * ∑ z' ∈ latticeBox kpm z,
        (F.U * unitPrice F.U (F.field x z') (cellVolt y z') (j z') +
          areaNormSq (cellVolt y z')) := by
    intro z hz
    obtain ⟨D, hD, hDm⟩ := hD
    have hnet' := hnet.mono_const (le_max_left s.c 1)
    have hD' := hD.mono_const hnet (le_max_left s.c 1)
    rw [hDm]
    exact hPM n F.U κ₀ (F.field x) (fun z => V.weight (x z)) hnet' D hD' z H
      (fun z' hz' => hHle z' (Finset.mem_biUnion.2 ⟨z, hz, hz'⟩)) y j
      hcZ.isCurrentField.1 hcZ.isCurrentField.2
  have hmain := formCost_massQ_le V F W hm (τ := τ) (Λ := Λ) (Cpm := cpm) (cpm := cpm)
    (Cup := cup) (cup := cup) (κ₂ := κ₂) (βe := κ₂ * W.U) (R := R) (H := H) (k := kpm)
    ht ha hτ hΛ hcpm0 hcpm0 hcup0 hcup0 hκ₂ hH1 hR hWU hUU hWR htτ hF hW Z
    (fun z hz => by
      rw [abs_of_nonneg (zero_le_one.trans (hwx z))]
      exact hHle z hz)
    hcomp hflat b hθ le_rfl hb0 y j hcZ hmass
  rw [← hAb] at hmain
  have hYle : ENNReal.ofReal (H ^ (a + cpm + cup)) ≤ Y := by
    have h1 : H ^ (a + cpm + cup) ≤ H ^ (a + cpm + cup + 1) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (le_add_of_nonneg_right zero_le_one)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [← ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le one_pos hH1), hH, hHz]
    exact hY z₀ hz₀
  have hHnn : 0 ≤ H ^ (a + cpm + cup) := Real.rpow_nonneg (zero_le_one.trans hH1) _
  rw [ENNReal.ofReal_mul hHnn] at hmain
  refine hmain.trans ?_
  rw [mul_comm (ENNReal.ofReal (H ^ (a + cpm + cup))), mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' hYle le_rfl)

end HDHC.LoadK6
