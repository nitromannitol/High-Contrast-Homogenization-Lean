module

public import HDHC.Proofs.Compact.GeneralLoads.Bound
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The random variables `Z_k`

Helper of `GeneralLoads.Stmt`. The cost is a sum over the cells of quadratic forms. The bound for
one patch follows from Cauchy-Schwarz and Parseval, the bound for the sum from the number of patches
that reach a cell, and the moments of `Z_k` from Minkowski's inequality. The statement is used for
the family `seriesFamily`, so that `SmoothLoads` and `LowerLevelLoads` can apply it to the same
family with different forms.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

variable {d n : ℕ} {S : Type*}

/-- The data pair and the correction pair of one cell. -/
abbrev PairSpace (d n : ℕ) :=
  ((Terminal d n → ℝ) × (Terminal d n → ℝ)) × (Terminal d n → ℝ) × (Terminal d n → ℝ)

/-- The flat pair of the load `b(z_C)` and the pair of the correction on the cell `z`. -/
noncomputable def cellPair (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) : PairSpace d n :=
  ((cellFlatVolt (b (intVec z)).1, flatCurrent (b (intVec z)).2), cellVolt y z, h z)

/-- The pairs with currents of total zero. -/
def zeroPairs (d n : ℕ) : Submodule ℝ (PairSpace d n) where
  carrier := {X | IsZeroTotal X.1.2 ∧ IsZeroTotal X.2.2}
  zero_mem' := by simp [IsZeroTotal]
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩
    · have h1 : ∑ a, X.1.2 a = 0 := hX.1
      have h2 : ∑ a, Y.1.2 a = 0 := hY.1
      simp [IsZeroTotal, Finset.sum_add_distrib, h1, h2]
    · have h1 : ∑ a, X.2.2 a = 0 := hX.2
      have h2 : ∑ a, Y.2.2 a = 0 := hY.2
      simp [IsZeroTotal, Finset.sum_add_distrib, h1, h2]
  smul_mem' c X hX := by
    refine ⟨?_, ?_⟩
    · have h1 : ∑ a, X.1.2 a = 0 := hX.1
      simp [IsZeroTotal, ← Finset.mul_sum, h1]
    · have h1 : ∑ a, X.2.2 a = 0 := hX.2
      simp [IsZeroTotal, ← Finset.mul_sum, h1]

/-- The cost of a load and a correction for the forms `𝒬`. -/
noncomputable def formCost (𝒬 : (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n))
    (b : Vec d → BlockVec d) (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ) :
    ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (𝒬 z (cellPair b y h z))

/-- The load of the mode `ν` on the patch `k`. -/
noncomputable def modeLoad (L : Mat d) (k : Fin d → ℤ) (e : Fin (2 * d) → BlockVec d)
    (ν : ModeIndex d) : Vec d → BlockVec d :=
  fun v => patchMode loadPlateau L k ν.1 ν.2.1 v • e ν.2.2

/-- The sum over the modes of one frequency of the costs. -/
noncomputable def modeCost (𝒬 : (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n)) (L : Mat d)
    (k : Fin d → ℤ) (e : Fin (2 * d) → BlockVec d) (y : ModeIndex d → Contact d n → ℝ)
    (j : ModeIndex d → (Fin d → ℤ) → Terminal d n → ℝ) (m : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ i : Bool, ∑ l : Fin (2 * d), formCost 𝒬 (modeLoad L k e (m, i, l)) (y (m, i, l)) (j (m, i, l))

/-- `Σ_n (1 + |n|)^{-2h} M_{k,n}`. -/
noncomputable def rawZ (h : ℕ) (𝒬 : (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n)) (L : Mat d)
    (k : Fin d → ℤ) (e : Fin (2 * d) → BlockVec d) (y : ModeIndex d → Contact d n → ℝ)
    (j : ModeIndex d → (Fin d → ℤ) → Terminal d n → ℝ) : ℝ≥0∞ :=
  ∑' m, ENNReal.ofReal (modeWeight h m)⁻¹ *
    ((volume (ellipsoid (0 : Vec d) L))⁻¹ * modeCost 𝒬 L k e y j m)

private noncomputable def dataMap : BlockVec d →L[ℝ] (Terminal d n → ℝ) × (Terminal d n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (cellFlatVolt (n := n) a.1, flatCurrent a.2)
      map_add' := fun a b => by
        refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
        · simp [cellFlatVolt, vecDot, add_mul, Finset.sum_add_distrib]
        · simp [flatCurrent, vecDot, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c a => by
        refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
        · simp [cellFlatVolt, vecDot, Finset.mul_sum, mul_assoc]
        · simp only [flatCurrent, vecDot, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
          ring }

private theorem cellPair_eq (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) :
    cellPair b y h z = (dataMap (b (intVec z)), cellVolt y z, h z) := rfl

private theorem cellPair_mem_zeroPairs {Z : Set (Fin d → ℤ)} (b : Vec d → BlockVec d)
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ} (hc : IsCorrection Z y h)
    (z : Fin d → ℤ) : cellPair b y h z ∈ zeroPairs d n :=
  ⟨isZeroTotal_flatCurrent _, hc.isCurrentField.1 z⟩

variable {L : Mat d} {β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)} {k : Fin d → ℤ}
  {e : Fin (2 * d) → BlockVec d}
  {y : (Fin d → ℤ) → ModeIndex d → Sample d S → Contact d n → ℝ}
  {j : (Fin d → ℤ) → ModeIndex d → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}

/-- **One patch**, for one sample. -/
theorem formCost_patch_le (hd : 1 ≤ d) (hL : L.PosDef) {h : ℕ} (hh : d + 1 ≤ h)
    (hβ : ∀ v, ∑ l, β v l • e l = v) {Γ : ℝ}
    (hbd : ∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M)
    (hc : ∀ k ν x, IsCorrection (patchCells L Γ k) (y k ν x) (j k ν x))
    {𝒬 : (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n)}
    (h0 : ∀ z, ∀ X ∈ zeroPairs d n, 0 ≤ 𝒬 z X) {b : Vec d → BlockVec d} (hb : IsLoadField h b)
    (hs : Summable fun ν : ModeIndex d => modeCoef L β k b ν ^ 2 * modeWeight h ν.1)
    (x : Sample d S) :
    formCost 𝒬 (fun v => (seriesFamily L β y j).bump k v • b v)
        ((seriesFamily L β y j).volt k b x) ((seriesFamily L β y j).current k b x) ≤
      ENNReal.ofReal (∑' ν : ModeIndex d, modeCoef L β k b ν ^ 2 * modeWeight h ν.1) *
        ∑' m, ENNReal.ofReal (modeWeight h m)⁻¹ *
          modeCost 𝒬 L k e (fun ν => y k ν x) (fun ν => j k ν x) m := by
  set Y := seriesFamily L β y j with hY
  set A := ENNReal.ofReal (∑' ν : ModeIndex d, modeCoef L β k b ν ^ 2 * modeWeight h ν.1)
    with hA
  set X : ModeIndex d → (Fin d → ℤ) → PairSpace d n := fun ν z =>
    cellPair (modeLoad L k e ν) (y k ν x) (j k ν x) z with hX
  have hz : ∀ z, ENNReal.ofReal
      (𝒬 z (cellPair (fun v => Y.bump k v • b v) (Y.volt k b x) (Y.current k b x) z)) ≤
      A * ∑' ν, ENNReal.ofReal (modeWeight h ν.1)⁻¹ * ENNReal.ofReal (𝒬 z (X ν z)) := by
    intro z
    refine ofReal_map_le_of_hasSum (𝒬 z) (zeroPairs d n) (h0 z)
      (c := fun ν => modeCoef L β k b ν) (w := fun ν => modeWeight h ν.1) (X := fun ν => X ν z)
      (fun ν => modeWeight_pos _ _) (fun ν => cellPair_mem_zeroPairs _ (hc k ν x) z) ?_ hs
    have h1 := (hasSum_mode_expansion (k := k) hd hL hh hβ hb (intVec z)).mapL
      (dataMap (d := d) (n := n))
    have h2 : HasSum (fun ν => modeCoef L β k b ν • cellVolt (y k ν x) z)
        (cellVolt (Y.volt k b x) z) :=
      Pi.hasSum.2 fun a => hasSum_volt hbd hd hh hb x (glue z a)
    have h3 : HasSum (fun ν => modeCoef L β k b ν • j k ν x z) (Y.current k b x z) :=
      Pi.hasSum.2 fun a => hasSum_current hbd hd hh hb x z a
    have h4 := h1.prodMk (h2.prodMk h3)
    refine h4.congr_fun fun ν => ?_
    change modeCoef L β k b ν • X ν z = _
    rw [hX]
    dsimp only
    rw [cellPair_eq, Prod.smul_mk, Prod.smul_mk, map_smul]
    rfl
  refine (ENNReal.tsum_le_tsum hz).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  congr 1
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun m => ?_
  rw [ENNReal.tsum_prod', tsum_fintype, modeCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.tsum_mul_left]
  rfl

/-- **All patches**, for one sample. -/
theorem formCost_sum_le (hd : 1 ≤ d) (hL : L.PosDef) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    (hbd : ∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M)
    {h : ℕ} (hh : d + 1 ≤ h)
    (hc : ∀ k ν x, IsCorrection (patchCells L Γ k) (y k ν x) (j k ν x))
    {𝒬 : (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n)}
    (h0 : ∀ z, ∀ X ∈ zeroPairs d n, 0 ≤ 𝒬 z X) {b : Vec d → BlockVec d} (hb : IsLoadField h b)
    (x : Sample d S) {N : ℝ}
    (hN : ∀ z, ∃ F : Finset (Fin d → ℤ), (F.card : ℝ) ≤ N ∧ ∀ k, z ∈ patchCells L Γ k → k ∈ F) :
    formCost 𝒬 b ((seriesFamily L β y j).sumVolt b x) ((seriesFamily L β y j).sumCurrent b x) ≤
      ENNReal.ofReal N * ∑' k, formCost 𝒬 (fun v => (seriesFamily L β y j).bump k v • b v)
        ((seriesFamily L β y j).volt k b x) ((seriesFamily L β y j).current k b x) := by
  set Y := seriesFamily L β y j with hY
  set X : (Fin d → ℤ) → (Fin d → ℤ) → PairSpace d n := fun k z =>
    cellPair (fun v => Y.bump k v • b v) (Y.volt k b x) (Y.current k b x) z with hX
  have hcorr : ∀ k, IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x) :=
    isCorrection_series hbd hd hh hc hb x
  have hz : ∀ z, ENNReal.ofReal (𝒬 z (cellPair b (Y.sumVolt b x) (Y.sumCurrent b x) z)) ≤
      ENNReal.ofReal N * ∑' k, ENNReal.ofReal (𝒬 z (X k z)) := by
    intro z
    obtain ⟨F, hF, hmem⟩ := hN z
    have hbump : ∑ k ∈ F, Y.bump k (intVec z) = 1 := by
      have h1 := hasSum_loadBump hd (L⁻¹ *ᵥ intVec z)
      have h2 : ∀ k, Y.bump k (intVec z) =
          loadBump (L⁻¹ *ᵥ intVec z - patchMesh d • intVec k) := by
        intro k
        change loadBump (patchCoord L k (intVec z)) = _
        rw [patchCoord_eq_sub hL]
      simp only [← h2] at h1
      refine (h1.unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)).symm
      by_contra hne
      refine hk (hmem k (mem_patchCells_of_coord hL hΓ ?_))
      exact lt_of_le_of_lt (vecNormSq_le_of_loadBump_ne_zero hd hne) (by norm_num)
    have hv : cellVolt (Y.sumVolt b x) z = ∑ k ∈ F, cellVolt (Y.volt k b x) z := by
      funext a
      rw [Finset.sum_apply]
      refine tsum_eq_sum fun k hk => ?_
      exact congrFun ((hcorr k).volt_eq_zero z fun h => hk (hmem k h)) a
    have hj : Y.sumCurrent b x z = ∑ k ∈ F, Y.current k b x z := by
      funext a
      rw [Finset.sum_apply]
      refine tsum_eq_sum fun k hk => ?_
      exact congrFun ((hcorr k).current_eq_zero z fun h => hk (hmem k h)) a
    have hsplit : cellPair b (Y.sumVolt b x) (Y.sumCurrent b x) z = ∑ k ∈ F, X k z := by
      have hdata : dataMap (d := d) (n := n) (b (intVec z)) =
          ∑ k ∈ F, dataMap (Y.bump k (intVec z) • b (intVec z)) := by
        rw [← map_sum, ← Finset.sum_smul, hbump, one_smul]
      rw [cellPair_eq, hdata, hv, hj]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum]
        rfl
      · rw [Prod.snd_sum, Prod.fst_sum]
        rfl
      · rw [Prod.snd_sum, Prod.snd_sum]
        rfl
    have hmemW : ∀ k ∈ F, X k z ∈ zeroPairs d n := fun k _ =>
      cellPair_mem_zeroPairs _ (hcorr k) z
    have h1 := map_sum_le_card_mul (𝒬 z) (zeroPairs d n) (h0 z) F (fun k => X k z) hmemW
    rw [hsplit]
    have hq : ∀ k ∈ F, 0 ≤ 𝒬 z (X k z) := fun k hk => h0 z _ (hmemW k hk)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg hq]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hF) (ENNReal.sum_le_tsum F)
  refine (ENNReal.tsum_le_tsum hz).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  rfl

/-! ## Locality -/

/-- `rawZ` reads the forms on the cells of the patch only. -/
theorem rawZ_congr (hL : L.PosDef) {h : ℕ} {k : Fin d → ℤ} {Z : Set (Fin d → ℤ)}
    {y₀ : ModeIndex d → Contact d n → ℝ} {j₀ : ModeIndex d → (Fin d → ℤ) → Terminal d n → ℝ}
    (hc : ∀ ν, IsCorrection Z (y₀ ν) (j₀ ν))
    {𝒬 𝒬' : (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n)}
    (hq : ∀ z ∈ Z ∪ cellsMeeting (patch L k), 𝒬 z = 𝒬' z) :
    rawZ h 𝒬 L k e y₀ j₀ = rawZ h 𝒬' L k e y₀ j₀ := by
  have key : ∀ ν : ModeIndex d, formCost 𝒬 (modeLoad L k e ν) (y₀ ν) (j₀ ν) =
      formCost 𝒬' (modeLoad L k e ν) (y₀ ν) (j₀ ν) := by
    intro ν
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ Z ∪ cellsMeeting (patch L k)
    · rw [hq z hz]
    have hdata : modeLoad L k e ν (intVec z) = 0 := by
      have : loadPlateau (patchCoord L k (intVec z)) = 0 := by
        by_contra hne
        refine hz (Or.inr ⟨0, zero_mem_closedCell d, (2 : ℝ)⁻¹ • patchCoord L k (intVec z),
          ?_, ?_⟩)
        · have h1 := vecNormSq_lt_of_loadPlateau_ne_zero hne
          have e : vecNormSq ((2 : ℝ)⁻¹ • patchCoord L k (intVec z)) =
              (2 : ℝ)⁻¹ ^ 2 * vecNormSq (patchCoord L k (intVec z)) := by
            rw [← norm_toLp_sq, ← norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow,
              Real.norm_eq_abs, sq_abs]
          rw [e]
          linarith
        · rw [add_zero, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℝ),
            one_smul, add_mulVec_patchCoord hL]
      change (loadPlateau (patchCoord L k (intVec z)) * _) • e ν.2.2 = 0
      rw [this, zero_mul, zero_smul]
    have h0 : cellPair (modeLoad L k e ν) (y₀ ν) (j₀ ν) z = 0 := by
      have h1 := (hc ν).volt_eq_zero z fun h => hz (Or.inl h)
      have h2 := (hc ν).current_eq_zero z fun h => hz (Or.inl h)
      rw [cellPair_eq, hdata, map_zero, h1, h2]
      rfl
    rw [h0, map_zero, map_zero]
  unfold rawZ modeCost
  exact tsum_congr fun m => by simp only [key]

/-! ## Measurability and moments -/

theorem measurable_formCost [MeasurableSpace S]
    {𝒬 : Sample d S → (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n)}
    (h𝒬 : ∀ z X, Measurable fun x => 𝒬 x z X) (b : Vec d → BlockVec d)
    {y₀ : Sample d S → Contact d n → ℝ} {j₀ : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : ∀ c, Measurable fun x => y₀ x c) (hj : ∀ z a, Measurable fun x => j₀ x z a) :
    Measurable fun x => formCost (𝒬 x) b (y₀ x) (j₀ x) := by
  refine Measurable.tsum fun z => Measurable.ennreal_ofReal ?_
  have hX : Measurable fun x => cellPair b (y₀ x) (j₀ x) z :=
    measurable_const.prodMk ((Measurable.of_eval fun a => hy (glue z a)).prodMk
      (Measurable.of_eval fun a => hj z a))
  exact measurable_quadraticForm_apply (fun u => h𝒬 z u) hX

/-- Minkowski's inequality for a series. -/
theorem lqNorm_tsum_le' {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {Q : Measure Ω} {q : ℝ}
    (hq : 1 ≤ q) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    lqNorm q (fun x => ∑' i, f i x) Q ≤ ∑' i, lqNorm q (f i) Q := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  set C := ∑' i, lqNorm q (f i) Q with hC
  have h1 : ∀ s : Finset ι, ∫⁻ x, (∑ i ∈ s, f i x) ^ q ∂Q ≤ C ^ q := by
    intro s
    have h2 : lqNorm q (fun x => ∑ i ∈ s, f i x) Q ≤ C :=
      (CompactK2.lqNorm_sum_le hq s fun i _ => (hf i).aemeasurable).trans (ENNReal.sum_le_tsum s)
    have h3 := ENNReal.rpow_le_rpow h2 hq0.le
    rwa [lqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h3
  have h4 : ∀ x, (∑' i, f i x) ^ q = ⨆ s : Finset ι, (∑ i ∈ s, f i x) ^ q := by
    intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow q hq0).map_iSup _
  have h5 : ∫⁻ x, (∑' i, f i x) ^ q ∂Q ≤ C ^ q := by
    simp only [h4]
    rw [lintegral_iSup_directed
      (fun s => ((Finset.measurable_sum s fun i _ => hf i).pow_const q).aemeasurable)]
    · exact iSup_le h1
    · refine Monotone.directed_le fun s t hst x => ?_
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset hst) hq0.le
  have h6 := ENNReal.rpow_le_rpow h5 (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h6
  exact h6

/-- `1 + a X` with a loss profile for `X`, where `a ≤ (2K)^g`. -/
theorem lqNorm_one_add_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {q K T δ p g : ℝ} (hq : 1 ≤ q) (hK : 1 < K) (hT : 1 ≤ T)
    (hδ : 0 < δ) (hg : 0 ≤ g) {A : ℝ} (hA : 0 ≤ A) {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hXb : lqNorm q X Q ≤ lossFactor K T p δ) {a : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal (A * (2 * K) ^ g)) :
    lqNorm q (fun x => 1 + a * X x) Q ≤
      lossFactor K T (max p 0 + g + Real.logb 2 (1 + A)) δ := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have h2K : 2 < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have h1 : lqNorm q (fun x => 1 + a * X x) Q ≤ 1 + a * lqNorm q X Q := by
    refine (ENNReal.lintegral_Lp_add_le aemeasurable_const (hX.const_mul a).aemeasurable
      hq).trans (add_le_add (le_of_eq ?_) ?_)
    · simp
    · exact (CompactK2.lqNorm_const_mul hq0 hat X).le
  refine h1.trans ?_
  have hTδ : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
  set R := (2 * K) ^ g * (2 * K) ^ max p 0 * T ^ δ with hR
  have hR1 : 1 ≤ R := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_) hTδ
    · exact Real.one_le_rpow h2K1 hg
    · exact Real.one_le_rpow h2K1 (le_max_right _ _)
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have h2 : a * lqNorm q X Q ≤ ENNReal.ofReal (A * R) := by
    refine (mul_le_mul' ha hXb).trans ?_
    unfold lossFactor
    rw [← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg h2K0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hR, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hTδ)) (Real.rpow_nonneg h2K0.le _)) hA
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)
  refine (add_le_add le_rfl h2).trans ?_
  unfold lossFactor
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hA hR0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 1 + A ≤ (2 * K) ^ Real.logb 2 (1 + A) := by
    have h4 : (0 : ℝ) ≤ Real.logb 2 (1 + A) := Real.logb_nonneg one_lt_two (by linarith)
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow zero_le_two h2K.le h4)
    exact (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
  rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
  have h5 : 1 + A * R ≤ (1 + A) * R := by nlinarith
  refine h5.trans ((mul_le_mul_of_nonneg_right h3 hR0).trans_eq ?_)
  rw [hR]
  ring

/-! ## The bounds for the family -/

/-- **The variables `Z_k`** for the series family: for every family of forms with a moment bound for
the modes. The number `c₀` depends on `d` and `m₀` only. -/
theorem exists_series_bounds (d m₀ : ℕ) (hd : 1 ≤ d) : ∃ c₀ : ℝ,
    ∀ (G : ℝ) (prof : ℝ → ℝ → ℝ) (n : ℕ) (S : Type) [MeasurableSpace S]
      (Q : Measure (Sample d S)) [IsProbabilityMeasure Q] (K T : ℝ) (L : Mat d)
      (form : BlockVec d → ℝ) (e : Fin (2 * d) → BlockVec d)
      (β : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)), 0 ≤ G → 1 < K → 1 ≤ T → L.PosDef →
      HasRadiusGE L 1 → (∀ v, ∑ l, β v l • e l = v) → (∀ v, form v = ∑ l, β v l ^ 2) →
      ∀ (y : (Fin d → ℤ) → ModeIndex d → Sample d S → Contact d n → ℝ)
        (j : (Fin d → ℤ) → ModeIndex d → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ k ν c, Measurable fun x => y k ν x c) → (∀ k ν z a, Measurable fun x => j k ν x z a) →
      (∀ k ν x, IsCorrection (patchCells L ((2 * K) ^ G) k) (y k ν x) (j k ν x)) →
      (∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M) →
      ∀ 𝒬 : Sample d S → (Fin d → ℤ) → QuadraticForm ℝ (PairSpace d n),
      (∀ z X, Measurable fun x => 𝒬 x z X) → (∀ x z, ∀ X ∈ zeroPairs d n, 0 ≤ 𝒬 x z X) →
      (∀ q δ : ℝ, 1 ≤ q → 0 < δ → ∀ k m, lqNorm q (fun x => (volume (ellipsoid (0 : Vec d) L))⁻¹ *
          modeCost (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x) m) Q ≤
        lossFactor K T (prof q δ) δ * ENNReal.ofReal (freqSize m ^ (2 * m₀))) →
      ∃ Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞,
        IsTameFamily Q (fun q δ => max (prof q δ) 0 + G * d + c₀) K T Z ∧
        HasLoadBound Q form L (m₀ + d + 1) (seriesFamily L β y j) Z
          (fun x b y' j' => formCost (𝒬 x) b y' j') ∧
        ∀ (k : Fin d → ℤ) (x x' : Sample d S), (∀ ν, y k ν x = y k ν x' ∧ j k ν x = j k ν x') →
          (∀ z ∈ patchCells L ((2 * K) ^ G) k ∪ cellsMeeting (patch L k), 𝒬 x z = 𝒬 x' z) →
          Z k x = Z k x' := by
  set h := m₀ + d + 1 with hh
  have hh1 : d + 1 ≤ h := by omega
  obtain ⟨C, hC0, hC⟩ := exists_modeCoef_sq_bound hd h (by omega)
  obtain ⟨Kp, hKp, hpatch⟩ := exists_patches_bound (d := d) hd
  set V := volume (ellipsoid (0 : Vec d) (1 : Mat d)) with hV
  set Sd := ∑' m : Fin d → ℤ, ENNReal.ofReal ((freqSize m ^ (2 * d + 2))⁻¹) with hSd
  have hSdt : Sd ≠ ⊤ := tsum_freqSize_ne_top hd (by omega)
  set κ : ℝ≥0∞ := ENNReal.ofReal C * V with hκ
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_unit_ellipsoid_ne_top
  set A : ℝ := (κ * ENNReal.ofReal (Kp ^ d) * Sd).toReal with hA
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨Real.logb 2 (1 + A), fun G prof n S _ Q _ K T L form e β hG hK hT hL hR hβ hform
    y j hym hjm hc hbd 𝒬 h𝒬 h0 hmom => ?_⟩
  set Γ := (2 * K) ^ G with hΓdef
  have hΓ : 1 ≤ Γ := Real.one_le_rpow (by linarith) hG
  set B := volume (ellipsoid (0 : Vec d) L) with hB
  have hBeq : B = ENNReal.ofReal |L.det| * V := volume_ellipsoid _ _
  have hdet : 0 < |L.det| := abs_pos.2 hL.det_pos.ne'
  have hB0 : B ≠ 0 := by
    rw [hBeq]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 hdet).ne' volume_unit_ellipsoid_ne_zero
  have hBt : B ≠ ⊤ := by
    rw [hBeq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_unit_ellipsoid_ne_top
  set a : ℝ≥0∞ := κ * ENNReal.ofReal ((Kp * Γ) ^ d) with ha
  set Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun k x =>
    1 + a * rawZ h (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x) with hZ
  have hMm : ∀ k m, Measurable fun x =>
      B⁻¹ * modeCost (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x) m := by
    intro k m
    refine Measurable.const_mul ?_ _
    unfold modeCost
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
      measurable_formCost h𝒬 _ (hym k _) (hjm k _)
  have hRm : ∀ k, Measurable fun x =>
      rawZ h (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x) := fun k =>
    Measurable.tsum fun m => (hMm k m).const_mul _
  refine ⟨Z, ⟨fun k => ((hRm k).const_mul a).const_add 1, fun k x => le_self_add, fun k => ?_⟩,
    ?_, fun k x x' hy hq => ?_⟩
  · intro q δ hq hδ
    rw [mul_one]
    have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
    have hraw : lqNorm q (fun x => rawZ h (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x)) Q ≤
        lossFactor K T (prof q δ) δ * Sd := by
      refine (lqNorm_tsum_le' hq fun m => (hMm k m).const_mul _).trans ?_
      rw [hSd, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (hmom q δ hq hδ k m)).trans_eq ?_
      rw [mul_left_comm]
      congr 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (modeWeight_pos _ _).le)]
      congr 1
      have hw : modeWeight h m = freqSize m ^ (2 * m₀) * freqSize m ^ (2 * d + 2) := by
        rw [modeWeight, ← pow_add]
        congr 1
        omega
      have h1 : freqSize m ^ (2 * m₀) ≠ 0 := (pow_pos (freqSize_pos _) _).ne'
      rw [hw, mul_inv, mul_right_comm, inv_mul_cancel₀ h1, one_mul]
    -- remove the constant `Sd`
    have hZe : Z k = fun x => 1 + (a * Sd) *
        (Sd⁻¹ * rawZ h (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x)) := by
      have hSd0 : Sd ≠ 0 := by
        refine fun h => ?_
        have := (ENNReal.tsum_eq_zero.1 (hSd ▸ h)) (0 : Fin d → ℤ)
        rw [ENNReal.ofReal_eq_zero] at this
        exact this.not_gt (inv_pos.2 (pow_pos (freqSize_pos _) _))
      funext x
      have : ∀ R : ℝ≥0∞, a * Sd * (Sd⁻¹ * R) = a * R := fun R => by
        rw [mul_assoc, ← mul_assoc Sd, ENNReal.mul_inv_cancel hSd0 hSdt, one_mul]
      rw [this]
    rw [hZe]
    have h2K0 : (0 : ℝ) < 2 * K := by linarith
    have hX : lqNorm q (fun x =>
        Sd⁻¹ * rawZ h (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x)) Q ≤
        lossFactor K T (prof q δ) δ := by
      have hSd0 : Sd ≠ 0 := by
        refine fun h => ?_
        have := (ENNReal.tsum_eq_zero.1 (hSd ▸ h)) (0 : Fin d → ℤ)
        rw [ENNReal.ofReal_eq_zero] at this
        exact this.not_gt (inv_pos.2 (pow_pos (freqSize_pos _) _))
      rw [CompactK2.lqNorm_const_mul hq0 (ENNReal.inv_ne_top.2 hSd0)]
      refine (mul_le_mul' le_rfl hraw).trans_eq ?_
      rw [mul_left_comm, ENNReal.inv_mul_cancel hSd0 hSdt, mul_one]
    refine lqNorm_one_add_le hq hK hT hδ (mul_nonneg hG (Nat.cast_nonneg _)) hA0
      ((hRm k).const_mul _) hX (le_of_eq ?_)
    have h1 : (κ * ENNReal.ofReal (Kp ^ d) * Sd) = ENNReal.ofReal A :=
      (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top hκt
        ENNReal.ofReal_ne_top) hSdt)).symm
    have h2 : (2 * K) ^ (G * d) = Γ ^ d := by
      rw [hΓdef, Real.rpow_mul h2K0.le, Real.rpow_natCast]
    rw [ENNReal.ofReal_mul hA0, h2, ← h1, ha, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hKp) _)]
    ring
  · refine Filter.Eventually.of_forall fun x b hb => ?_
    set Y := seriesFamily L β y j with hY
    set R : (Fin d → ℤ) → ℝ≥0∞ := fun k =>
      rawZ h (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x) with hRdef
    have hone : ∀ k, formCost (𝒬 x) (fun v => Y.bump k v • b v) (Y.volt k b x)
        (Y.current k b x) ≤ κ * R k * patchIntegral form L h b k := by
      intro k
      obtain ⟨hs, hle⟩ := hC L hL β form hform k b hb
      refine (formCost_patch_le hd hL hh1 hβ hbd hc (h0 x) hb hs x).trans ?_
      have hsum : ∑' m, ENNReal.ofReal (modeWeight h m)⁻¹ *
          modeCost (𝒬 x) L k e (fun ν => y k ν x) (fun ν => j k ν x) m = B * R k := by
        rw [hRdef]
        unfold rawZ
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [← hB, mul_left_comm B, ← mul_assoc B, ENNReal.mul_inv_cancel hB0 hBt, one_mul]
      rw [hsum]
      refine (mul_le_mul' hle le_rfl).trans (le_of_eq ?_)
      have h1 : ENNReal.ofReal |L.det|⁻¹ * ENNReal.ofReal |L.det| = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hdet.le), inv_mul_cancel₀ hdet.ne',
          ENNReal.ofReal_one]
      rw [hBeq, hκ]
      calc ENNReal.ofReal C * (ENNReal.ofReal |L.det|⁻¹ * patchIntegral form L h b k) *
            (ENNReal.ofReal |L.det| * V * R k)
          = (ENNReal.ofReal |L.det|⁻¹ * ENNReal.ofReal |L.det|) *
              (ENNReal.ofReal C * V * R k * patchIntegral form L h b k) := by ring
        _ = ENNReal.ofReal C * V * R k * patchIntegral form L h b k := by rw [h1, one_mul]
    have hKΓ : 1 ≤ ENNReal.ofReal ((Kp * Γ) ^ d) :=
      ENNReal.one_le_ofReal.2 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hKp hΓ))
    constructor
    · refine (formCost_sum_le hd hL hΓ hbd hh1 hc (h0 x) hb x (hpatch L hL hR Γ hΓ)).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      refine (mul_le_mul' le_rfl (hone k)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      refine le_trans (le_of_eq ?_) le_add_self
      rw [ha, hRdef]
      ring
    · intro k
      refine (hone k).trans (mul_le_mul' (le_trans ?_ le_add_self) le_rfl)
      refine mul_le_mul' ?_ le_rfl
      rw [ha]
      exact le_mul_of_one_le_right' hKΓ
  · rw [hZ]
    dsimp only
    have e1 : (fun ν => y k ν x') = fun ν => y k ν x := funext fun ν => (hy ν).1.symm
    have e2 : (fun ν => j k ν x') = fun ν => j k ν x := funext fun ν => (hy ν).2.symm
    rw [e1, e2, rawZ_congr hL (fun ν => hc k ν x) hq]

end HDHC.LoadK6
