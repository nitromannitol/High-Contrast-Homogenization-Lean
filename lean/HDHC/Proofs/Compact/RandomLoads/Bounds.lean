module

public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.RadiusCovering.Cost
public import HDHC.Proofs.Walk.StationaryCancellation.Flat

/-!
# Costs of superposed corrections, and Hölder for an unlikely part

Helper of `RandomLoads.Stmt`: the cost of a sum of corrections of which only boundedly many act on a
cell, and the mean of `H N` on a set of small measure.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK5

open CompactK2

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-! ## The cost of a sum of corrections -/

/-- If on each cell only `M` of the pieces of load and correction act, the cost of the sum is at
most `M` times the sum of the costs. -/
theorem massCost_sum_le (V : CellEnv d S) (F : Level d n S) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z))
    {m : Contact d n → ℝ} (hm : ∀ y, 0 ≤ m y) {t a : ℝ} (ht : 0 ≤ t)
    {ι : Type*} [DecidableEq ι] (T : Finset ι) (b : Vec d → BlockVec d)
    (bs : ι → Vec d → BlockVec d) (hb : ∀ z, b (intVec z) = ∑ k ∈ T, bs k (intVec z))
    (y : ι → Contact d n → ℝ) (h : ι → (Fin d → ℤ) → Terminal d n → ℝ)
    (hh : ∀ k z, IsZeroTotal (h k z)) (I : (Fin d → ℤ) → Finset ι)
    (hI : ∀ k ∈ T, ∀ z, k ∉ I z → bs k (intVec z) = 0 ∧ cellVolt (y k) z = 0 ∧ h k z = 0)
    {M : ℕ} (hM : ∀ z, (I z).card ≤ M) :
    massCost V F m t a x b (∑ k ∈ T, y k) (∑ k ∈ T, h k) ≤
      M * ∑ k ∈ T, massCost V F m t a x (bs k) (y k) (h k) := by
  unfold massCost
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_right ?_ _
  set T' := T.filter (· ∈ I z) with hT'
  have hT'M : (T'.card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2).trans (hM z)
  have hoff : ∀ k ∈ T, k ∉ T' → bs k (intVec z) = 0 ∧ cellVolt (y k) z = 0 ∧ h k z = 0 :=
    fun k hk hk' => hI k hk z fun hkI => hk' (Finset.mem_filter.2 ⟨hk, hkI⟩)
  have hsub : T' ⊆ T := Finset.filter_subset _ _
  have hf : cellFlatVolt (b (intVec z)).1 + cellVolt (∑ k ∈ T, y k) z =
      ∑ k ∈ T', (cellFlatVolt (bs k (intVec z)).1 + cellVolt (y k) z) := by
    rw [Finset.sum_subset hsub fun k hk hk' => ?_]
    · funext e
      simp only [hb z, cellFlatVolt, cellVolt, vecDot, Prod.fst_sum, Finset.sum_apply,
        Pi.add_apply, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    · obtain ⟨h1, h2, -⟩ := hoff k hk hk'
      rw [h1, h2, add_zero]
      funext e
      simp [cellFlatVolt, vecDot]
  have hg : (√F.U)⁻¹ • (flatCurrent (b (intVec z)).2 + (∑ k ∈ T, h k) z) =
      ∑ k ∈ T', (√F.U)⁻¹ • (flatCurrent (bs k (intVec z)).2 + h k z) := by
    rw [Finset.sum_subset hsub fun k hk hk' => ?_]
    · rw [← Finset.smul_sum]
      congr 1
      funext e
      simp only [hb z, flatCurrent, vecDot, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    · obtain ⟨h1, -, h3⟩ := hoff k hk hk'
      rw [h1, h3, add_zero]
      have : (flatCurrent (0 : BlockVec d).2 : Terminal d n → ℝ) = 0 := by
        funext e
        simp [flatCurrent, vecDot]
      rw [this, smul_zero]
  have hzero : ∀ k (e : Terminal d n → ℝ), IsZeroTotal e →
      IsZeroTotal ((√F.U)⁻¹ • (flatCurrent (bs k (intVec z)).2 + e)) := fun k e he =>
    PriceN2.isZeroTotal_smul (PriceN2.isZeroTotal_add (WalkW10.sum_flatCurrent _) he) _
  have hprice : loadPrice F x b (∑ k ∈ T, y k) (∑ k ∈ T, h k) z ≤
      M * ∑ k ∈ T, loadPrice F x (bs k) (y k) (h k) z := by
    have h1 := price_sum_le (hx z).1 (hx z).2 T'
      (fun k => cellFlatVolt (bs k (intVec z)).1 + cellVolt (y k) z)
      (fun k => (√F.U)⁻¹ • (flatCurrent (bs k (intVec z)).2 + h k z))
      fun k => hzero k _ (hh k z)
    rw [← hf, ← hg] at h1
    have hnn : ∀ k, 0 ≤ unitPrice F.U (F.field x z)
        (cellFlatVolt (bs k (intVec z)).1 + cellVolt (y k) z)
        (flatCurrent (bs k (intVec z)).2 + h k z) := fun k =>
      PriceN2.price_nonneg (hx z).1 (hx z).2 _ (hzero k _ (hh k z))
    refine (ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right hT'M
      (Finset.sum_nonneg fun k _ => hnn k)))).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine mul_le_mul_right ?_ _
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k).le.trans
      (Finset.sum_le_sum_of_subset hsub)
  have hface : ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * (∑ k ∈ T, y k) y' ^ 2) ≤
      M * ∑ k ∈ T, ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * y k y' ^ 2) := by
    have hnn : ∀ k, 0 ≤ t⁻¹ * faceSum z fun y' => m y' * y k y' ^ 2 := fun k =>
      mul_nonneg (inv_nonneg.2 ht) (Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _))
    have h1 : t⁻¹ * (faceSum z fun y' => m y' * (∑ k ∈ T, y k) y' ^ 2) ≤
        M * ∑ k ∈ T, t⁻¹ * faceSum z fun y' => m y' * y k y' ^ 2 := by
      rw [← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht)
      unfold faceSum
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hm _)
      have hy : ∀ k ∈ T, k ∉ T' → y k (z, p) = 0 := by
        intro k hk hk'
        have h2 := (hoff k hk hk').2.1
        have h3 : ∀ e, y k (glue z e) = 0 := fun e => congrFun h2 e
        have h4 := h3 ⟨p.1, true, p.2⟩
        simpa [glue] using h4
      rw [Finset.sum_apply, ← Finset.sum_subset hsub hy]
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      exact mul_le_mul hT'M (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add hprice hface

/-! ## Unlikely parts -/

/-- Hölder's and then the Cauchy-Schwarz inequality: the mean of `N H` on a set of small
measure. -/
theorem setLIntegral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℝ}
    (hpq : p.HolderConjugate q) {N H : Ω → ℝ≥0∞} (hN : Measurable N) (hH : Measurable H)
    {G : Set Ω} (hG : MeasurableSet G) :
    ∫⁻ x, G.indicator (fun x => H x * N x) x ∂μ ≤
      lqNorm p N μ * (μ G ^ (1 / (2 * q)) * lqNorm (2 * q) H μ) := by
  have hq0 : 0 < q := hpq.symm.pos
  have h1 : (fun x => G.indicator (fun x => H x * N x) x) = N * G.indicator H := by
    funext x
    by_cases hx : x ∈ G <;> simp [hx, mul_comm]
  rw [h1]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hN.aemeasurable
    (hH.indicator hG).aemeasurable).trans (mul_le_mul_right ?_ _)
  have h2 : (fun x => G.indicator H x ^ q) =
      (G.indicator (fun _ => 1)) * fun x => H x ^ q := by
    funext x
    by_cases hx : x ∈ G <;> simp [hx, ENNReal.zero_rpow_of_pos hq0]
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h22
    (f := G.indicator fun _ => (1 : ℝ≥0∞)) (g := fun x => H x ^ q)
    (measurable_const.indicator hG).aemeasurable (hH.pow_const q).aemeasurable
  have h4 : ∫⁻ x, G.indicator (fun _ => (1 : ℝ≥0∞)) x ^ (2 : ℝ) ∂μ = μ G := by
    have : (fun x => G.indicator (fun _ => (1 : ℝ≥0∞)) x ^ (2 : ℝ)) =
        G.indicator fun _ => 1 := by
      funext x
      by_cases hx : x ∈ G <;> simp [hx]
    rw [this, lintegral_indicator_const hG, one_mul]
  have h5 : ∫⁻ x, (H x ^ q) ^ (2 : ℝ) ∂μ = ∫⁻ x, H x ^ (2 * q) ∂μ :=
    lintegral_congr fun x => by rw [← ENNReal.rpow_mul, mul_comm q]
  rw [h4, h5, ← h2] at h3
  refine (ENNReal.rpow_le_rpow h3 (one_div_nonneg.2 hq0.le)).trans_eq ?_
  rw [lqNorm, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  congr 2 <;> ring

end HDHC.CompactK5
