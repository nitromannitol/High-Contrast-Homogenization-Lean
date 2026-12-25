module

public import HDHC.Defs.Compact.Minimum
public import HDHC.Proofs.Compact.GoodPatches
public import HDHC.Proofs.Compact.FlatPriceMoments.Moments
public import HDHC.Proofs.Compact.RandomLoads.Patch

/-!
# Prices of superposed loads, and the flat price with weights

Helper of `FaceLoads.Stmt`: the price on one cell of a sum of pieces of load and correction, the
measurability of such a price, and the bound that removes the weights at the cost `T^δ`, by Hölder's
inequality with the `1+ζ` moment.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.X3

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- The price of a sum of `|T| + 1` pieces on one cell. -/
theorem loadPrice_add_sum_le {F : Level d n S} {x : Sample d S} {z : Fin d → ℤ}
    (hn : IsNetwork (F.field x z)) (hi : IsIrreducible (F.field x z)) {ι : Type*}
    (T : Finset ι) {b b₀ : Vec d → BlockVec d} {bs : ι → Vec d → BlockVec d}
    (hb : b (intVec z) = b₀ (intVec z) + ∑ k ∈ T, bs k (intVec z))
    (y : ι → Contact d n → ℝ) (h : ι → (Fin d → ℤ) → Terminal d n → ℝ)
    (hh : ∀ k ∈ T, IsZeroTotal (h k z)) :
    loadPrice F x b (∑ k ∈ T, y k) (∑ k ∈ T, h k) z ≤
      (T.card + 1 : ℕ) *
        (loadPrice F x b₀ 0 0 z + ∑ k ∈ T, loadPrice F x (bs k) (y k) (h k) z) := by
  classical
  set v : Option ι → Terminal d n → ℝ := fun o => o.elim (cellFlatVolt (b₀ (intVec z)).1)
    fun k => cellFlatVolt (bs k (intVec z)).1 + cellVolt (y k) z with hv
  set g : Option ι → Terminal d n → ℝ := fun o =>
    o.elim ((√F.U)⁻¹ • flatCurrent (b₀ (intVec z)).2)
      fun k => (√F.U)⁻¹ • (flatCurrent (bs k (intVec z)).2 + if k ∈ T then h k z else 0) with hg
  have hz : ∀ o, IsZeroTotal (g o) := by
    intro o
    cases o with
    | none => exact PriceN2.isZeroTotal_smul (WalkW10.sum_flatCurrent _) _
    | some k =>
      refine PriceN2.isZeroTotal_smul (PriceN2.isZeroTotal_add (WalkW10.sum_flatCurrent _) ?_) _
      split
      next hk => exact hh k hk
      next => simp [IsZeroTotal]
  have h1 := CompactK2.price_sum_le hn hi (Finset.insertNone T) v g hz
  have hf : cellFlatVolt (b (intVec z)).1 + cellVolt (∑ k ∈ T, y k) z =
      ∑ o ∈ Finset.insertNone T, v o := by
    rw [Finset.sum_insertNone]
    funext e
    simp only [hv, hb, Option.elim_none, Option.elim_some, cellFlatVolt, cellVolt, vecDot,
      Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib, add_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm, add_assoc]
  have hc : (√F.U)⁻¹ • (flatCurrent (b (intVec z)).2 + (∑ k ∈ T, h k) z) =
      ∑ o ∈ Finset.insertNone T, g o := by
    rw [Finset.sum_insertNone]
    simp only [hg, Option.elim_none, Option.elim_some]
    have e : ∑ k ∈ T, (√F.U)⁻¹ • (flatCurrent (bs k (intVec z)).2 + if k ∈ T then h k z else 0) =
        ∑ k ∈ T, (√F.U)⁻¹ • (flatCurrent (bs k (intVec z)).2 + h k z) :=
      Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    rw [e, ← Finset.smul_sum, ← smul_add]
    congr 1
    funext e
    simp only [hb, flatCurrent, vecDot, Prod.snd_add, Prod.snd_sum, Pi.add_apply,
      Finset.sum_apply, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
    rw [Finset.sum_comm, add_assoc]
  rw [← hf, ← hc, Finset.card_insertNone, Finset.sum_insertNone] at h1
  have h0 : ∀ o ∈ Finset.insertNone T, 0 ≤ price (F.field x z) (v o) (g o) := fun o ho =>
    PriceN2.price_nonneg hn hi _ (hz o)
  have h2 : 0 ≤ price (F.field x z) (v none) (g none) := h0 none (Finset.none_mem_insertNone)
  have h3 : ∀ k ∈ T, 0 ≤ price (F.field x z) (v (some k)) (g (some k)) := fun k hk =>
    h0 _ (Finset.some_mem_insertNone.2 hk)
  have e0 : loadPrice F x b₀ 0 0 z = ENNReal.ofReal (price (F.field x z) (v none) (g none)) := by
    have hy : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
    rw [loadPrice, unitPrice, hy, add_zero, Pi.zero_apply, add_zero]
    rfl
  have e1 : ∀ k, ∀ _ : k ∈ T, ENNReal.ofReal (price (F.field x z) (v (some k)) (g (some k))) =
        loadPrice F x (bs k) (y k) (h k) z := fun k hk => by
    simp only [hv, hg, Option.elim_some, ite_eq_left hk]
    rfl
  rw [e0, ← Finset.sum_congr rfl fun k hk => e1 k hk]
  rw [← ENNReal.ofReal_sum_of_nonneg h3, ← ENNReal.ofReal_add h2 (Finset.sum_nonneg h3),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h1

/-- The price of a random load and correction on one cell is measurable. -/
theorem aemeasurable_loadPrice {V : CellEnv d S} {c : ℝ} {F : Level d n S} (hF : IsLevel V c F)
    {b : Sample d S → Vec d → BlockVec d} {y : Sample d S → Contact d n → ℝ}
    {h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} (hb : ∀ p, Measurable fun x => b x p)
    (hy : ∀ a, Measurable fun x => y x a) (hh : ∀ z a, Measurable fun x => h x z a)
    (hz : ∀ᵐ x ∂V.law, ∀ z, IsZeroTotal (h x z)) (z : Fin d → ℤ) :
    AEMeasurable (fun x => loadPrice F x (b x) (y x) (h x) z) V.law := by
  have hU : 0 < √F.U := Real.sqrt_pos.2 (by linarith [hF.one_le])
  have hfl : ∀ a : Terminal d n,
      Measurable fun x => cellFlatVolt (b x (intVec z)).1 a := fun a => by
    have : Continuous fun v : Vec d => cellFlatVolt v a := by
      unfold cellFlatVolt vecDot; fun_prop
    exact this.measurable.comp (hb _).fst
  have hfc : ∀ a : Terminal d n,
      Measurable fun x => flatCurrent (b x (intVec z)).2 a := fun a => by
    have : Continuous fun v : Vec d => flatCurrent v a := by
      unfold flatCurrent vecDot; fun_prop
    exact this.measurable.comp (hb _).snd
  let q : Sample d S → (Terminal d n → ℝ) × (Terminal d n → ℝ) := fun x =>
    (cellFlatVolt (b x (intVec z)).1 + cellVolt (y x) z,
      (√F.U)⁻¹ • (flatCurrent (b x (intVec z)).2 + h x z))
  have hq : Measurable fun x => CubeQ1.priceForm (F.field x z) (q x) (q x) := by
    have hA : ∀ i j, Measurable fun x : Sample d S => F.field x z i j := fun i j =>
      ((hF.measurable_net i j).comp (measurable_pi_apply z)).const_mul _
    have q1 : ∀ a, Measurable fun x => (q x).1 a := fun a => (hfl a).add (hy _)
    have q2 : ∀ a, Measurable fun x => (q x).2 a := fun a => ((hfc a).add (hh z a)).const_mul _
    exact CubeQ1.measurable_priceForm hA q1 q2 q1 q2
  refine ⟨fun x => ENNReal.ofReal (CubeQ1.priceForm (F.field x z) (q x) (q x)),
    hq.ennreal_ofReal, ?_⟩
  filter_upwards [CompactK2.ae_isNetwork_isIrreducible hF, hz] with x hx hzx
  have hn : IsNetwork (F.field x z) := (hx z).1.smul (inv_nonneg.2 hU.le)
  have hi : IsIrreducible (F.field x z) :=
    CompactK2.isIrreducible_smul (hx z).2 (inv_ne_zero hU.ne')
  rw [loadPrice, unitPrice, CubeQ1.price_eq_priceForm hn hi _ (PriceN2.isZeroTotal_smul
    (PriceN2.isZeroTotal_add (WalkW10.sum_flatCurrent _) (hzx z)) _)]

/-- **The flat price with weights**: the mean of `H^q G` for a weight `H` of one cell costs only
`T^δ`, if `G` has a moment above one. -/
theorem exists_lintegral_weight_mul_le (𝔟 : CompactBase) {q ζ M δ : ℝ} (hq : 1 ≤ q) (hζ : 0 < ζ)
    (hM : 0 ≤ M) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (d : ℕ) (S : Type) [MeasurableSpace S] (V : CellEnv d S) (K T : ℝ), IsCellEnv 𝔟 K V →
      1 ≤ K → 1 ≤ T → ∀ (z : Fin d → ℤ) (X : ℝ) (G : Sample d S → ℝ≥0∞), Measurable G →
      ∫⁻ x, G x ∂V.law ≤ ENNReal.ofReal X →
      lqNorm (1 + ζ) G V.law ≤ ENNReal.ofReal ((2 * K * T) ^ M * X) →
      ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ q) * G x ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ C * T ^ δ) * ENNReal.ofReal X := by
  obtain ⟨p', hpq⟩ : ∃ p', (1 + ζ).HolderConjugate p' :=
    ⟨_, Real.HolderConjugate.conjExponent (by linarith)⟩
  have hp'1 : 1 ≤ p' := hpq.symm.lt.le
  set w : ℝ := 2 * p' * (M + 1 + 0) with hw
  obtain ⟨qZ, hqZ1, hwq⟩ : ∃ qZ : ℝ, 1 ≤ qZ ∧ w ≤ (δ / 2 - δ / 4) * qZ := by
    refine ⟨max 1 (4 * w / δ), le_max_left _ _, ?_⟩
    have h := (div_le_iff₀ hδ).1 (le_max_right 1 (4 * w / δ))
    nlinarith only [h]
  set C₁ : ℝ := max (𝔟.moment (q * qZ)) 0 with hC₁
  set M₁ : ℝ := max (𝔟.moment (q * (2 * p'))) 0 with hM₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  refine ⟨C₁ + 1 + (0 + M + M₁) + 1, by positivity, ?_⟩
  intro d S _ V K T hV hK hT z X G hGm hG hGn
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  set H : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (V.weight (x z) ^ q) with hH
  have hHm : Measurable H := LocalMin.measurable_weight_at hV z q
  set bad : Set (Sample d S) := {x | lossFactor K T C₁ (δ / 2) < H x} with hbad
  have hbm : MeasurableSet bad := measurableSet_lt measurable_const hHm
  have hbadP : V.law bad ≤ ENNReal.ofReal (T ^ (-w)) := by
    refine CompactK5.measure_lt_le_of_lqNorm (p := C₁) (η := δ / 4) hHm
      (by linarith : 0 < qZ) hK hT le_rfl hwq ?_
    refine (LocalMin.lqNorm_weight_le hV hK hq hqZ1 z).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _)
      (Real.one_le_rpow hT (by linarith))
  have hHn : lqNorm (2 * p') H V.law ≤ ENNReal.ofReal ((2 * K) ^ M₁ * T ^ (0 : ℝ)) := by
    rw [Real.rpow_zero, mul_one]
    exact LocalMin.lqNorm_weight_le hV hK hq (by linarith : (1 : ℝ) ≤ 2 * p') z
  have hGn' : lqNorm (1 + ζ) G V.law ≤
      ENNReal.ofReal ((2 * K * T) ^ M) * ENNReal.ofReal X := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg h2K0.le hT0.le) _)]
    exact hGn
  have h := CompactK5.lintegral_patch_le (μ := V.law) hpq hGm hGm hHm hbm (g := ENNReal.ofReal X)
    (C₁ := C₁) (Cf := 1) (κ := 0) (E₁ := M₁) (σ := 0) hK hT hC₁0 zero_le_one le_rfl hM hM₁0
    le_rfl hδ hG hGn' hbadP hHn
  refine le_trans (lintegral_mono fun x => ?_) h
  by_cases hx : x ∈ bad
  · rw [Set.indicator_of_mem hx]
    refine le_trans ?_ le_add_self
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, Real.rpow_zero, mul_one, one_mul]
    exact hT
  · refine le_trans ?_ le_self_add
    exact mul_le_mul_left (not_lt.1 hx) _

end HDHC.X3
