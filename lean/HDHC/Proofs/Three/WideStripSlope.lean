module

public import HDHC.Proofs.Three.WideStripSlope.None
public import HDHC.Proofs.Three.WideStripSlope.Term
public import HDHC.Statements.Three.WideStripSlope

/-!
# The terms of the first slope of a strip, for `e = 1/2`

The proof of `WideStripSlope.Stmt`; (a) for `i = 0`, (b), (c). The slope is the sum of `2N + 1`
terms of the chain; each has a correction in the cube, and the bound for the loads with `𝒢_U(b) = 1`
gives the bound for every load.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

open H8
open X7 (scaled_slopeVolt scaled_slopeCurrent)

theorem WideStripSlope.proof : WideStripSlope.Stmt := by
  intro d 𝔟 E₀ β m₀ hd h𝔟 hE₀ hβ hm₀ hCB ρ χ hρ hχ δ hδ
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₂₀, hC₂₀, hterm⟩ := exists_term_cost d β m₀ hd hβ hm₀
  refine ⟨max 1 ⌈8 * C₂₀ / δ⌉₊, le_max_left _ _, ?_⟩
  intro N c E hN hc hE
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNC : 2 * C₂₀ / N ≤ δ / 4 := by
    have h1 : 8 * C₂₀ / δ ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ hN0]
    linarith
  obtain ⟨C₁, hC₁, hterm⟩ :=
    hterm 𝔟 E₀ h𝔟 hE₀ hCB N c E hN1 hc hE ρ χ hρ hχ δ hδ hNC
  obtain ⟨A, -, hlev⟩ := exists_level_data d 𝔟 E₀ β hd hE₀ hβ c E hc hE
  refine ⟨C₁, hC₁, fun Cw M hCw => ?_⟩
  obtain ⟨Ct, hCt, hterm⟩ := hterm Cw M hCw
  obtain ⟨C0, hC0, hnone⟩ :=
    exists_none_cost d 𝔟 E₀ β m₀ hd h𝔟 hE₀ hβ hm₀ hCB ρ χ hρ hχ N hN1 c E hc hE δ hδ M
  set κ : ℝ := (2 * N + 1) ^ 2 with hκ
  have hκ1 : 1 ≤ κ := one_le_pow₀ (by
    have : (0 : ℝ) ≤ N := hN0.le
    linarith)
  refine ⟨C0 + Ct + κ, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF _ G hG b u₁ u₂ hu z₀ L ξ _ w hξ X
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hw : w = (2 * K) ^ Cw * F.U ^ (β + 1 / 2) := rfl
  have hUw0 : F.U ≤ F.U ^ (β + 1 / 2) := by
    conv_lhs => rw [← Real.rpow_one F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith [hβ.half_lt])
  have hUw1 : F.U ≤ w := by
    rw [hw]
    exact hUw0.trans (le_mul_of_one_le_left (Real.rpow_nonneg hU0.le _)
      (Real.one_le_rpow h2K (hC₁.trans hCw)))
  have hw1 : 1 ≤ w := hU.trans hUw1
  have hUw : F.U ≤ w ^ 2 := hUw1.trans (by nlinarith)
  have hnet : HasNetworks V F := hasNetworks_of_level 𝔟 hd hc hn hK hV hF
  have hGl : ∀ i ≤ N, ((G i).L β (1 / 2) E K).PosDef := fun i hi =>
    (hlev n S V K hn hK hV F (G i) hF (hG.level i hi) (U_le_of_list hG hi)).posDef
  set R : ℝ≥0∞ := ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) with hR
  have e : lossFactor K F.U (C0 + Ct + κ) δ * ENNReal.ofReal (w * F.form b * (L : ℝ) ^ (d - 1)) =
      ENNReal.ofReal (F.form b) * (lossFactor K F.U (C0 + Ct + κ) δ * R) := by
    have h0 : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
    rw [mul_left_comm (ENNReal.ofReal (F.form b)), hR, ← ENNReal.ofReal_mul h0]
    congr 2
    ring
  rw [e]
  refine normalize (𝔟 := 𝔟) (c := c) (K := K) hd hc hn hK hV hF hnet (ρ := ρ) (θ := ξ) hχ
    (Lm := fun i : Fin (N + 1) => (G i).L β (1 / 2) E K)
    (fun i => hGl i (Nat.lt_succ_iff.1 i.2)) (Km := fun (i : Fin N) _ => (G i).Km)
    (fun X z a => X.slopeVolt z a) (fun X z a => X.slopeCurrent z a)
    (fun X t z a => scaled_slopeVolt X t z a) (fun X t z a => scaled_slopeCurrent X t z a)
    (fun X hX z a => (zeroData_vanish hd1 hX z a).2.2.1)
    (fun X hX z a => (zeroData_vanish hd1 hX z a).2.2.2) ?_ b u₁ u₂ hu
  intro b' v₁ v₂ hb' hv
  -- one correction for each term of the chain
  have hk : ∀ k : Option (Fin N × Bool), ∃ (y : Sample d S → Contact d n → ℝ)
      (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ), IsCubeCorrection V z₀ L y h ∧
      HasCost V F z₀ L
        (fun x z a => termVolt (listCut F β (1 / 2) E K N G ρ χ ξ b' v₁ v₂ x) k z a +
          cellVolt (y x) z a)
        (fun x z a => termCurr (listCut F β (1 / 2) E K N G ρ χ ξ b' v₁ v₂ x) k z a + h x z a)
        (lossFactor K F.U (C0 + Ct) δ * R) := by
    intro k
    rcases k with _ | ⟨i, ς⟩
    · refine ⟨0, 0, ⟨fun _ => measurable_const, fun _ _ => measurable_const,
        .of_forall fun _ => IsCorrection.zero _⟩, ?_⟩
      have h := hnone n S V K hn hK hV F hF G hG b' v₁ v₂ hb' hv z₀ L ξ w hw1 hUw hξ
      refine (hasCost_congr h (.of_forall fun x z _ => ⟨?_, ?_⟩)).mono
        (mul_le_mul_left (lossFactor_mono hK hU0.le (le_add_of_nonneg_right hCt)) _)
      · funext a
        simp [cellVolt]
      · funext a
        simp
    · obtain ⟨y, h, hcor, hcost⟩ :=
        hterm n S V K hn hK hV F hF G hG b' v₁ v₂ hb' hv z₀ L ξ hξ i ς
      exact ⟨y, h, hcor, hcost.mono
        (mul_le_mul_left (lossFactor_mono hK hU0.le (le_add_of_nonneg_left hC0)) _)⟩
  choose y h hcor hcost using hk
  refine ⟨fun x => ∑ k, y k x, fun x => ∑ k, h k x, ⟨fun y' => ?_, fun z a => ?_, ?_⟩, ?_⟩
  · simp only [Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ => (hcor k).measurable_volt y'
  · simp only [Finset.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ => (hcor k).measurable_current z a
  · have hall : ∀ᵐ x ∂V.law, ∀ k, IsCorrection (cubeCells z₀ L) (y k x) (h k x) :=
      ae_all_iff.2 fun k => (hcor k).isCorrection
    filter_upwards [hall] with x hx
    exact IsCorrection.sum Finset.univ hx
  have hsum := hasCost_sum hnet (Finset.univ : Finset (Option (Fin N × Bool)))
    (fun k _ => hcost k)
  refine (hasCost_congr hsum (.of_forall fun x z _ => ⟨?_, ?_⟩)).mono ?_
  · funext a
    have e1 : cellVolt (∑ k, y k x) z a = ∑ k, cellVolt (y k x) z a := by
      simp only [cellVolt, Finset.sum_apply]
    change (∑ k, termVolt (listCut F β (1 / 2) E K N G ρ χ ξ b' v₁ v₂ x) k z a) +
      cellVolt (∑ k, y k x) z a = _
    rw [e1, ← Finset.sum_add_distrib, Finset.sum_apply]
  · funext a
    change (∑ k, termCurr (listCut F β (1 / 2) E K N G ρ χ ξ b' v₁ v₂ x) k z a) +
      (∑ k, h k x) z a = _
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib, Finset.sum_apply]
  have hcard : (Finset.univ : Finset (Option (Fin N × Bool))).card = 2 * N + 1 := by
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have e2 : ((2 * N + 1 : ℕ) : ℝ≥0∞) * ((2 * N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal κ := by
    rw [hκ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rw [sq]
  rw [e2]
  exact const_mul_lossFactor_le hK hU0.le hκ1

end HDHC
