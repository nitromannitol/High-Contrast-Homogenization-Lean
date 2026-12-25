module

public import HDHC.Statements.Walk.IterationLimit
public import HDHC.Proofs.Walk.AssemblyIteration
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.IterationNumbers
public import HDHC.Proofs.Walk.LimitUnique
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Walk.IterationLimit.Higher
public import HDHC.Proofs.Walk.IterationLimit.Solution

/-!
# The abstract iteration: proof

Target `IterationLimit.Stmt`: With `q = 2^{-σ/2}` and `𝖭² = sup_J N_J²`, step 1
(`iterationDecay_of`) gives `x_j ≤ (1-q)²/8 q^{2j} 𝖭²`, so `𝒟(v_j)` decays geometrically. The
differences of `u_{T_j}` converge to those of `u`, `𝒟(u_{T_j} - u) ≤ q^{2j+2} 𝖭² / 64` and `𝖭² ≤ 3
𝒟(u)`; the weights are removed by (6.16).
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped ENNReal

namespace HDHC

namespace W9

/-- Item 4 of (6.14)-abs before the scale `M` is replaced by `3 𝒟(u)`. -/
theorem limit_weighted (d : ℕ) (s : WalkConst) (hd : 1 ≤ d) (ca cq b σ a r δ : ℝ) (k : ℕ)
    (hb : 1 ≤ b) (hσ : σ ≤ 1) (ha : 0 < a) (haσ : a < σ) (hr : 1 ≤ r) (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
      (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (T₀ M : ℝ),
      MassiveFacts E p K U ca cq → 1 ≤ T₀ → U ≤ T₀ → T₀ ≤ (2 * K * U) ^ b →
      Levels E p T₀ σ M → ∀ u : Sample d S → Contact d n → ℝ,
      (∀ y, Measurable fun x => u x y) → (∀ᵐ x ∂E.law, ∀ y y', Tendsto (fun j =>
        E.volt p (dyadicTime T₀ j) x y - E.volt p (dyadicTime T₀ j) x y') atTop
          (𝓝 (u x y - u x y'))) →
      (∀ j, ∫⁻ x, weightMax E k r x *
          (ENNReal.ofReal
              (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) +
            ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
              faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2)) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ c * U ^ δ * 2 ^ (-(a * j))) * ENNReal.ofReal (M / 3)) ∧
      ∫⁻ x, weightMax E k r x * ENNReal.ofReal (cellE (E.field x) 0 (u x)) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ c * U ^ δ) * ENNReal.ofReal (M / 3) := by
  set δ' : ℝ := min (δ / b) (σ - a) with hδ'
  have hb0 : 0 < b := by linarith
  have hδ'0 : 0 < δ' := lt_min (div_pos hδ hb0) (by linarith)
  have hδ'1 : b * δ' ≤ δ := by
    have := (le_div_iff₀ hb0).1 (min_le_left (δ / b) (σ - a) : δ' ≤ _)
    linarith
  obtain ⟨c, hc0, hw⟩ := weighted_level LossMoments.proof d s hd ca cq r δ' σ a k hr hδ'0 hσ
    (by have := min_le_right (δ / b) (σ - a); rw [hδ']; linarith)
  set q : ℝ := 2 ^ (-(a / 2)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set G : ℝ := 1 + ((1 - q) ^ 2)⁻¹ with hG
  have hG1 : 1 ≤ G := le_add_of_nonneg_right (inv_nonneg.2 (sq_nonneg _))
  refine ⟨c + δ + 6 * G, ?_⟩
  intro n S _ _ E K U hK hU hE p T₀ M hf hT hUT hTb hL u hum hlim
  have hM := hL.nonneg
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : 0 < T₀ := by linarith
  have htj : ∀ j, 1 ≤ dyadicTime T₀ j := fun j => hT.trans (dyadicTime_ge hT j)
  set Y : Sample d S → ℝ≥0∞ := weightMax E k r with hY
  have hYm : Measurable Y := measurable_weightMax hE k r
  have hYt : ∀ x, Y x ≠ ∞ := weightMax_ne_top k (by linarith)
  set C : ℝ := (2 * K) ^ c * T₀ ^ δ' * M with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (by positivity)) hM
  have hqpow : ∀ i : ℕ, q ^ (2 * i) = 2 ^ (-(a * i)) := by
    intro i
    rw [hq, ← Real.rpow_natCast (2 ^ (-(a / 2))) (2 * i), ← Real.rpow_mul zero_le_two]
    push_cast
    ring_nf
  have hlev : ∀ (j : ℕ) (Z : Sample d S → ℝ≥0∞), Measurable Z →
      ∫⁻ x, Z x ∂E.law ≤ ENNReal.ofReal (2 ^ (-(σ * j)) * M) →
      lqNorm 2 Z E.law ≤ ENNReal.ofReal ((2 * K) ^ (cq + ca + 2) * dyadicTime T₀ j ^ 3 * M) →
      ∫⁻ x, Y x * Z x ∂E.law ≤ ENNReal.ofReal (C * 2 ^ (-(a * j))) := by
    intro j Z hZ h1 h2
    refine (hw n S E K U hK hU hE T₀ M hT hM j Z hZ h1 h2).trans (le_of_eq ?_)
    rw [hC]
    ring_nf
  have hcellv : ∀ j, ∫⁻ x, Y x * cellPart E p T₀ j x ∂E.law ≤
      ENNReal.ofReal (C * 2 ^ (-(a * j))) := fun j =>
    hlev j _ (measurable_cellPart hE hf hT j) (lintegral_cellPart_le hL j)
      (lqNorm_cellPart_le hE hf hK (by linarith) hT hUT hL j)
  -- the tail
  have htail : ∀ j, ∫⁻ x, Y x * ENNReal.ofReal
        (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) ∂E.law ≤
      ENNReal.ofReal (C * q ^ (2 * j + 2) / (1 - q) ^ 2) := fun j =>
    tail_bound hE (fun j y => hf.measurable_volt (htj j) y) hlim hYm hYt hq0 hq1 hC0
      (fun i => (hcellv (i + 1)).trans (le_of_eq (by rw [hqpow]))) j
  have htail' : ∀ j : ℕ,
      C * q ^ (2 * j + 2 : ℕ) / (1 - q) ^ 2 ≤ C * 2 ^ (-(a * j)) * (G - 1) := by
    intro j
    have h1 : q ^ (2 * j + 2 : ℕ) ≤ 2 ^ (-(a * j)) := by
      rw [← hqpow]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    rw [hG, add_sub_cancel_left, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0)
      (inv_nonneg.2 (sq_nonneg _))
  -- the constant
  have hfin : C * (6 * G) ≤ (2 * K) ^ (c + δ + 6 * G) * U ^ δ * M := by
    have h1 : T₀ ^ δ' ≤ (2 * K) ^ δ * U ^ δ := by
      refine (Real.rpow_le_rpow hT0.le hTb hδ'0.le).trans ?_
      rw [← Real.rpow_mul (mul_nonneg h2K0.le (by linarith)),
        ← Real.mul_rpow h2K0.le (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) hδ'1
    have h2 : 6 * G ≤ (2 * K) ^ (6 * G) := le_rpow_self_of_two_le h2K (by linarith)
    rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
    calc C * (6 * G) = (2 * K) ^ c * T₀ ^ δ' * (6 * G) * M := by rw [hC]; ring
      _ ≤ (2 * K) ^ c * ((2 * K) ^ δ * U ^ δ) * (2 * K) ^ (6 * G) * M := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by linarith)
            (mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (Real.rpow_nonneg (by linarith) _)))) hM
      _ = _ := by ring
  have hUd : 0 ≤ U ^ δ := Real.rpow_nonneg (by linarith) _
  refine ⟨fun j => ?_, ?_⟩
  · have hZm : Measurable fun x => ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
        faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2) :=
      ((measurable_faceMass hE (hf.meas _ (htj j)) 0).const_mul _).ennreal_ofReal
    have hZ1 : ∫⁻ x, ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
          faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2) ∂E.law ≤
        ENNReal.ofReal (2 ^ (-(σ * j)) * M) := by
      refine le_trans (le_of_eq ?_) (hL.corr j)
      simp only [ENNReal.ofReal_mul (inv_nonneg.2 (zero_le_one.trans (htj j)))]
      exact lintegral_const_mul _
        (measurable_faceMass hE (hf.meas _ (htj j)) 0).ennreal_ofReal
    have hZ2 : lqNorm 2 (fun x => ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
          faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K) ^ (cq + ca + 2) * dyadicTime T₀ j ^ 3 * M) := by
      set t := dyadicTime T₀ j with ht
      have ht1 : 1 ≤ t := htj j
      have h1 : lqNorm 2 (fun x => ENNReal.ofReal (t⁻¹ *
            faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law ≤
          lqNorm 2 (fun x => ENNReal.ofReal
            (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
        filter_upwards [mass_nonneg_ae hE] with x hm
        refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) zero_le_two
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hm _) (sq_nonneg _)) (inv_le_one_of_one_le₀ ht1)
      refine h1.trans ((le_add_self.trans (hf.moment t ht1)).trans
        (ENNReal.ofReal_le_ofReal ?_))
      have hp := vecNormSq_le_scale hf (by linarith) (by linarith) hT hL
      have hp0 : 0 ≤ vecNormSq p := by
        rw [vecNormSq, vecDot]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
      have h2 : vecNormSq p ≤ (2 * K) ^ (ca + 2) * t * M := by
        refine hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (hUT.trans (dyadicTime_ge hT j)) (by linarith) (by positivity)) hM)
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity)
        (sq_nonneg _))).trans (le_of_eq ?_)
      rw [show cq + ca + 2 = cq + (ca + 2) by ring, Real.rpow_add h2K0 cq]
      ring
    have hcorr := hlev j _ hZm hZ1 hZ2
    simp only [mul_add]
    rw [lintegral_add_right _ (hYm.fun_mul hZm)]
    refine (add_le_add (htail j) hcorr).trans ?_
    have h3 : 0 ≤ C * 2 ^ (-(a * j)) := mul_nonneg hC0 (by positivity)
    have h4 : 0 ≤ C * q ^ (2 * j + 2 : ℕ) / (1 - q) ^ 2 :=
      div_nonneg (mul_nonneg hC0 (by positivity)) (sq_nonneg _)
    rw [← ENNReal.ofReal_add h4 h3, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg (by positivity) hUd) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := htail' j
    have h6 : C * G ≤ (2 * K) ^ (c + δ + 6 * G) * U ^ δ * (M / 3) := by
      have : 0 ≤ C * G := mul_nonneg hC0 (by linarith)
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 2 ^ (-(a * j)))
    linear_combination h5 + h7
  · have h0 : dyadicTime T₀ 0 = T₀ := by simp [dyadicTime]
    have hXm : Measurable fun x => Y x * cellPart E p T₀ 0 x :=
      hYm.fun_mul (measurable_cellPart hE hf hT 0)
    have hvm : Measurable fun x => Y x * ENNReal.ofReal
        (cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y) :=
      hYm.fun_mul (measurable_cellE hE (fun y => (hf.measurable_volt hT y).sub (hum y))
        0).ennreal_ofReal
    have hpt : ∀ᵐ x ∂E.law, Y x * ENNReal.ofReal (cellE (E.field x) 0 (u x)) ≤
        2 * (Y x * cellPart E p T₀ 0 x) + 2 * (Y x * ENNReal.ofReal
          (cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y)) := by
      filter_upwards [hE.isNetworkField] with x hnet
      have hn := (hnet.regular 0).isNetwork
      have h1 : ∀ v : Contact d n → ℝ, 0 ≤ cellE (E.field x) 0 v := fun v => cellE_nonneg hn v
      have h2 : cellE (E.field x) 0 (u x) ≤ 2 * cellE (E.field x) 0 (E.volt p T₀ x) +
          2 * cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y := by
        have e : cellVolt (u x) 0 = cellVolt (E.volt p T₀ x) 0 -
            cellVolt (fun y => E.volt p T₀ x y - u x y) 0 := by
          funext a
          simp only [cellVolt, Pi.sub_apply, sub_sub_cancel]
        simp only [cellE]
        rw [e]
        exact energy_sub_le_two hn _ _
      rw [mul_left_comm 2, mul_left_comm 2, ← mul_add]
      refine mul_le_mul_right ?_ _
      simp only [cellPart]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
          (mul_nonneg zero_le_two (h1 _)) (mul_nonneg zero_le_two (h1 _))]
      exact ENNReal.ofReal_le_ofReal h2
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (hXm.const_mul _), lintegral_const_mul _ hXm,
      lintegral_const_mul _ hvm]
    have h1 := htail 0
    rw [h0] at h1
    refine (add_le_add (mul_le_mul_right (hcellv 0) _) (mul_le_mul_right h1 _)).trans ?_
    have h3 : 0 ≤ C * 2 ^ (-(a * (0 : ℕ))) := mul_nonneg hC0 (by positivity)
    have h4 : 0 ≤ C * q ^ (2 * 0 + 2 : ℕ) / (1 - q) ^ 2 :=
      div_nonneg (mul_nonneg hC0 (by positivity)) (sq_nonneg _)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two h3)
        (mul_nonneg zero_le_two h4), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hUd)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := htail' 0
    have e : C * 2 ^ (-(a * (0 : ℕ))) = C := by simp
    rw [e] at h5 ⊢
    linarith

end W9

open W9 Classical in
/-- (6.14)-abs. -/
theorem IterationLimit.proof : IterationLimit.Stmt := by
  intro d s hd
  have hdec := iterationDecay_of IterationNumbers.proof EnergyIdentity.proof SplitAverage.proof
    AffineEnvironment.proof
  obtain ⟨ca, cq, haff⟩ := AffineEnvironment.proof d s hd
  refine ⟨ca + 2, fun N a hboot b hb => ?_⟩
  have hσ1 : a N < 1 := hboot.lt_one
  have hσ0 : 0 < a N := by
    have : ∀ i, 1 ≤ i → i ≤ N → 0 < a i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro h
        have := hboot.lt_succ 0 (by omega)
        rwa [hboot.zero] at this
      | succ i hi ih =>
        intro h
        exact (ih (by omega)).trans (hboot.lt_succ i (by omega))
    exact this N hboot.pos le_rfl
  set σ : ℝ := a N with hσ
  set cw : ℝ → ℝ → ℕ → ℝ → ℝ := fun a' r k δ =>
    if h : 0 < a' ∧ a' < σ ∧ 1 ≤ r ∧ 0 < δ then
      Classical.choose (limit_weighted d s hd ca (cq 2) b σ a' r δ k hb hσ1.le h.1 h.2.1 h.2.2.1
        h.2.2.2)
    else 0 with hcw
  obtain ⟨ch, hch0, hhigh⟩ := higher_bound ca (cq 2) σ hσ0 hσ1
  refine ⟨cw, ch + b + 4, ?_⟩
  intro n S _ _ E K U hK hU hE _ p T₀ hUT hTb π O Ξ η hI
  have hT : 1 ≤ T₀ := hU.trans hUT
  have hU0 : 0 < U := by linarith
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have htj : ∀ j, 1 ≤ dyadicTime T₀ j := fun j => hT.trans (dyadicTime_ge hT j)
  have h0 : dyadicTime T₀ 0 = T₀ := by simp [dyadicTime]
  have haffT := fun t (ht : 1 ≤ t) => haff n S E K U hK hU hE p t ht
  have hidn := fun t (ht : 1 ≤ t) => EnergyIdentity.proof d s hd n S E K U hK hU hE p t ht
  have hf : MassiveFacts E p K U ca (cq 2) :=
    { meas := fun t ht => (haffT t ht).1
      stat := fun t ht => (haffT t ht).2.1
      diff := fun t ht => (haffT t ht).2.2.1
      bdd := fun t ht => (haffT t ht).2.2.2.1
      slope := fun t ht => (haffT t ht).2.2.2.2.2.2.2.1
      moment := fun t ht => (haffT t ht).2.2.2.2.2.2.2.2 2 one_le_two
      equation := fun t ht => (hidn t ht).2.2.2.2.2.2 }
  obtain ⟨hD0, hdecay⟩ := hdec d s N a hd hboot n S E K U hK hU hE p T₀ hT π O Ξ η hI
  rw [← hσ] at hdecay
  -- the scale `M = sup_J N_J²`
  set N2 : ℝ≥0∞ := ⨆ J, E.energyMax p T₀ J with hN2
  have hN2le : N2 ≤ ENNReal.ofReal (16 / 9) * E.meanEnergy (E.volt p T₀) :=
    iSup_le fun J => (hdecay J).1
  have hN2b : ENNReal.ofReal (16 / 9) * E.meanEnergy (E.volt p T₀) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD0.ne
  have hN2t : N2 ≠ ∞ := ne_top_of_le_ne_top hN2b hN2le
  set M : ℝ := N2.toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMN : ENNReal.ofReal M = N2 := ENNReal.ofReal_toReal hN2t
  have hmaxN : ∀ J, E.energyMax p T₀ J ≤ ENNReal.ofReal M := fun J => by
    rw [hMN]
    exact le_iSup (fun J => E.energyMax p T₀ J) J
  set q : ℝ := 2 ^ (-σ / 2) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ (-(σ * j)) = q ^ (2 * j) := by
    intro j
    rw [hq, ← Real.rpow_natCast (2 ^ (-σ / 2)) (2 * j), ← Real.rpow_mul zero_le_two]
    push_cast
    ring_nf
  set th : ℝ := bootTarget σ with hth
  have hthq : th = (1 - q) ^ 2 / 8 := rfl
  have hth0 : 0 ≤ th := by
    rw [hthq]
    positivity
  have hth1 : th ≤ 1 / 8 := by
    have := pow_le_one₀ (n := 2) (by linarith : (0 : ℝ) ≤ 1 - q) (by linarith)
    rw [hthq]
    linarith
  have hslope : ∀ j, E.slopeEnergy p (dyadicTime T₀ j) ≤ ENNReal.ofReal M := fun j =>
    le_trans (Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
      (Finset.mem_range.2 (Nat.lt_succ_self j))) (hmaxN j)
  have hcorr : ∀ j : ℕ, E.corrLevel p T₀ j ≤ ENNReal.ofReal (th * 2 ^ (-(σ * j)) * M) := by
    intro j
    refine ((hdecay j).2 j le_rfl).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hth0 (by positivity))]
    exact mul_le_mul_right (hmaxN j) _
  have hincr : ∀ j : ℕ, E.meanEnergy (E.increment p T₀ (j + 1)) ≤
      ENNReal.ofReal (th * M / 8 * q ^ (2 * (j + 1))) := by
    intro j
    refine ((hidn T₀ hT).2.1 (j + 1) (by omega)).trans ?_
    refine (ENNReal.div_le_div_right (hcorr (j + 1)) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_div_of_pos (by norm_num), hpow]
    congr 1
    ring
  have hL : Levels E p T₀ σ M :=
    { nonneg := hM0
      corr := fun j => (hcorr j).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (by linarith)) hM0))
      incr := fun j => by
        refine (hincr j).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hpow, mul_comm (q ^ _)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_right hth1 hM0
        linarith
      slope := hslope }
  -- the limit
  have hD : ∀ j, E.meanEnergy (E.increment p T₀ (j + 1)) ≤ ENNReal.ofReal (M * q ^ (2 * j)) := by
    intro j
    refine (hL.incr j).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) hM0
  obtain ⟨u, hum, hust, hlim⟩ := exists_limit hE hd (fun j => hf.measurable_volt (htj j))
    (fun j => hf.stat _ (htj j)) hq0 hq1 hM0 hD
  have htail : ∀ j : ℕ, E.meanEnergy (fun x y => E.volt p (dyadicTime T₀ j) x y - u x y) ≤
      ENNReal.ofReal (M * q ^ (2 * j + 2) / 64) := by
    intro j
    have h := tail_bound hE (fun j y => hf.measurable_volt (htj j) y) hlim
      (Y := fun _ => 1) measurable_const (fun _ => ENNReal.one_ne_top) hq0 hq1
      (C := th * M / 8) (by positivity) (fun i => by
        simp only [one_mul]
        exact hincr i) j
    simp only [one_mul] at h
    refine h.trans (le_of_eq ?_)
    have : 1 - q ≠ 0 := by linarith
    rw [hthq]
    congr 1
    field_simp
    ring
  set e : ℝ≥0∞ := E.meanEnergy u with he
  have hdm : ∀ j y, Measurable fun x => E.volt p (dyadicTime T₀ j) x y - u x y := fun j y =>
    (hf.measurable_volt (htj j) y).sub (hum y)
  have hv0m : Measurable fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 (E.volt p T₀ x)) :=
    (measurable_cellE hE (hf.measurable_volt hT) 0).ennreal_ofReal
  have hd0m : Measurable fun x =>
      ENNReal.ofReal (cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y) := by
    have h := hdm 0
    rw [h0] at h
    exact (measurable_cellE hE h 0).ennreal_ofReal
  have htail0 : E.meanEnergy (fun x y => E.volt p T₀ x y - u x y) ≤
      ENNReal.ofReal (M * q ^ 2 / 64) := by
    simpa [h0] using htail 0
  -- `𝒟(u) < ∞`
  have het : e < ∞ := by
    have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (u x)) ≤
        2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p T₀ x)) +
          2 * ENNReal.ofReal (cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y) := by
      filter_upwards [hE.isNetworkField] with x hnet
      have hn := (hnet.regular 0).isNetwork
      have h1 : ∀ v : Contact d n → ℝ, 0 ≤ cellE (E.field x) 0 v := fun v => cellE_nonneg hn v
      have h2 : cellE (E.field x) 0 (u x) ≤ 2 * cellE (E.field x) 0 (E.volt p T₀ x) +
          2 * cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y := by
        have e : cellVolt (u x) 0 = cellVolt (E.volt p T₀ x) 0 -
            cellVolt (fun y => E.volt p T₀ x y - u x y) 0 := by
          funext a
          simp only [cellVolt, Pi.sub_apply, sub_sub_cancel]
        simp only [cellE]
        rw [e]
        exact energy_sub_le_two hn _ _
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
          (mul_nonneg zero_le_two (h1 _)) (mul_nonneg zero_le_two (h1 _))]
      exact ENNReal.ofReal_le_ofReal h2
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_add_left (hv0m.const_mul _), lintegral_const_mul _ hv0m,
      lintegral_const_mul _ hd0m]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hD0,
      ENNReal.mul_lt_top (by simp) (htail0.trans_lt ENNReal.ofReal_lt_top)⟩
  set eR : ℝ := e.toReal with heR
  have heR0 : 0 ≤ eR := ENNReal.toReal_nonneg
  have heq : e = ENNReal.ofReal eR := (ENNReal.ofReal_toReal het.ne).symm
  -- `M ≤ 3 𝒟(u)`
  have hM3 : M ≤ 3 * eR := by
    have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (E.volt p T₀ x)) ≤
        ENNReal.ofReal (6 / 5) * ENNReal.ofReal (cellE (E.field x) 0 (u x)) +
          ENNReal.ofReal 6 *
            ENNReal.ofReal (cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y) := by
      filter_upwards [hE.isNetworkField] with x hnet
      have hn := (hnet.regular 0).isNetwork
      have h1 : ∀ v : Contact d n → ℝ, 0 ≤ cellE (E.field x) 0 v := fun v => cellE_nonneg hn v
      have h2 : cellE (E.field x) 0 (E.volt p T₀ x) ≤ 6 / 5 * cellE (E.field x) 0 (u x) +
          6 * cellE (E.field x) 0 fun y => E.volt p T₀ x y - u x y := by
        have h := energy_sum_le hn (Finset.univ : Finset (Fin 2)) ![1, 1 / 5]
          (fun i _ => by fin_cases i <;> norm_num)
          ![cellVolt (u x) 0, cellVolt (fun y => E.volt p T₀ x y - u x y) 0]
        have e : cellVolt (u x) 0 + cellVolt (fun y => E.volt p T₀ x y - u x y) 0 =
            cellVolt (E.volt p T₀ x) 0 := by
          funext a
          simp only [cellVolt, Pi.add_apply, add_sub_cancel]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, e] at h
        simp only [cellE]
        refine h.trans (le_of_eq ?_)
        ring
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (h1 _))
          (mul_nonneg (by norm_num) (h1 _))]
      exact ENNReal.ofReal_le_ofReal h2
    have hum' : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x)) :=
      (measurable_cellE hE hum 0).ennreal_ofReal
    have h1 : E.meanEnergy (E.volt p T₀) ≤
        ENNReal.ofReal (6 / 5 * eR + 6 * (M * q ^ 2 / 64)) := by
      refine (lintegral_mono_ae hpt).trans ?_
      rw [lintegral_add_left (hum'.const_mul _), lintegral_const_mul _ hum',
        lintegral_const_mul _ hd0m, ENNReal.ofReal_add (mul_nonneg (by norm_num) heR0)
          (mul_nonneg (by norm_num) (by positivity)), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ← heq]
      exact add_le_add le_rfl (mul_le_mul_right htail0 _)
    have h2 : M ≤ 16 / 9 * (E.meanEnergy (E.volt p T₀)).toReal := by
      have h := ENNReal.toReal_mono hN2b hN2le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
    have h3 := ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg (by norm_num) heR0)
      (mul_nonneg (by norm_num) (by positivity))) h1
    have h4 : M * q ^ 2 ≤ M := mul_le_of_le_one_right hM0 (pow_le_one₀ hq0.le hq1.le)
    linarith
  have hMe : ENNReal.ofReal (M / 3) ≤ e := by
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- convergence in mean square
  have hL2 : ∀ y y', Tendsto (fun j => diffSq E p T₀ u j y y') atTop (𝓝 0) := by
    refine tendsto_diffSq hE hf hT hum hust fun a₁ a₂ => ?_
    set rc : ℝ := max s.c 1 with hrc
    obtain ⟨c, hc⟩ := limit_weighted d s hd ca (cq 2) b σ (σ / 2) rc 1 0 hb hσ1.le
      (by linarith) (by linarith) (le_max_right _ _) one_pos
    have hw := (hc n S E K U hK hU hE p T₀ M hf hT hUT hTb hL u hum hlim).1
    set A0 : ℝ := 4 / contactArea d n * (max s.c 0 * U) with hA0
    have hA00 : 0 ≤ A0 := mul_nonneg (div_nonneg (by norm_num) (contactArea_pos d n).le)
      (mul_nonneg (le_max_right _ _) hU0.le)
    set B : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal A0 *
      (ENNReal.ofReal ((2 * K) ^ c * U ^ (1 : ℝ) * 2 ^ (-(σ / 2 * j))) *
        ENNReal.ofReal (M / 3)) with hB
    have hB0 : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(σ / 2 * j))) atTop (𝓝 0) := by
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-(σ / 2)))
          (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
        refine h2.congr fun j => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, neg_mul]
      have h3 := ENNReal.tendsto_ofReal (h1.const_mul ((2 * K) ^ c * U ^ (1 : ℝ)))
      rw [mul_zero, ENNReal.ofReal_zero] at h3
      have h4 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (M / 3)) h3
        (Or.inr ENNReal.ofReal_ne_top)
      rw [zero_mul] at h4
      have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A0) h4
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB0 (fun _ => zero_le)
      fun j => ?_
    have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal ((E.volt p (dyadicTime T₀ j) x (glue 0 a₁) -
          E.volt p (dyadicTime T₀ j) x (glue 0 a₂) - (u x (glue 0 a₁) - u x (glue 0 a₂))) ^ 2) ≤
        ENNReal.ofReal A0 * (weightMax E 0 rc x * (ENNReal.ofReal
            (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - u x y) +
          ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
            faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2))) := by
      filter_upwards [hE.isNetworkField] with x hnet
      have hreg := hnet.regular 0
      have hH := hnet.one_le_H 0
      set H : ℝ := E.weights x 0 with hHdef
      have hH0 : 0 < H := by linarith
      set w : Contact d n → ℝ := fun y => E.volt p (dyadicTime T₀ j) x y - u x y with hw'
      have he0 : 0 ≤ cellE (E.field x) 0 w := cellE_nonneg hreg.isNetwork w
      have h1 : (E.volt p (dyadicTime T₀ j) x (glue 0 a₁) -
          E.volt p (dyadicTime T₀ j) x (glue 0 a₂) - (u x (glue 0 a₁) - u x (glue 0 a₂))) ^ 2 ≤
            A0 * (H ^ rc * cellE (E.field x) 0 w) := by
        have h2 := sq_diff_le hreg (cellVolt w 0) a₁ a₂
        have e : cellVolt w 0 a₁ - cellVolt w 0 a₂ = E.volt p (dyadicTime T₀ j) x (glue 0 a₁) -
            E.volt p (dyadicTime T₀ j) x (glue 0 a₂) - (u x (glue 0 a₁) - u x (glue 0 a₂)) := by
          simp only [hw', cellVolt]
          ring
        rw [e] at h2
        refine h2.trans ?_
        have h3 : s.c * H ^ s.c ≤ max s.c 0 * H ^ rc :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hH0.le _)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (le_max_left _ _))
              (le_max_right _ _))
        have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hU0.le)
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (contactArea_pos d n).le)
        refine (mul_le_mul_of_nonneg_right h4 he0).trans (le_of_eq ?_)
        rw [hA0, cellE]
        ring
      have h5 : ENNReal.ofReal (H ^ rc) ≤ weightMax E 0 rc x := by
        rw [← ENNReal.ofReal_rpow_of_pos hH0]
        exact Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ rc)
          (W3.mem_latticeBox.2 fun i => by simp : (0 : Fin d → ℤ) ∈ latticeBox 0 0)
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul hA00, ENNReal.ofReal_mul (Real.rpow_nonneg hH0.le _)]
      exact mul_le_mul_right (mul_le_mul' h5 le_self_add) _
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hw j) _
  have hop := ae_op_eq_zero hE hf hT hσ0 hL hlim
  have hlimit : IsIterationLimit E K U σ T₀ p (ca + 2) cw (σ / (16 - σ)) (ch + b + 4) u := by
    refine
      { measurable := hum
        stationary := fun a' => ?_
        tendsto := hL2
        isSolution := isSolution_of_limit hE hf hT hum hust hop hL2
        op_eq_zero := hop
        energy_lt_top := het
        energy_le := fun j => ?_
        decay := fun j => ?_
        slope_le := ?_
        weighted := fun a' r δ k ha' haσ hr hδ => ?_
        higher := fun he0 => ?_ }
    · filter_upwards [hust a'] with x hx y y'
      have := shiftContact_point_sub (p := p) a' y y'
      linear_combination hx y y' + this
    · refine (hslope j).trans ?_
      have h1 : ENNReal.ofReal M = 3 * ENNReal.ofReal (M / 3) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      rw [h1]
      exact mul_le_mul_right hMe _
    · refine (add_le_add (hcorr j) (htail j)).trans ?_
      refine le_trans ?_ (mul_le_mul_right hMe _)
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hth0 (by positivity)) hM0)
        (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hpow, pow_add]
      have h1 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h2 : th + q ^ 2 / 64 ≤ 1 / 3 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (pow_nonneg hq0.le (2 * j)) hM0)
      linear_combination h3
    · have h1 := vecNormSq_le_scale hf (by linarith) hU0.le hT hL
      refine le_trans ?_ (mul_le_mul_right hMe _)
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hU0.le)]
      refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
      have h2 : (3 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      rw [Real.rpow_add h2K0]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg h2K0.le ca) hU0.le) (by linarith : (0 : ℝ) ≤ M / 3))
      linear_combination h3
    · have hcond : 0 < a' ∧ a' < σ ∧ 1 ≤ r ∧ 0 < δ := ⟨ha', haσ, hr, hδ⟩
      have hcwv : cw a' r k δ = Classical.choose (limit_weighted d s hd ca (cq 2) b σ a' r δ k hb
          hσ1.le ha' haσ hr hδ) := by
        simp only [hcw, dite_eq_left hcond]
      have hc := Classical.choose_spec (limit_weighted d s hd ca (cq 2) b σ a' r δ k hb
        hσ1.le ha' haσ hr hδ)
      rw [← hcwv] at hc
      obtain ⟨hj, hu⟩ := hc n S E K U hK hU hE p T₀ M hf hT hUT hTb hL u hum hlim
      have hY : ∀ x, E.nearWeight k x ^ r ≤ weightMax E k r x := by
        intro x
        have h := Finset.apply_sup_eq_sup_comp_of_linearOrder (s := latticeBox (d := d) k 0)
          (f := fun z => ENNReal.ofReal (E.weights x z)) (fun t : ℝ≥0∞ => t ^ r)
          (ENNReal.monotone_rpow_of_nonneg (by linarith))
          (ENNReal.zero_rpow_of_pos (by linarith))
        exact le_of_eq h
      refine ⟨fun j => ?_, ?_⟩
      · exact (lintegral_mono fun x => mul_le_mul_left (hY x) _).trans
          ((hj j).trans (mul_le_mul_right hMe _))
      · exact (lintegral_mono fun x => mul_le_mul_left (hY x) _).trans
          (hu.trans (mul_le_mul_right hMe _))
    · have h1 := hhigh d n S E s K U hK hU0.le hE p T₀ M hf hT hUT hL u hlim
      set δ₁ : ℝ := σ / (16 - σ) with hδ₁
      have h16 : (0 : ℝ) < 16 - σ := by linarith
      have hδ0 : 0 < δ₁ := div_pos hσ0 h16
      have hδ6 : 6 * δ₁ ≤ 1 := by
        rw [hδ₁, mul_div_assoc', div_le_one h16]
        linarith
      have hp0 : 0 ≤ 1 + δ₁ := by linarith
      change ∫⁻ x, (ENNReal.ofReal (cellE (E.field x) 0 (u x)) / e) ^ (1 + δ₁) ∂E.law ≤ _
      have hep : e ^ (1 + δ₁) ≠ 0 := by
        rw [Ne, ENNReal.rpow_eq_zero_iff]
        rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact he0 h
        · exact het.ne h
      have hdiv : ∀ z : ℝ≥0∞, (z / e) ^ (1 + δ₁) = z ^ (1 + δ₁) * (e ^ (1 + δ₁))⁻¹ := fun z => by
        rw [ENNReal.div_rpow_of_nonneg _ _ hp0, div_eq_mul_inv]
      simp only [hdiv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hep), ← div_eq_mul_inv]
      refine ENNReal.div_le_of_le_mul (h1.trans ?_)
      have hKU : (2 : ℝ) ≤ 2 * K * U := by nlinarith
      rw [heq, ENNReal.ofReal_rpow_of_nonneg heR0 hp0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : M ^ (1 + δ₁) ≤ 3 ^ (1 + δ₁) * eR ^ (1 + δ₁) := by
        rw [← Real.mul_rpow (by norm_num) heR0]
        exact Real.rpow_le_rpow hM0 hM3 hp0
      have h3 : (3 : ℝ) ^ (1 + δ₁) ≤ (2 * K * U) ^ (4 : ℝ) := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (by push_cast; linarith : 1 + δ₁ ≤ ((2 : ℕ) : ℝ))).trans ?_
        rw [Real.rpow_natCast]
        refine le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) hKU
          (by norm_num : (0 : ℝ) ≤ 4))
      have h4 : (2 * K) ^ ch ≤ (2 * K * U) ^ ch :=
        Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hch0
      have h5 : T₀ ^ (6 * δ₁) ≤ (2 * K * U) ^ b := by
        refine le_trans ?_ hTb
        conv_rhs => rw [← Real.rpow_one T₀]
        exact Real.rpow_le_rpow_of_exponent_le hT hδ6
      have h6 : 0 ≤ eR ^ (1 + δ₁) := Real.rpow_nonneg heR0 _
      have h7 : M ^ (1 + δ₁) ≤ (2 * K * U) ^ (4 : ℝ) * eR ^ (1 + δ₁) :=
        h2.trans (mul_le_mul_of_nonneg_right h3 h6)
      have hKU0 : (0 : ℝ) < 2 * K * U := by linarith
      rw [Real.rpow_add hKU0, Real.rpow_add hKU0]
      refine (mul_le_mul (mul_le_mul h4 h5 (Real.rpow_nonneg (by linarith) _)
        (by positivity)) h7 (Real.rpow_nonneg hM0 _) (by positivity)).trans (le_of_eq ?_)
      ring
  exact ⟨u, hlimit, fun u' h' =>
    IsIterationLimit.unique (fun j y => hf.measurable_volt (htj j) y) hlimit h'⟩

end HDHC
