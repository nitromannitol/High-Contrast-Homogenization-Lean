module

public import HDHC.Proofs.Walk.IterationChoice.Data
public import HDHC.Proofs.Walk.IterationChoice.Facts
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Proofs.Walk.IterationLimit.Constant
public import HDHC.Defs.Compact.Decay

/-!
# Moving the initial time of DEC

Helpers for `EllipsoidDecay.Stmt` (Proposition `th:first`, the case `U ≤ (2K)^C`): DEC at the time
`2^{i₀} T` gives DEC at the time `T` with larger constants if `2^{i₀}`, `U` and `2^{i₀} T` are
powers of `2K`. The first `i₀` dyadic times are estimated by the moment bounds of the massive
voltages.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.EllDecay

open W9

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The moments of `H_{0,k}`. -/
theorem lintegral_nearWeight_le (d : ℕ) (s : WalkConst) (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    ∃ c : ℝ, ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ), 1 ≤ K →
      E.IsEnvironment s K U → ∫⁻ x, E.nearWeight k x ^ t ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c) := by
  set N : ℝ := (((2 * k + 1) ^ d : ℕ) : ℝ) with hN
  refine ⟨s.cH t + N, fun n S _ E K U hK hE => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hm : ∀ z, Measurable fun x => ENNReal.ofReal (E.weights x z) ^ t := fun z =>
    ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const t
  have hw : ∀ w, ∫⁻ x, ENNReal.ofReal (E.weights x w) ^ t ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ s.cH t) := by
    intro w
    have h := (measurePreserving_shift hE w).lintegral_comp (hm 0)
    have h' : ∫⁻ x, ENNReal.ofReal (E.weights x w) ^ t ∂E.law =
        ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ t ∂E.law := by
      refine Eq.trans ?_ h
      simp only [WalkEnv.weights, shiftSample, zero_add]
    rw [h']
    exact hE.moment t ht
  have h0 : (0 : Fin d → ℤ) ∈ latticeBox k (0 : Fin d → ℤ) := by
    rw [W3.mem_latticeBox]
    simp
  have hpt : ∀ x, E.nearWeight k x ^ t ≤
      ∑ z ∈ latticeBox k (0 : Fin d → ℤ), ENNReal.ofReal (E.weights x z) ^ t := by
    intro x
    obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_sup (latticeBox k (0 : Fin d → ℤ)) ⟨0, h0⟩
      fun z => ENNReal.ofReal (E.weights x z)
    rw [WalkEnv.nearWeight, h]
    exact Finset.single_le_sum (f := fun z => ENNReal.ofReal (E.weights x z) ^ t)
      (fun _ _ => zero_le) hz
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun z _ => hm z]
  refine (Finset.sum_le_sum fun z _ => hw z).trans ?_
  rw [Finset.sum_const, card_latticeBox, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hN]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  rw [Real.rpow_add h2K0, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_rpow_self_of_two_le h2K hN0)
    (Real.rpow_nonneg h2K0.le _)

theorem measurable_nearWeight (hE : E.IsEnvironment s K U) (k : ℕ) :
    Measurable fun x => E.nearWeight k x := by
  have h : (fun x => E.nearWeight k x) = fun x => ⨆ z ∈ latticeBox k (0 : Fin d → ℤ),
      ENNReal.ofReal (E.weights x z) := by
    funext x
    rw [WalkEnv.nearWeight, Finset.sup_eq_iSup]
  rw [h]
  exact Measurable.iSup fun z => Measurable.iSup fun _ =>
    (hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal

/-- The first dyadic time which is at least `Q`. -/
theorem exists_dyadic {T₀ Q : ℝ} (hT : 0 < T₀) (h : T₀ ≤ Q) :
    ∃ i : ℕ, Q ≤ 2 ^ i * T₀ ∧ 2 ^ i * T₀ ≤ 2 * Q := by
  classical
  have hex : ∃ i : ℕ, Q ≤ 2 ^ i * T₀ := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (Q / T₀) (one_lt_two (α := ℝ))
    exact ⟨i, ((div_lt_iff₀ hT).1 hi).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h0 : Nat.find hex with
  | zero => simpa using h.trans (by linarith)
  | succ i =>
    have h1 := Nat.find_min hex (show i < Nat.find hex by omega)
    rw [not_le] at h1
    rw [pow_succ]
    linarith

private theorem rpow_le_decay {B x y a C : ℝ} {j i : ℕ} (hB : 1 ≤ B) (ha1 : a ≤ 1)
    (hj : j ≤ i) (hi : (2 : ℝ) ^ i ≤ B ^ C) (h : x + C ≤ y) :
    B ^ x ≤ B ^ y * 2 ^ (-(a * j)) := by
  have hB0 : 0 < B := by linarith
  have h1 : (2 : ℝ) ^ (a * j) ≤ B ^ C := by
    refine le_trans ?_ hi
    rw [← Real.rpow_natCast 2 i]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) ha1).trans (by exact_mod_cast hj)
  have h2 : (0 : ℝ) < 2 ^ (a * j) := Real.rpow_pos_of_pos two_pos _
  rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, le_div_iff₀ h2]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hB0.le _)).trans ?_
  rw [← Real.rpow_add hB0]
  exact Real.rpow_le_rpow_of_exponent_le hB h

private theorem decay_shift {B x y a C : ℝ} {j i : ℕ} (hB : 1 ≤ B) (ha1 : a ≤ 1)
    (hij : i ≤ j) (hi : (2 : ℝ) ^ i ≤ B ^ C) (h : x + C ≤ y) :
    B ^ x * 2 ^ (-(a * (j - i : ℕ))) ≤ B ^ y * 2 ^ (-(a * j)) := by
  have hB0 : 0 < B := by linarith
  have h1 : (2 : ℝ) ^ (-(a * (j - i : ℕ))) = 2 ^ (a * i) * 2 ^ (-(a * j)) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    push_cast [Nat.cast_sub hij]
    ring
  have h2 : (2 : ℝ) ^ (a * i) ≤ B ^ C := by
    refine le_trans ?_ hi
    rw [← Real.rpow_natCast 2 i]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ha1)
  rw [h1, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _)
  refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hB0.le _)).trans ?_
  rw [← Real.rpow_add hB0]
  exact Real.rpow_le_rpow_of_exponent_le hB h

/-- DEC at the time `2^{i₀} T₀` gives DEC at the time `T₀`. -/
theorem decayVoltage_move (hE : E.IsEnvironment s K U) (hK : 1 < K) (hU : 1 ≤ U) {p : Vec d}
    {u : Sample d S → Contact d n → ℝ} {T₀ a C₀ δ₁ C' ca c1 c2 : ℝ}
    {cw : ℝ → ℝ → ℕ → ℝ → ℝ} {mw : ℝ → ℕ → ℝ} {i₀ : ℕ} (hT1 : 1 ≤ T₀) (ha0 : 0 < a)
    (ha1 : a < 1) (hC' : 0 ≤ C') (hUC : U ≤ (2 * K) ^ C') (h2i : (2 : ℝ) ^ i₀ ≤ (2 * K) ^ C')
    (htC : (2 : ℝ) ^ i₀ * T₀ ≤ (2 * K) ^ C')
    (hu : IsDecayVoltage E K U (2 ^ i₀ * T₀) a C₀ δ₁ cw p u)
    (hf : MassiveFacts E p K U ca c2)
    (hm1 : ∀ t : ℝ, 1 ≤ t →
      lqNorm 1 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x))) E.law +
          lqNorm 1 (fun x => ENNReal.ofReal
            (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K) ^ c1 * t ^ 2 * vecNormSq p))
    (hmw : ∀ (r : ℝ) (k : ℕ), 1 ≤ r →
      ∫⁻ x, E.nearWeight k x ^ (2 * r) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ mw r k)) :
    IsDecayVoltage E K U T₀ a (max C₀ 0 + max c1 0 + 4 * C' + 3) δ₁
      (fun a' r k δ => max (cw a' r k δ) 0 + max (mw r k) 0 + max c2 0 + max C₀ 0 + 4 * C' + 6)
      p u := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hC0 := le_max_left C₀ 0
  have hC00 := le_max_right C₀ 0
  have hc1 := le_max_left c1 0
  have hc10 := le_max_right c1 0
  have hmono : ∀ {x y : ℝ}, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  have hum : ∀ y, Measurable fun x => u x y := hu.isSolution.measurable_volt
  have htime : ∀ j, i₀ ≤ j → dyadicTime T₀ j = dyadicTime (2 ^ i₀ * T₀) (j - i₀) := by
    intro j hj
    simp only [dyadicTime]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have hsmall : ∀ j, j < i₀ → 1 ≤ dyadicTime T₀ j ∧ dyadicTime T₀ j ≤ (2 * K) ^ C' := by
    intro j hj
    simp only [dyadicTime]
    refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hT1, le_trans ?_ htC⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj.le) (by linarith)
  set e := E.meanEnergy u with he
  -- moment bounds at small times
  have hmom : ∀ (c t : ℝ), 1 ≤ t → t ≤ (2 * K) ^ C' →
      ENNReal.ofReal ((2 * K) ^ c * t ^ 2 * vecNormSq p) ≤
        ENNReal.ofReal ((2 * K) ^ (c + 3 * C' + max C₀ 0)) * e := by
    intro c t ht htb
    have h0 : 0 ≤ (2 * K) ^ c * t ^ 2 :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (sq_nonneg _)
    rw [ENNReal.ofReal_mul h0]
    refine (mul_le_mul_right hu.slope_le _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul h0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1 : t ^ 2 ≤ (2 * K) ^ (2 * C') := by
      refine (pow_le_pow_left₀ (by linarith) htb 2).trans_eq ?_
      rw [← Real.rpow_mul_natCast h2K0.le, mul_comm C']
      norm_num
    have h3 : (2 * K) ^ (c + 3 * C' + max C₀ 0) =
        (2 * K) ^ c * (2 * K) ^ (2 * C') * ((2 * K) ^ max C₀ 0 * (2 * K) ^ C') := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      congr 1
      ring
    rw [h3]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _))
      (mul_le_mul (hmono hC0) hUC hU0.le (Real.rpow_nonneg h2K0.le _))
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0.le)
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
  -- the energy at small times
  have hslope : ∀ t : ℝ, 1 ≤ t → t ≤ (2 * K) ^ C' →
      E.slopeEnergy p t ≤ ENNReal.ofReal ((2 * K) ^ (max c1 0 + 3 * C' + max C₀ 0)) * e := by
    intro t ht htb
    refine le_trans ?_ (((hm1 t ht).trans (hmom c1 t ht htb)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono (by linarith))) _))
    simp only [lqNorm, ENNReal.rpow_one, div_one]
    rw [WalkEnv.slopeEnergy, WalkEnv.meanEnergy, WalkEnv.meanSq]
    refine add_le_add le_rfl (mul_le_of_le_one_left zero_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ht)
  have hsub : ∀ t : ℝ, 1 ≤ t → ∀ᵐ x ∂E.law,
      ENNReal.ofReal (cellE (E.field x) 0 fun y => E.volt p t x y - u x y) ≤
        2 * ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) +
          2 * ENNReal.ofReal (cellE (E.field x) 0 (u x)) := by
    intro t _
    filter_upwards [hE.isNetworkField] with x hx
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    exact energy_sub_le_two (hx.regular 0).isNetwork (cellVolt (E.volt p t x) 0)
      (cellVolt (u x) 0)
  have hFm : ∀ t : ℝ, 1 ≤ t →
      Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) := fun t ht =>
    (measurable_cellE hE (hf.measurable_volt ht) 0).ennreal_ofReal
  have hGm : ∀ t : ℝ, 1 ≤ t → Measurable fun x => ENNReal.ofReal
      (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) := fun t ht =>
    (measurable_faceMass hE (hf.meas t ht) 0).ennreal_ofReal
  have hHm : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x)) :=
    (measurable_cellE hE hum 0).ennreal_ofReal
  refine
    { isSolution := hu.isSolution
      energy_lt_top := hu.energy_lt_top
      energy_le := ?_
      decay := ?_
      slope_le := ?_
      weighted := ?_
      higher := ?_ }
  · intro j
    rw [← he]
    by_cases hj : i₀ ≤ j
    · rw [htime j hj]
      exact (hu.energy_le _).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono (by linarith))) _)
    · obtain ⟨h1, h2⟩ := hsmall j (not_le.1 hj)
      exact (hslope _ h1 h2).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono (by linarith))) _)
  · intro j
    rw [← he]
    by_cases hj : i₀ ≤ j
    · have h := hu.decay (j - i₀)
      rw [WalkEnv.corrLevel, ← htime j hj, ← he] at h
      rw [WalkEnv.corrLevel]
      refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact decay_shift h2K1 ha1.le hj h2i (by linarith)
    · have hj' := (not_le.1 hj).le
      obtain ⟨h1, h2⟩ := hsmall j (not_le.1 hj)
      have hs := hslope _ h1 h2
      obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ, D1 = max c1 0 + 3 * C' + max C₀ 0 := ⟨_, rfl⟩
      rw [← hD1] at hs
      have hD10 : 0 ≤ D1 := by linarith
      set t := dyadicTime T₀ j with ht
      have h3 : E.corrLevel p T₀ j ≤ E.slopeEnergy p t := by
        rw [WalkEnv.corrLevel, ← ht, WalkEnv.slopeEnergy]
        exact le_add_self
      have h4 : E.meanEnergy (E.volt p t) ≤ E.slopeEnergy p t := by
        rw [WalkEnv.slopeEnergy]
        exact le_self_add
      have h5 : E.meanEnergy (fun x y => E.volt p t x y - u x y) ≤
          2 * E.meanEnergy (E.volt p t) + 2 * e := by
        rw [he]
        simp only [WalkEnv.meanEnergy]
        rw [← lintegral_const_mul _ (hFm t h1), ← lintegral_const_mul _ hHm,
          ← lintegral_add_left ((hFm t h1).const_mul 2)]
        exact lintegral_mono_ae (hsub t h1)
      have h6 : E.corrLevel p T₀ j + E.meanEnergy (fun x y => E.volt p t x y - u x y) ≤
          (3 * ENNReal.ofReal ((2 * K) ^ D1) + 2) * e := by
        refine (add_le_add (h3.trans hs) (h5.trans
          (add_le_add (mul_le_mul_right (h4.trans hs) _) le_rfl))).trans_eq ?_
        ring
      refine h6.trans (mul_le_mul_left ?_ _)
      have h7 : (1 : ℝ) ≤ (2 * K) ^ D1 := Real.one_le_rpow h2K1 hD10
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (by linarith)) zero_le_two]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_
        (rpow_le_decay (x := D1 + 3) h2K1 ha1.le hj' h2i (by linarith)))
      have h8 : (8 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
        refine le_trans (show (8 : ℝ) ≤ 2 ^ (3 : ℝ) by norm_num) ?_
        exact Real.rpow_le_rpow zero_le_two h2K (by norm_num)
      rw [Real.rpow_add h2K0]
      have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ (2 * K) ^ D1 by linarith)
      linarith
  · exact hu.slope_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hmono (by linarith)) hU0.le)) _)
  · intro a' r δ k ha' haa' hr hδ
    obtain ⟨hw1, hw2⟩ := hu.weighted a' r δ k ha' haa' hr hδ
    rw [← he] at hw1 hw2 ⊢
    obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = max (cw a' r k δ) 0 + max (mw r k) 0 + max c2 0 + max C₀ 0 + 3 * C' := ⟨_, rfl⟩
    have hcw := le_max_left (cw a' r k δ) 0
    have hcw0 := le_max_right (cw a' r k δ) 0
    have hmw1 := le_max_left (mw r k) 0
    have hmw0 := le_max_right (mw r k) 0
    have hc2 := le_max_left c2 0
    have hc20 := le_max_right c2 0
    have hUδ : 1 ≤ U ^ δ := Real.one_le_rpow hU hδ.le
    have hcwM : (2 * K) ^ cw a' r k δ ≤ (2 * K) ^ M := hmono (by linarith)
    constructor
    swap
    · refine hw2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      exact mul_le_mul_of_nonneg_right (hmono (by linarith)) (by linarith)
    intro j
    by_cases hj : i₀ ≤ j
    · rw [htime j hj]
      refine (hw1 (j - i₀)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have h := decay_shift (x := cw a' r k δ)
        (y := max (cw a' r k δ) 0 + max (mw r k) 0 + max c2 0 + max C₀ 0 + 4 * C' + 6)
        h2K1 (haa'.trans ha1).le hj h2i (by linarith)
      have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ U ^ δ by linarith)
      linear_combination this
    · have hj' := (not_le.1 hj).le
      obtain ⟨h1, h2⟩ := hsmall j (not_le.1 hj)
      set t := dyadicTime T₀ j with ht
      set W : Sample d S → ℝ≥0∞ := fun x => E.nearWeight k x ^ r with hW
      set F : Sample d S → ℝ≥0∞ := fun x =>
        ENNReal.ofReal (cellE (E.field x) 0 (E.volt p t x)) with hF
      set G : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) with hG
      set H : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x)) with hH
      have hWm : Measurable W := (measurable_nearWeight hE k).pow_const r
      have hFm' : Measurable F := hFm t h1
      have hGm' : Measurable G := hGm t h1
      -- Cauchy-Schwarz with the weight
      have hW2 : (∫⁻ x, W x ^ (2 : ℝ) ∂E.law) ^ (1 / (2 : ℝ)) ≤
          ENNReal.ofReal ((2 * K) ^ max (mw r k) 0) := by
        have h3 : ∫⁻ x, W x ^ (2 : ℝ) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ max (mw r k) 0) := by
          have h4 : ∀ x, W x ^ (2 : ℝ) = E.nearWeight k x ^ (2 * r) := fun x => by
            rw [hW, ← ENNReal.rpow_mul, mul_comm]
          simp only [h4]
          exact (hmw r k hr).trans (ENNReal.ofReal_le_ofReal (hmono hmw1))
        have h5 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ max (mw r k) 0) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h2K1 hmw0)
        refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans ?_
        refine (ENNReal.rpow_le_rpow_of_exponent_le h5 (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans ?_
        rw [ENNReal.rpow_one]
      have hcs : ∀ Z : Sample d S → ℝ≥0∞, Measurable Z →
          lqNorm 2 Z E.law ≤ ENNReal.ofReal ((2 * K) ^ (c2 + 3 * C' + max C₀ 0)) * e →
          ∫⁻ x, W x * Z x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ M) * e := by
        intro Z hZ hZ2
        have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq E.law Real.HolderConjugate.two_two
          hWm.aemeasurable hZ.aemeasurable
        refine h3.trans ((mul_le_mul' hW2 hZ2).trans ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2K0.le _),
          ← Real.rpow_add h2K0]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono (by linarith))) _
      have h2m := (hf.moment t h1).trans (hmom c2 t h1 h2)
      have hIF := hcs F hFm' (le_self_add.trans h2m)
      have hIG := hcs G hGm' (le_add_self.trans h2m)
      have hIH : ∫⁻ x, W x * H x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ M * U ^ δ) * e :=
        hw2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hcwM (by linarith))) _)
      have hpt : ∀ᵐ x ∂E.law, W x * (ENNReal.ofReal
            (cellE (E.field x) 0 fun y => E.volt p t x y - u x y) +
          ENNReal.ofReal (t⁻¹ * faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2)) ≤
          2 * (W x * F x) + 2 * (W x * G x) + 2 * (W x * H x) := by
        filter_upwards [hsub t h1, mass_nonneg_ae hE] with x hx hm
        have h3 : ENNReal.ofReal (t⁻¹ * faceSum 0 fun y => E.mass x y * E.corr p t x y ^ 2) ≤
            2 * G x := by
          refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
            (Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _))
            (inv_le_one_of_one_le₀ h1))) ?_
          exact le_mul_of_one_le_left zero_le one_le_two
        refine (mul_le_mul_right (add_le_add hx h3) _).trans_eq ?_
        simp only [hF, hH]
        ring
      refine (lintegral_mono_ae hpt).trans ?_
      have hWF : Measurable fun x => W x * F x := hWm.mul hFm'
      have hWG : Measurable fun x => W x * G x := hWm.mul hGm'
      have hWH : Measurable fun x => W x * H x := hWm.mul hHm
      rw [lintegral_add_left ((hWF.const_mul 2).fun_add (hWG.const_mul 2)),
        lintegral_add_left (hWF.const_mul 2), lintegral_const_mul _ hWF,
        lintegral_const_mul _ hWG, lintegral_const_mul _ hWH]
      have hIF' : ∫⁻ x, W x * F x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ M * U ^ δ) * e :=
        hIF.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) hUδ)) _)
      have hIG' : ∫⁻ x, W x * G x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ M * U ^ δ) * e :=
        hIG.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) hUδ)) _)
      refine (add_le_add (add_le_add (mul_le_mul_right hIF' 2) (mul_le_mul_right hIG' 2))
        (mul_le_mul_right hIH 2)).trans ?_
      have h6 : 2 * (ENNReal.ofReal ((2 * K) ^ M * U ^ δ) * e) +
          2 * (ENNReal.ofReal ((2 * K) ^ M * U ^ δ) * e) +
          2 * (ENNReal.ofReal ((2 * K) ^ M * U ^ δ) * e) =
          ENNReal.ofReal (6 * ((2 * K) ^ M * U ^ δ)) * e := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
        ring
      rw [h6]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h7 : (6 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
        refine le_trans (show (6 : ℝ) ≤ 2 ^ (3 : ℝ) by norm_num) ?_
        exact Real.rpow_le_rpow zero_le_two h2K (by norm_num)
      have h8 : 6 * (2 * K) ^ M ≤ (2 * K) ^ (M + 3) := by
        rw [Real.rpow_add h2K0, mul_comm]
        exact mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg h2K0.le _)
      have h9 := rpow_le_decay (x := M + 3)
        (y := max (cw a' r k δ) 0 + max (mw r k) 0 + max c2 0 + max C₀ 0 + 4 * C' + 6)
        h2K1 (haa'.trans ha1).le hj' h2i (by linarith)
      have := mul_le_mul_of_nonneg_right (h8.trans h9) (show (0 : ℝ) ≤ U ^ δ by linarith)
      linear_combination this
  · intro h0
    exact (hu.higher h0).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le h2K1 hU) (by linarith)))

end HDHC.EllDecay
