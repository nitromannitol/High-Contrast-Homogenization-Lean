module

public import HDHC.Statements.Compact.FirstDecay
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.EnvironmentTranspose
import HDHC.Proofs.Walk.IterationChoice.Data
import HDHC.Proofs.Walk.IterationChoice.Facts

/-!
# DEC at every first time if `U` is bounded

Helpers of the target `EarlierDecay.Stmt`. If `U` and the first time `T₀` are at most `(2K)^C`, then
`DEC(T₀, a)` holds: DEC holds at a first time `2^i T₀` by `FirstDecay`, and the finitely many times
before it are bounded by (5.11).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K13

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

private theorem measurable_nearWeight (hE : E.IsEnvironment s K U) (k : ℕ) :
    Measurable (E.nearWeight k) := by
  have h : E.nearWeight k = (latticeBox k (0 : Fin d → ℤ)).sup
      fun z x => ENNReal.ofReal (E.weights x z) := by
    funext x
    rw [Finset.sup_apply]
    rfl
  rw [h]
  refine Finset.sup_induction measurable_const (fun f hf g hg => hf.sup hg) fun z _ => ?_
  exact (hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal

/-- The second moment of a power of the weights near the cell `C_0`. -/
private theorem lqNorm_nearWeight_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (k : ℕ) {r : ℝ}
    (hr : 1 ≤ r) :
    lqNorm 2 (fun x => E.nearWeight k x ^ r) E.law ≤
      ENNReal.ofReal ((2 * K) ^ ((((2 * k + 1) ^ d : ℕ) : ℝ) + max (s.cH (2 * r)) 0)) := by
  set N : ℕ := (2 * k + 1) ^ d with hN
  set c : ℝ := (N : ℝ) + max (s.cH (2 * r)) 0 with hc
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hc0 : 0 ≤ c := add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hm : ∀ z, Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x z) ^ (2 * r) :=
    fun z => ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal).pow_const _
  have hw : ∀ z, ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ (2 * r) ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ max (s.cH (2 * r)) 0) := by
    intro z
    have h := (W9.measurePreserving_shift hE z).lintegral_comp (f := fun x =>
      ENNReal.ofReal (E.weights x 0) ^ (2 * r)) (hm 0)
    have h' : ∫⁻ x, ENNReal.ofReal (E.weights x z) ^ (2 * r) ∂E.law =
        ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ (2 * r) ∂E.law := by
      refine Eq.trans ?_ h
      simp only [WalkEnv.weights, shiftSample, zero_add]
    rw [h']
    exact (hE.moment _ (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)))
  have hpt : ∀ x, (E.nearWeight k x ^ r) ^ (2 : ℝ) ≤
      ∑ z ∈ latticeBox k (0 : Fin d → ℤ), ENNReal.ofReal (E.weights x z) ^ (2 * r) := by
    intro x
    rw [← ENNReal.rpow_mul, mul_comm r]
    have h2r : 0 < 2 * r := by linarith
    have h1 : E.nearWeight k x ≤ (∑ z ∈ latticeBox k (0 : Fin d → ℤ),
        ENNReal.ofReal (E.weights x z) ^ (2 * r)) ^ (1 / (2 * r)) := by
      refine Finset.sup_le fun z hz => ?_
      have h3 := ENNReal.rpow_le_rpow (Finset.single_le_sum
        (f := fun z => ENNReal.ofReal (E.weights x z) ^ (2 * r)) (fun _ _ => zero_le) hz)
        (one_div_nonneg.2 h2r.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel h2r.ne', ENNReal.rpow_one] at h3
    have h4 := ENNReal.rpow_le_rpow h1 h2r.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel h2r.ne', ENNReal.rpow_one] at h4
  have hint : ∫⁻ x, (E.nearWeight k x ^ r) ^ (2 : ℝ) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_finsetSum _ fun z _ => hm z]
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => hw z).trans ?_
    rw [W9.card_latticeBox, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hN]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hc, Real.rpow_add h2K0]
    exact mul_le_mul_of_nonneg_right (W9.le_rpow_self_of_two_le h2K (Nat.cast_nonneg _))
      (Real.rpow_nonneg h2K0.le _)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ c) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) hc0)
  refine (ENNReal.rpow_le_rpow hint (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans ?_
  rw [ENNReal.rpow_one]

private theorem lintegral_mul_le_lqNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * g x ∂μ ≤ lqNorm 2 f μ * lqNorm 2 g μ :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable
    hg.aemeasurable

private theorem lqNorm_one {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ≥0∞) :
    lqNorm 1 f μ = ∫⁻ x, f x ∂μ := by
  simp [lqNorm]

/-- If `U` and the first time are at most `(2K)^C`, DEC holds with any exponent `a < 1`. -/
theorem hasDecay_of_bounded (hfirst : FirstDecay.Stmt) (d : ℕ) (hd : 4 ≤ d) (s : WalkConst)
    (a C : ℝ) (ha : 0 < a) (ha1 : a < 1) (hC : 0 ≤ C) :
    ∃ (C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 ≤ C₀ ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U → U ≤ (2 * K) ^ C →
      ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ≤ (2 * K) ^ C → HasDecay E K U T₀ a C₀ δ₁ cw := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ks, hfirst⟩ := hfirst d a (by omega) ha (lt_min ha1 (by linarith)) s 3 (by
    rw [div_lt_iff₀ (by linarith)]
    linarith)
  set k₀ : ℝ := max ks 0 with hk₀
  have hk0 : 0 ≤ k₀ := le_max_right _ _
  obtain ⟨C1, δ₁, cw1, hδ, hδ1, hfirst⟩ := hfirst k₀ (le_max_left _ _)
  obtain ⟨ca, cq, haff⟩ := AffineEnvironment.proof d s hd1
  set B : ℝ := 20 * k₀ + 3 * C + 1 with hB
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  set g : ℝ := max (max (cq 1) (cq 2)) 0 + 2 * B + max C1 0 + C with hg
  have hm0 : 0 ≤ max (max (cq 1) (cq 2)) 0 := le_max_right _ _
  have hC10 : 0 ≤ max C1 0 := le_max_right _ _
  have hg0 : 0 ≤ g := by rw [hg]; linarith
  set cY : ℝ → ℕ → ℝ := fun r k => (((2 * k + 1) ^ d : ℕ) : ℝ) + max (s.cH (2 * r)) 0 with hcY
  have hcY0 : ∀ r k, 0 ≤ cY r k := fun r k =>
    add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  clear_value g
  set C₀ : ℝ := g + 2 + B with hC₀
  set cw : ℝ → ℝ → ℕ → ℝ → ℝ := fun a' r k δ => max (cw1 a' r k δ) 0 + cY r k + g + 2 + B with hcw
  refine ⟨C₀, δ₁, cw, by rw [hC₀]; linarith, hδ, hδ1,
    fun n S _ _ E K U hK hU hE hadm hUC T₀ hT1 hTC E' hE' p => ?_⟩
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have hmono : ∀ {x y : ℝ}, x ≤ y → (2 * K) ^ x ≤ (2 * K) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K1 h
  -- the first time of `FirstDecay`
  set X : ℝ := ((2 * K) ^ k₀) ^ (20 : ℝ) * U ^ (3 : ℝ) with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (Real.one_le_rpow h2K1 hk0) (by norm_num))
    (Real.one_le_rpow hU (by norm_num))
  have hT0 : 0 < T₀ := by linarith
  have hXB : 2 * X ≤ (2 * K) ^ B := by
    have h1 : U ^ (3 : ℝ) ≤ (2 * K) ^ (3 * C) := by
      rw [mul_comm 3 C, Real.rpow_mul h2K0.le]
      exact Real.rpow_le_rpow hU0.le hUC (by norm_num)
    have h2 : ((2 * K) ^ k₀) ^ (20 : ℝ) = (2 * K) ^ (20 * k₀) := by
      rw [← Real.rpow_mul h2K0.le, mul_comm k₀]
    rw [hB, Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_one, hX, h2, mul_comm 2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2K zero_le_two
      (by positivity)
  obtain ⟨m, hm⟩ := exists_mem_Ioc_zpow (div_pos (zero_lt_one.trans_le hX1) hT0)
    (one_lt_two (α := ℝ))
  set i : ℤ := m + 1 with hi
  set T' : ℝ := 2 ^ i * T₀ with hT'
  have hXT : X ≤ T' := by
    have := (div_le_iff₀ hT0).1 hm.2
    exact this
  have hTX : T' ≤ 2 * X := by
    have h1 := (lt_div_iff₀ hT0).1 hm.1
    rw [hT', hi, zpow_add_one₀ two_ne_zero]
    linarith
  have hTB : T' ≤ (2 * K) ^ B := hTX.trans hXB
  have hiB : (2 : ℝ) ^ i ≤ (2 * K) ^ B := by
    refine le_trans ?_ hTB
    rw [hT']
    exact le_mul_of_one_le_right (by positivity) hT1
  have hdec := hfirst n S E K U hK hU hE hadm T' hXT hTX
  obtain ⟨u, hu⟩ := hdec E' hE' p
  have henv : E'.IsEnvironment s K U := by
    rcases hE' with rfl | h
    · exact hE
    · rw [Set.mem_singleton_iff.1 h]
      exact (EnvironmentTranspose.proof d n s S E K U hE).1
  refine ⟨u, ?_⟩
  set e : ℝ≥0∞ := E'.meanEnergy u with he
  have hCle : C1 ≤ C₀ := by
    have := le_max_left C1 0
    rw [hC₀, hg]; linarith
  have hCB : C1 + B ≤ C₀ := by
    have := le_max_left C1 0
    rw [hC₀, hg]; linarith
  have hwB : ∀ a' r k δ, cw1 a' r k δ + B ≤ cw a' r k δ := fun a' r k δ => by
    have := le_max_left (cw1 a' r k δ) 0
    have := hcY0 r k
    rw [hcw]; dsimp only; linarith
  have hw1 : ∀ a' r k δ, cw1 a' r k δ ≤ cw a' r k δ := fun a' r k δ => by
    have := hwB a' r k δ
    linarith
  -- the dyadic times from `T₀` and from `T'`
  have hshift : ∀ j : ℕ, i ≤ j → dyadicTime T₀ j = dyadicTime T' ((j : ℤ) - i).toNat := by
    intro j hj
    have h1 : ((((j : ℤ) - i).toNat : ℕ) : ℤ) = (j : ℤ) - i := Int.toNat_of_nonneg (by omega)
    rw [dyadicTime, dyadicTime, hT', ← mul_assoc, ← zpow_natCast (2 : ℝ) ((j : ℤ) - i).toNat, h1,
      ← zpow_add₀ two_ne_zero, sub_add_cancel, zpow_natCast]
  have hfac : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ j : ℕ, i ≤ j →
      (2 : ℝ) ^ (-(x * (((j : ℤ) - i).toNat : ℕ))) ≤ (2 * K) ^ B * 2 ^ (-(x * j)) := by
    intro x hx0 hx1 j hj
    have h1 : ((((j : ℤ) - i).toNat : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := by
      have h : ((((j : ℤ) - i).toNat : ℕ) : ℤ) = (j : ℤ) - i := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h
    have h2 : (2 : ℝ) ^ (x * (i : ℝ)) ≤ (2 * K) ^ B := by
      rcases le_total 0 i with h0 | h0
      · refine le_trans ?_ hiB
        rw [← Real.rpow_intCast 2 i]
        have : (0 : ℝ) ≤ i := by exact_mod_cast h0
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left this hx1)
      · have : (i : ℝ) ≤ 0 := by exact_mod_cast h0
        exact (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (mul_nonpos_of_nonneg_of_nonpos hx0 this)).trans (Real.one_le_rpow h2K1 hB0)
    rw [h1, show -(x * ((j : ℝ) - (i : ℝ))) = x * (i : ℝ) + -(x * j) by ring,
      Real.rpow_add two_pos]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hearly : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ j : ℕ, (j : ℤ) < i →
      1 ≤ (2 * K) ^ B * 2 ^ (-(x * j)) := by
    intro x hx0 hx1 j hj
    have h1 : (2 : ℝ) ^ (x * j) ≤ (2 * K) ^ B := by
      refine le_trans ?_ hiB
      rw [← Real.rpow_intCast 2 i]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : ((j : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hj.le
      exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hx1).trans (by simpa using this)
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact h1
  -- the times before `T'`
  have htime : ∀ j : ℕ, (j : ℤ) < i → 1 ≤ dyadicTime T₀ j ∧ dyadicTime T₀ j ≤ (2 * K) ^ B := by
    intro j hj
    refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hT1, le_trans ?_ hTB⟩
    rw [dyadicTime, hT', ← zpow_natCast]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hj.le) hT0.le
  have hp2 : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ C1 * U) * e := hu.slope_le
  have hlq : ∀ q : ℝ, q = 1 ∨ q = 2 → ∀ j : ℕ, (j : ℤ) < i →
      lqNorm q (fun x => ENNReal.ofReal
          (cellE (E'.field x) 0 (E'.volt p (dyadicTime T₀ j) x))) E'.law +
        lqNorm q (fun x => ENNReal.ofReal (faceSum 0 fun y =>
          E'.mass x y * E'.corr p (dyadicTime T₀ j) x y ^ 2)) E'.law ≤
        ENNReal.ofReal ((2 * K) ^ g) * e := by
    intro q hq j hj
    obtain ⟨ht1, htB⟩ := htime j hj
    have h := (haff n S E' K U hK hU henv p _ ht1).2.2.2.2.2.2.2.2 q (by
      rcases hq with rfl | rfl <;> norm_num)
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right hp2 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hcq : cq q ≤ max (max (cq 1) (cq 2)) 0 := by
      rcases hq with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    have ht2 : dyadicTime T₀ j ^ 2 ≤ (2 * K) ^ (2 * B) := by
      rw [mul_comm 2 B, Real.rpow_mul h2K0.le, Real.rpow_two]
      exact pow_le_pow_left₀ (by linarith) htB 2
    have hC1U : (2 * K) ^ C1 * U ≤ (2 * K) ^ max C1 0 * (2 * K) ^ C :=
      mul_le_mul (hmono (le_max_left _ _)) hUC hU0.le (by positivity)
    calc (2 * K) ^ cq q * dyadicTime T₀ j ^ 2 * ((2 * K) ^ C1 * U)
        ≤ (2 * K) ^ max (max (cq 1) (cq 2)) 0 * (2 * K) ^ (2 * B) *
            ((2 * K) ^ max C1 0 * (2 * K) ^ C) :=
          mul_le_mul (mul_le_mul (hmono hcq) ht2 (sq_nonneg _) (by positivity)) hC1U
            (mul_nonneg (by positivity) hU0.le) (by positivity)
      _ = (2 * K) ^ g := by
          rw [hg, Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_add h2K0]
          ring
  have hum : ∀ y, Measurable fun x => u x y := hu.isSolution.1
  have hmeas : ∀ j : ℕ, (j : ℤ) < i →
      (∀ y, Measurable fun x => E'.volt p (dyadicTime T₀ j) x y) ∧
      (∀ y, Measurable fun x => E'.corr p (dyadicTime T₀ j) x y) := by
    intro j hj
    have hc := (haff n S E' K U hK hU henv p _ (htime j hj).1).1
    refine ⟨fun y => ?_, hc⟩
    have h := (hc y).add_const (vecDot p y.point)
    simpa only [WalkEnv.corr, sub_add_cancel] using h
  have hsub : ∀ j : ℕ, ∀ᵐ x ∂E'.law, ENNReal.ofReal (cellE (E'.field x) 0 fun y =>
        E'.volt p (dyadicTime T₀ j) x y - u x y) ≤
      2 * ENNReal.ofReal (cellE (E'.field x) 0 (E'.volt p (dyadicTime T₀ j) x)) +
        2 * ENNReal.ofReal (cellE (E'.field x) 0 (u x)) := by
    intro j
    filter_upwards [henv.isNetworkField] with x hx
    have hn := (hx.regular 0).isNetwork
    have h0 : ∀ v : Contact d n → ℝ, 0 ≤ cellE (E'.field x) 0 v := fun v =>
      W9.cellE_nonneg hn v
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (h0 _)) (mul_nonneg zero_le_two (h0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    exact W9.energy_sub_le_two hn (cellVolt (E'.volt p (dyadicTime T₀ j) x) 0) (cellVolt (u x) 0)
  refine
    { isSolution := hu.isSolution
      energy_lt_top := hu.energy_lt_top
      energy_le := fun j => ?_
      decay := fun j => ?_
      slope_le := hu.slope_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hmono hCle) hU0.le)) _)
      weighted := fun a' r δ k ha' ha'a hr hδ0 => ?_
      higher := fun h0 => (hu.higher h0).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hCle)) }
  -- the energies
  · by_cases hj : i ≤ j
    · rw [hshift j hj]
      exact (hu.energy_le _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono hCle)) _)
    · have hj' : (j : ℤ) < i := by omega
      have h := hlq 1 (Or.inl rfl) j hj'
      rw [lqNorm_one, lqNorm_one] at h
      refine le_trans (add_le_add le_rfl (mul_le_of_le_one_left' ?_)) (h.trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmono (by rw [hC₀]; linarith))) _))
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (htime j hj').1)
  -- the decay
  · by_cases hj : i ≤ j
    · have h := hu.decay ((j : ℤ) - i).toNat
      rw [WalkEnv.corrLevel, ← hshift j hj] at h
      rw [WalkEnv.corrLevel]
      refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      refine (mul_le_mul_of_nonneg_left (hfac a ha.le ha1.le j hj) (by positivity)).trans ?_
      rw [← mul_assoc, ← Real.rpow_add h2K0]
      exact mul_le_mul_of_nonneg_right (hmono hCB) (by positivity)
    · have hj' : (j : ℤ) < i := by omega
      have h := hlq 1 (Or.inl rfl) j hj'
      rw [lqNorm_one, lqNorm_one] at h
      set t := dyadicTime T₀ j with ht
      set V := ∫⁻ x, ENNReal.ofReal (cellE (E'.field x) 0 (E'.volt p t x)) ∂E'.law with hV
      set M := E'.meanSq (E'.corr p t) with hM
      have h1 : E'.corrLevel p T₀ j ≤ M := by
        rw [WalkEnv.corrLevel, ← ht]
        refine mul_le_of_le_one_left' ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (htime j hj').1)
      have h2 : E'.meanEnergy (fun x y => E'.volt p t x y - u x y) ≤ 2 * V + 2 * e := by
        have hm : Measurable fun x =>
            ENNReal.ofReal (cellE (E'.field x) 0 (E'.volt p t x)) :=
          (W9.measurable_cellE henv (hmeas j hj').1 0).ennreal_ofReal
        have hmu : Measurable fun x => ENNReal.ofReal (cellE (E'.field x) 0 (u x)) :=
          (W9.measurable_cellE henv hum 0).ennreal_ofReal
        refine (lintegral_mono_ae (hsub j)).trans (le_of_eq ?_)
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm,
          lintegral_const_mul _ hmu]
        rfl
      have h3 : E'.corrLevel p T₀ j + E'.meanEnergy (fun x y => E'.volt p t x y - u x y) ≤
          2 * (ENNReal.ofReal ((2 * K) ^ g) * e) + 2 * e := by
        refine (add_le_add h1 h2).trans ?_
        rw [← add_assoc]
        refine add_le_add ?_ le_rfl
        refine le_trans ?_ (mul_le_mul_right (show V + M ≤ _ from h) 2)
        rw [mul_add, add_comm (2 * V)]
        exact add_le_add (le_mul_of_one_le_left' one_le_two) le_rfl
      refine h3.trans ?_
      rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) zero_le_two]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h4 : 1 ≤ (2 * K) ^ g := Real.one_le_rpow h2K1 hg0
      have h5 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h6 : 2 * (2 * K) ^ g + 2 ≤ (2 * K) ^ (g + 2) := by
        rw [Real.rpow_add h2K0]
        nlinarith [mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ (2 * K) ^ g by positivity)]
      refine h6.trans ?_
      have h7 := hearly a ha.le ha1.le j hj'
      refine (le_mul_of_one_le_right (by positivity) h7).trans (le_of_eq ?_)
      rw [hC₀, Real.rpow_add h2K0 (g + 2) B]
      ring
  -- the bounds with weights
  · obtain ⟨hf1, hf2⟩ := hu.weighted a' r δ k ha' ha'a hr hδ0
    have hUδ : 1 ≤ U ^ δ := Real.one_le_rpow hU hδ0.le
    have h2nd : ∫⁻ x, E'.nearWeight k x ^ r * ENNReal.ofReal (cellE (E'.field x) 0 (u x))
        ∂E'.law ≤ ENNReal.ofReal ((2 * K) ^ cw a' r k δ * U ^ δ) * e :=
      hf2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hmono (hw1 _ _ _ _)) (by positivity))) _)
    refine ⟨fun j => ?_, h2nd⟩
    by_cases hj : i ≤ j
    · rw [hshift j hj]
      refine (hf1 _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      refine (mul_le_mul_of_nonneg_left (hfac a' ha'.le (by linarith) j hj)
        (by positivity)).trans ?_
      have h1 : (2 * K) ^ cw1 a' r k δ * (2 * K) ^ B ≤ (2 * K) ^ cw a' r k δ := by
        rw [← Real.rpow_add h2K0]
        exact hmono (hwB _ _ _ _)
      have h2 := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ U ^ δ * 2 ^ (-(a' * j)) by positivity)
      linear_combination h2
    · have hj' : (j : ℤ) < i := by omega
      set t := dyadicTime T₀ j with ht
      have ht1 : 1 ≤ t := (htime j hj').1
      set Y : Sample d S → ℝ≥0∞ := fun x => E'.nearWeight k x ^ r with hY
      set cv : Sample d S → ℝ≥0∞ := fun x =>
        ENNReal.ofReal (cellE (E'.field x) 0 (E'.volt p t x)) with hcv
      set fc : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal
        (faceSum 0 fun y => E'.mass x y * E'.corr p t x y ^ 2) with hfc
      set cu : Sample d S → ℝ≥0∞ := fun x =>
        ENNReal.ofReal (cellE (E'.field x) 0 (u x)) with hcu
      have hYm : Measurable Y := (measurable_nearWeight henv k).pow_const r
      have hcvm : Measurable cv := (W9.measurable_cellE henv (hmeas j hj').1 0).ennreal_ofReal
      have hfcm : Measurable fc := (W9.measurable_faceMass henv (hmeas j hj').2 0).ennreal_ofReal
      have hcum : Measurable cu := (W9.measurable_cellE henv hum 0).ennreal_ofReal
      have hpt : ∀ᵐ x ∂E'.law, Y x * (ENNReal.ofReal (cellE (E'.field x) 0 fun y =>
            E'.volt p t x y - u x y) + ENNReal.ofReal (t⁻¹ *
              faceSum 0 fun y => E'.mass x y * E'.corr p t x y ^ 2)) ≤
          2 * (Y x * cv x + Y x * fc x) + 2 * (Y x * cu x) := by
        filter_upwards [hsub j, W9.mass_nonneg_ae henv] with x hx hm
        have hf0 : 0 ≤ faceSum 0 fun y => E'.mass x y * E'.corr p t x y ^ 2 :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
        have hft : ENNReal.ofReal (t⁻¹ *
            faceSum 0 fun y => E'.mass x y * E'.corr p t x y ^ 2) ≤ 2 * fc x :=
          (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hf0 (inv_le_one_of_one_le₀ ht1))).trans
            (le_mul_of_one_le_left' one_le_two)
        refine (mul_le_mul_right (add_le_add hx hft) _).trans (le_of_eq ?_)
        simp only [hcv, hcu]
        ring
      refine (lintegral_mono_ae hpt).trans ?_
      have hm1 : Measurable fun x => Y x * cv x := hYm.mul hcvm
      have hm2 : Measurable fun x => Y x * fc x := hYm.mul hfcm
      have hm3 : Measurable fun x => Y x * cu x := hYm.mul hcum
      have hm12 : Measurable fun x => 2 * (Y x * cv x + Y x * fc x) := (hm1.add hm2).const_mul _
      rw [lintegral_add_left hm12, lintegral_const_mul 2 (hm1.fun_add hm2),
        lintegral_add_left hm1, lintegral_const_mul 2 hm3]
      have hA : ∫⁻ x, Y x * cv x ∂E'.law + ∫⁻ x, Y x * fc x ∂E'.law ≤
          ENNReal.ofReal ((2 * K) ^ cY r k) * (ENNReal.ofReal ((2 * K) ^ g) * e) := by
        refine (add_le_add (lintegral_mul_le_lqNorm hYm hcvm)
          (lintegral_mul_le_lqNorm hYm hfcm)).trans ?_
        rw [← mul_add]
        exact mul_le_mul' (lqNorm_nearWeight_le henv hK k hr) (hlq 2 (Or.inr rfl) j hj')
      have hB' : ∫⁻ x, Y x * cu x ∂E'.law ≤
          ENNReal.ofReal ((2 * K) ^ max (cw1 a' r k δ) 0 * U ^ δ) * e :=
        hf2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hmono (le_max_left _ _)) (by positivity))) _)
      refine (add_le_add (mul_le_mul_right hA 2) (mul_le_mul_right hB' 2)).trans ?_
      rw [← mul_assoc (ENNReal.ofReal ((2 * K) ^ cY r k)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2, ← mul_assoc,
        ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      set w : ℝ := max (cw1 a' r k δ) 0 with hw
      have hw0 : 0 ≤ w := le_max_right _ _
      have hY0 := hcY0 r k
      have h4 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h5 : (2 * K) ^ cY r k * (2 * K) ^ g ≤ (2 * K) ^ (cY r k + g + w) * U ^ δ := by
        rw [← Real.rpow_add h2K0]
        exact (hmono (by linarith)).trans (le_mul_of_one_le_right (by positivity) hUδ)
      have h6 : (2 * K) ^ w * U ^ δ ≤ (2 * K) ^ (cY r k + g + w) * U ^ δ :=
        mul_le_mul_of_nonneg_right (hmono (by linarith)) (by positivity)
      have h7 := hearly a' ha'.le (by linarith) j hj'
      have h8 : 2 * ((2 * K) ^ cY r k * (2 * K) ^ g) + 2 * ((2 * K) ^ w * U ^ δ) ≤
          (2 * K) ^ (cY r k + g + w + 2) * U ^ δ := by
        rw [Real.rpow_add h2K0 (cY r k + g + w) 2]
        have h9 := mul_le_mul_of_nonneg_left h4
          (show (0 : ℝ) ≤ (2 * K) ^ (cY r k + g + w) * U ^ δ by positivity)
        linear_combination 2 * h5 + 2 * h6 + h9
      refine h8.trans ((le_mul_of_one_le_right (by positivity) h7).trans (le_of_eq ?_))
      have e1 : cw a' r k δ = cY r k + g + w + 2 + B := by
        rw [hcw]
        dsimp only
        rw [← hw]
        ring
      rw [e1, Real.rpow_add h2K0 (cY r k + g + w + 2) B]
      ring

end HDHC.K13
