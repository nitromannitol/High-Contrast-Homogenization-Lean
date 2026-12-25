module

public import HDHC.Statements.Walk.IterationChoice
public import HDHC.Statements.Walk.MassVariance
public import HDHC.Statements.Walk.EnergyIdentity
public import HDHC.Statements.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.IterationChoice.Exponents
public import HDHC.Proofs.Walk.IterationChoice.Oscillation
public import HDHC.Proofs.Walk.IterationChoice.Variance
public import HDHC.Proofs.Walk.IsotropicOscillation
public import HDHC.Proofs.Walk.Closing

/-!
# The choice of the weights in Lemma 6.2: proof

Target `IterationChoice.Stmt`: The weights are uniform on the boxes of radius `l_{ij} = ⌈B⁹ U^ρ
2^{(2 + s_i) j / (d + 2)}⌉`; (OSC) is (6.18)-osc, (VAR) is (6.4), and (EXP), (SMALL) are the count
of the powers of `2^j`, `U` and `B = (2K)^k`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open W9 in
theorem IterationChoice.proof_of (hvar : MassVariance.Stmt) : IterationChoice.Stmt := by
  have hosc : IsotropicOscillation.Stmt := IsotropicOscillation.proof
  have hen : EnergyIdentity.Stmt := EnergyIdentity.proof
  have haff : AffineEnvironment.Stmt := AffineEnvironment.proof
  intro d a hd ha0 ha
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- the exponents
  set sN : ℝ := (a + min 1 (((d : ℝ) - 2) / 2)) / 2 with hsN
  have haN : a < sN := by rw [hsN]; linarith
  have hN1 : sN < 1 := by
    have := min_le_left (1 : ℝ) (((d : ℝ) - 2) / 2)
    rw [hsN]; linarith
  have hN2 : 2 * sN < d - 2 := by
    have := min_le_right (1 : ℝ) (((d : ℝ) - 2) / 2)
    rw [hsN]; linarith
  have hsN0 : 0 < sN := ha0.trans haN
  set τ : ℝ := (d - 2 - 2 * sN) / (2 * (d + 2)) with hτ
  have hτ0 : 0 < τ := div_pos (by linarith) (by positivity)
  set N : ℕ := ⌈sN / τ⌉₊ with hN
  have hN0 : 0 < N := Nat.ceil_pos.2 (div_pos hsN0 hτ0)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hstep : sN / N ≤ τ := by
    rw [div_le_iff₀ hNr, mul_comm, ← div_le_iff₀ hτ0]
    exact Nat.le_ceil _
  set σ : ℕ → ℝ := fun i => i * (sN / N) with hσ
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => mul_nonneg (Nat.cast_nonneg _) (div_nonneg hsN0.le hNr.le)
  have hσN : σ N = sN := by
    simp only [hσ]
    field_simp
  have hσle : ∀ i ≤ N, σ i ≤ sN := fun i hi => by
    rw [← hσN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (div_nonneg hsN0.le hNr.le)
  have hσsucc : ∀ i, σ (i + 1) = σ i + sN / N := fun i => by
    simp only [hσ]
    push_cast
    ring
  have hboot : IsBootExponents N σ :=
    ⟨hN0, by simp [hσ], fun i _ => by
      rw [hσsucc]
      have := div_pos hsN0 hNr
      linarith, by rw [hσN]; exact hN1⟩
  refine ⟨N, σ, hboot, by rw [hσN]; exact haN, fun s θ₀ hθ => ?_⟩
  -- the exponent of `U` and the loss
  have hd2 : (0 : ℝ) < d - 2 := by linarith
  have hθ' : (d : ℝ) + 1 < θ₀ * (d - 2) := (div_lt_iff₀ hd2).1 hθ
  have hθ1 : 1 < θ₀ := lt_trans (by rw [one_lt_div hd2]; linarith) hθ
  have hθ0 : 0 < θ₀ := by linarith
  have hgap : (θ₀ + 1 / 2) / d < (θ₀ - 1) / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith
  set ρ : ℝ := ((θ₀ + 1 / 2) / d + (θ₀ - 1) / 2) / 2 with hρ
  have hρ1 : (θ₀ + 1 / 2) / d < ρ := by rw [hρ]; linarith
  have hρ2 : ρ < (θ₀ - 1) / 2 := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := lt_trans (div_pos (by linarith) (by linarith)) hρ1
  have hρd : θ₀ + 1 / 2 < ρ * d := (div_lt_iff₀ (by linarith)).1 hρ1
  set δ : ℝ := min (min τ (1 / 20)) (min ((θ₀ - 1 - 2 * ρ) / θ₀) ((ρ * d - θ₀ - 1 / 2) / θ₀))
    with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hτ0 (by norm_num))
    (lt_min (div_pos (by linarith) hθ0) (div_pos (by linarith) hθ0))
  have hδτ : δ ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ20 : δ ≤ 1 / 20 := (min_le_left _ _).trans (min_le_right _ _)
  have hδU : θ₀ * δ ≤ θ₀ - 1 - 2 * ρ := by
    have := (le_div_iff₀ hθ0).1 ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ _)
    linarith
  have hδV : θ₀ * δ ≤ ρ * d - θ₀ - 1 / 2 := by
    have := (le_div_iff₀ hθ0).1 ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ _)
    linarith
  have hδ1 : δ ≤ 1 := hδ20.trans (by norm_num)
  -- the constants
  obtain ⟨ca, cq, haff⟩ := haff d s hd1
  obtain ⟨cO, hcO0, hosc⟩ := increment_osc hosc d s ca (cq 2) δ hd1 hδ0
  obtain ⟨cX, hcX0, hvar⟩ := box_variance hvar d s δ hd1 hδ0
  set C : ℝ := cO + cX + 16 with hC
  set Kmax : ℝ := ∑ i ∈ Finset.range N, bootFactor σ i with hKmax
  set ϑ : ℝ := bootTarget (σ N) with hϑ
  have hκ0 : ∀ i, 0 ≤ bootFactor σ i := fun i => by
    unfold bootFactor
    exact (Even.zpow_nonneg (by decide) _)
  have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg fun i _ => hκ0 i
  have hq : (0 : ℝ) < 2 ^ (-(σ N) / 2) ∧ (2 : ℝ) ^ (-(σ N) / 2) < 1 :=
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [hσN]; linarith)⟩
  have hϑ0 : 0 < ϑ := by
    rw [hϑ, bootTarget]
    exact div_pos (pow_pos (by linarith [hq.2]) 2) (by norm_num)
  have hϑ1 : ϑ ≤ 1 := by
    rw [hϑ, bootTarget, div_le_one (by norm_num)]
    have := pow_le_one₀ (n := 2) (by linarith [hq.2] : (0 : ℝ) ≤ 1 - 2 ^ (-(σ N) / 2))
      (by linarith [hq.1])
    linarith
  have hC0 : 0 ≤ C := by rw [hC]; linarith
  refine ⟨C + Kmax / ϑ, ?_⟩
  intro k hk n S _ _ E K U hK hU hE hadm p T₀ hT hT'
  have hk0 : 0 ≤ k := le_trans (add_nonneg hC0 (div_nonneg hKmax0 hϑ0.le)) hk
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set B : ℝ := (2 * K) ^ k with hB
  have hB1 : 1 ≤ B := Real.one_le_rpow (by linarith) hk0
  have hB0 : 0 < B := by linarith
  have hU0 : 0 < U := by linarith
  -- the first time
  have hP1 : U ≤ B ^ (20 : ℝ) * U ^ θ₀ := by
    have h1 : 1 ≤ B ^ (20 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
    have h2 : U ≤ U ^ θ₀ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hU hθ1.le
    exact h2.trans (le_mul_of_one_le_left (by positivity) h1)
  have hUT : U ≤ T₀ := hP1.trans hT
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hsucc : ∀ j, dyadicTime T₀ (j + 1) = 2 * dyadicTime T₀ j := fun j => by
    simp only [dyadicTime, pow_succ]
    ring
  -- the radii of the boxes
  set ex : ℕ → ℝ := fun i => (2 + σ i) / (d + 2) with hex
  set xl : ℕ → ℕ → ℝ := fun i j => B ^ (9 : ℝ) * U ^ ρ * 2 ^ (ex i * j) with hxl
  set l : ℕ → ℕ → ℕ := fun i j => ⌈xl i j⌉₊ with hl
  have hex0 : ∀ i, 0 ≤ ex i := fun i =>
    div_nonneg (by linarith [hσ0 i]) (by positivity)
  have hex1 : ∀ i < N, ex i ≤ 1 := fun i hi => by
    rw [hex, div_le_one (by positivity)]
    have := hσle i hi.le
    linarith
  have hxl1 : ∀ i j, 1 ≤ xl i j := fun i j =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hB1 (by norm_num)) (Real.one_le_rpow hU hρ0.le))
      (Real.one_le_rpow (by norm_num) (mul_nonneg (hex0 i) (Nat.cast_nonneg _)))
  have hlx : ∀ i j, xl i j ≤ l i j := fun i j => Nat.le_ceil _
  have hl2x : ∀ i j, (l i j : ℝ) ≤ 2 * xl i j := fun i j => by
    have := Nat.ceil_lt_add_one (zero_le_one.trans (hxl1 i j))
    have h1 := hxl1 i j
    have h2 : (l i j : ℝ) < xl i j + 1 := this
    linarith
  have hl1 : ∀ i j, 1 ≤ l i j := fun i j => by
    exact_mod_cast (hxl1 i j).trans (hlx i j)
  have hlT : ∀ i < N, ∀ j, (l i j : ℝ) ≤ 2 * dyadicTime T₀ j := by
    intro i hi j
    have h1 : xl i j ≤ dyadicTime T₀ j := by
      have h2 : B ^ (9 : ℝ) * U ^ ρ ≤ T₀ := by
        refine le_trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (by positivity) (by positivity)) hT
      have h3 : (2 : ℝ) ^ (ex i * j) ≤ 2 ^ j := by
        rw [← Real.rpow_natCast 2 j]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_of_le_one_left (Nat.cast_nonneg _) (hex1 i hi))
      rw [dyadicTime, mul_comm (2 ^ j)]
      exact mul_le_mul h2 h3 (by positivity) (by linarith)
    have h4 := hl2x i j
    linarith
  -- the data
  set Om : ℕ → ℕ → ℝ := fun i j => (2 * K) ^ cO * dyadicTime T₀ j ^ δ *
    (U * (l i j : ℝ) ^ 2 * 2 ^ (-(σ i * j)) / dyadicTime T₀ j) with hOm
  set Xi : ℕ → ℕ → ℝ := fun i j => (2 * K) ^ cX * dyadicTime T₀ j ^ δ *
    (√U * dyadicTime T₀ j / (l i j : ℝ) ^ d) with hXi
  set η₀ : ℝ := (2 * K) ^ C * B⁻¹ with hη₀
  have htj0 : ∀ j, 0 < dyadicTime T₀ j := fun j => by linarith [htj j]
  have hOm0 : ∀ i j, 0 ≤ Om i j := fun i j => by
    have := htj0 j
    positivity
  have hXi0 : ∀ i j, 0 ≤ Xi i j := fun i j => by
    have := htj0 j
    positivity
  have hη0 : 0 ≤ η₀ := by positivity
  -- (SMALL)
  have hsmall : Kmax * η₀ ≤ ϑ := by
    have h1 : η₀ ≤ 2 ^ (-(Kmax / ϑ)) := by
      have h2 : η₀ = (2 * K) ^ (C - k) := by
        rw [hη₀, hB, Real.rpow_sub h2K0, div_eq_mul_inv]
      rw [h2]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * K)
        (by linarith : C - k ≤ -(Kmax / ϑ))).trans ?_
      exact Real.rpow_le_rpow_of_nonpos two_pos h2K
        (neg_nonpos.2 (div_nonneg hKmax0 hϑ0.le))
    have h3 : Kmax / ϑ ≤ 2 ^ (Kmax / ϑ) := self_le_two_rpow _
    have h4 : Kmax ≤ ϑ * 2 ^ (Kmax / ϑ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hϑ0).1 h3
    refine (mul_le_mul_of_nonneg_left h1 hKmax0).trans ?_
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h4
  have hκη : ∀ i < N, bootFactor σ i * η₀ ≤ ϑ := fun i hi => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hη0) hsmall
    exact Finset.single_le_sum (fun i _ => hκ0 i) (Finset.mem_range.2 hi)
  have hbc : ∀ i ≤ N, bootConst σ (fun _ => η₀) i = 1 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [bootConst, ih (by omega), mul_one]
      exact max_eq_left ((hκη i (by omega)).trans hϑ1)
  -- the energies
  have haffT := fun t (ht : 1 ≤ t) => haff n S E K U hK hU hE p t ht
  have henT := fun t (ht : 1 ≤ t) => (hen d s hd1 n S E K U hK hU hE p t ht).2.2.2.2.2.2
  have hDinc := (hen d s hd1 n S E K U hK hU hE p T₀ hT1).2.1
  have hf : MassiveFacts E p K U ca (cq 2) :=
    { meas := fun t ht => (haffT t ht).1
      stat := fun t ht => (haffT t ht).2.1
      diff := fun t ht => (haffT t ht).2.2.1
      bdd := fun t ht => (haffT t ht).2.2.2.1
      slope := fun t ht => (haffT t ht).2.2.2.2.2.2.2.1
      moment := fun t ht => (haffT t ht).2.2.2.2.2.2.2.2 2 one_le_two
      equation := henT }
  have hincm : ∀ j y, Measurable fun x => E.increment p T₀ j x y := by
    intro j y
    cases j with
    | zero => exact hf.meas T₀ hT1 y
    | succ j => exact (hf.meas _ (hT1.trans (htj _)) y).sub (hf.meas _ (hT1.trans (htj _)) y)
  refine ⟨fun i j => boxWeight (l i j), Om, Xi, fun _ => η₀,
    ⟨fun i _ j => isAverageWeight_boxWeight _, fun i _ j => ⟨hOm0 i j, hXi0 i j, hη0⟩,
      ?_, ?_, ?_, ?_, ?_⟩⟩
  -- (OSC)
  · intro i hi J M hM hx j hj
    have ht0 : 0 < dyadicTime T₀ j := htj0 j
    obtain ⟨b, hbm, hbmem, hb⟩ := hosc n S E K U hK hU hE hadm p hf T₀ hT1 hUT j J hj M (σ i) hM
      (hσ0 i) ((hσle i hi.le).trans hN1.le) hx hDinc (l i j) (hl1 i j) (hlT i hi j)
    refine ⟨b, hbm, hbmem, ?_⟩
    have hfmeas : ∀ z, Measurable fun x => faceSum z fun y =>
        E.mass x y * (E.increment p T₀ j x y - b x) ^ 2 := fun z =>
      Finset.measurable_sum _ fun _ _ => (hE.measurable_mass _).mul
        (((hincm j _).sub hbm).pow_const 2)
    have hav := lintegral_tsum_boxWeight_le (μ := E.law) (l i j) _ hfmeas hb
    rw [WalkEnv.spread]
    refine (mul_le_mul_right hav _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
    simp only [hOm]
    ring
  -- (VAR)
  · intro i hi j
    have h := hlT i hi j
    have ht1 : 1 ≤ dyadicTime T₀ j := hT1.trans (htj j)
    exact hvar n S E K U hK hU hE p (l i j) (hl1 i j) _ _ (hUT.trans (htj j)) le_rfl
      (by linarith)
  · intro i hi j
    have h := hlT i hi (j + 1)
    rw [hsucc] at h
    have ht1 : 1 ≤ dyadicTime T₀ j := hT1.trans (htj j)
    refine hvar n S E K U hK hU hE p (l i (j + 1)) (hl1 i (j + 1)) _ _ (hUT.trans (htj j)) ?_
      (by linarith)
    rw [hsucc]
    linarith
  -- (EXP)
  · intro i hi j
    have hΦ : δ - σ i - 1 + 2 * ex i ≤ -σ (i + 1) := by
      have h1 : -σ i - 1 + 2 * ex i = -((d - 2 + σ i * d) / (d + 2)) := by
        simp only [hex]
        field_simp
        ring
      have h2 : σ (i + 1) + τ ≤ (d - 2 + σ i * d) / (d + 2) := by
        rw [le_div_iff₀ (by positivity), hσsucc]
        have h3 := hσle i hi.le
        have h4 : τ * (d + 2) = (d - 2 - 2 * sN) / 2 := by
          rw [hτ]
          field_simp
        have h5 := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ d + 2)
        linear_combination 2 * h3 + h5 + 2 * h4
      linarith
    have hΦ' : δ + 1 - ex i * d ≤ -σ (i + 1) := by
      have h1 : ex i * d - 1 = -σ i - 1 + 2 * ex i + 2 * σ i + 2 - 2 * ex i + ex i * d -
          σ i - 2 := by ring
      have h2 : -σ i - 1 + 2 * ex i = 1 - ex i * d := by
        simp only [hex]
        field_simp
        ring
      linarith
    exact exp_step (θ := θ₀) (ρ := ρ) (e := ex i) (s := σ i) (T₀ := T₀) (l := (l i j : ℝ))
      (cO := cO) (cX := cX) h2K hB1 hU hδ0.le hδ20 hT hT' (hlx i j) (hl2x i j) hΦ hΦ' hd
      (by linarith) (by linarith) hcO0 hcX0 rfl
  -- (SMALL)
  · rw [IsBootSmall, hbc (N - 1) (Nat.sub_le _ _), mul_one]
    exact hκη (N - 1) (Nat.sub_lt hN0 one_pos)

end HDHC
