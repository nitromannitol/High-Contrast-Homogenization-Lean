module

public import HDHC.Statements.ThreeStart.IsotropicSamples
public import HDHC.Statements.ThreeStart.LinearVariance
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Bounds
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Components
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Cube
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Moment
public import HDHC.Proofs.ThreeStart.IsotropicSamples.Removal

/-!
# Isotropic averages of the cell samples, d = 3

Target `IsotropicSamples.Stmt`.

The solution used is that of `StartVoltage`; its differences are determined by the slope (6.19).
The six components of the two samples are bounded in `IsotropicSamples/Bounds.lean`, and the near
weight is removed at the end by (6.16).

The statements `StartVoltage` and `LinearVariance` (T3.2) are hypotheses.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

open IsotropicT1 in
/-- **T3.3**, the samples. -/
theorem IsotropicSamples.proof_of (hSV : StartVoltage.Stmt) (hLV : LinearVariance.Stmt) :
    IsotropicSamples.Stmt := by
  intro s C₀ b k hC₀ hb δ hδ
  -- the exponent of the decay
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧ 1 - 2 * a ≤ δ / 8 := by
    refine ⟨1 / 2 - min (δ / 16) (1 / 4), ?_, ?_, ?_⟩
    · have := min_le_right (δ / 16) (1 / 4)
      linarith
    · have : 0 < min (δ / 16) (1 / 4) := lt_min (by positivity) (by norm_num)
      linarith
    · have := min_le_left (δ / 16) (1 / 4)
      linarith
  obtain ⟨σ, δ₁, haσ, -, hδ₁, -, h⟩ := hSV a ha0 ha1
  obtain ⟨csv, ks, h⟩ := h s
  obtain ⟨k0, hks, hk00⟩ : ∃ k0 : ℝ, ks ≤ k0 ∧ 0 ≤ k0 :=
    ⟨max ks 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨cw, c4, hvolt⟩ := h k0 hks
  obtain ⟨cS, hcS, hsq⟩ := sq_samples_le (d := 3) (by norm_num) s.c
  obtain ⟨clv, hlv⟩ := hLV 3 s (C₀ + 1) (by norm_num) (by linarith) (δ / 16) (by positivity)
  obtain ⟨ca, cqa, haff⟩ := AffineEnvironment.proof 3 s (by norm_num)
  have hcS0 : (0 : ℝ) ≤ cS := zero_le_one.trans hcS
  have hC00 : (0 : ℝ) ≤ C₀ := zero_le_one.trans hC₀
  -- the constants
  obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ, p0 = 1 + δ₁ / 2 := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r2 : ℝ, r2 = p0 * (1 + δ₁) / (δ₁ / 2) := ⟨_, rfl⟩
  have hp01 : 1 < p0 := by rw [hp0]; linarith
  set Θ : ℝ := C₀ * (C₀ + 1) ^ 3 with hΘ
  set Θ2 : ℝ := C₀ ^ 2 * (C₀ + 1) ^ 3 with hΘ2
  have hΘ20 : 0 ≤ Θ2 := by rw [hΘ2]; positivity
  set X : ℝ := (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + 1 + max (c4 / (1 + δ₁)) 0 + max (s.cH (cS * r2) / r2) 0
    with hX
  set bb : ℝ := max X (3 * (2 * (k : ℝ) + 1)) with hbb
  have hbb1 : 1 ≤ bb := by
    refine le_trans ?_ (le_max_right _ _)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨cL, hrem⟩ := remove_nearWeight s b k (p0 := p0) (bb := bb) (δ := δ) hp01 hbb1
    (le_max_right _ _) hδ
  set cm : ℝ := max ((⌈72 * (C₀ + 2) * Θ2⌉₊ : ℝ) + (20 * k0 + clv + (1 + 20 * k0) * (δ / 16)))
    ((⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + cw a cS 0 (δ / 8)) + 1 with hcm
  have hcm1 : (⌈72 * (C₀ + 2) * Θ2⌉₊ : ℝ) + (20 * k0 + clv + (1 + 20 * k0) * (δ / 16)) + 1 ≤
      cm := add_le_add (le_max_left _ _) le_rfl
  have hcm2 : (⌈24 * Θ ^ 2 * cS⌉₊ : ℝ) + cw a cS 0 (δ / 8) + 1 ≤ cm :=
    add_le_add (le_max_right _ _) le_rfl
  refine ⟨cL + max cm 0 + 1, ?_⟩
  intro n S _ _ E K U hK hU hE hmass T Km hmean p u hu r θ hr hθ
  have := hE.isProbabilityMeasure
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have hUr : 1 ≤ U * r := one_le_mul_of_one_le_of_one_le hU hr
  -- the solution of `StartVoltage`
  obtain ⟨u₀, H⟩ := hvolt n S E K U hK hU hE hmass p
  have hSC := StationaryCancellation.proof 3 s (by norm_num) n S E K U hK hU hE
  have hsame := hSC.2 p u u₀ hu H.isSolution
  have hconst : ∀ᵐ x ∂E.law, ∀ z, ∃ κ : ℝ,
      cellVolt (u x) z = fun c => cellVolt (u₀ x) z c + κ := by
    filter_upwards [hsame] with x hx z
    let c₀ : Terminal 3 n := ⟨0, true, fun _ => ⟨0, by positivity⟩⟩
    refine ⟨cellVolt (u x) z c₀ - cellVolt (u₀ x) z c₀, funext fun c => ?_⟩
    have := hx (glue z c) (glue z c₀)
    simp only [cellVolt]
    linarith
  have hee : E.meanEnergy u = E.meanEnergy u₀ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hconst, hE.isNetworkField] with x hx hnet
    obtain ⟨κ, hκ⟩ := hx 0
    change ENNReal.ofReal (energy (E.field x 0) (cellVolt (u x) 0)) =
      ENNReal.ofReal (energy (E.field x 0) (cellVolt (u₀ x) 0))
    rw [hκ, energy_add_const (hnet.regular 0).isNetwork]
  have herr : ∀ᵐ x ∂E.law,
      E.momentError U (T + Km) p u θ x = E.momentError U (T + Km) p u₀ θ x := by
    filter_upwards [hconst, hE.isNetworkField] with x hx hnet
    have h2 : ∀ z, cellSlope (cellVolt (u x) z) = cellSlope (cellVolt (u₀ x) z) := by
      intro z
      obtain ⟨κ, hκ⟩ := hx z
      rw [hκ, cellSlope_add_const]
    have h3 : ∀ z, E.physCurrent U u x z = E.physCurrent U u₀ x z := by
      intro z
      obtain ⟨κ, hκ⟩ := hx z
      simp only [WalkEnv.physCurrent, hκ, mulVec_add_const (hnet.regular z).isNetwork]
    simp only [WalkEnv.momentError, h2, h3]
  have hlhs : ∫⁻ x, E.nearWeight k x ^ b *
        ENNReal.ofReal (E.momentError U (T + Km) p u θ x) ∂E.law =
      ∫⁻ x, E.nearWeight k x ^ b *
        ENNReal.ofReal (E.momentError U (T + Km) p u₀ θ x) ∂E.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [herr] with x hx
    rw [hx]
  rw [hlhs, hee]
  -- the cube of the weights
  obtain ⟨lo, L, hL1, hLr, hθF, hθ1, hθ2⟩ := weight_cube hC₀ hr hθ
  -- the higher moment
  have hu₀m := H.measurable
  have hetop : E.meanEnergy u₀ ≠ ∞ := H.energy_lt_top.ne
  have hstat : HasStationaryDiff E.law u₀ := hasStationaryDiff_of_sub_linear H.stationary
  set N0 : ℝ := (2 * K * U) ^ (c4 / (1 + δ₁)) * (2 * K) ^ (s.cH (cS * r2) / r2) with hN0
  have h2KU0 : (0 : ℝ) < 2 * K * U := mul_pos h2K0 hU0
  have hN00 : 0 ≤ N0 := mul_nonneg (Real.rpow_nonneg h2KU0.le _) (Real.rpow_nonneg h2K0.le _)
  have hZ0p : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≤ ENNReal.ofReal N0 * E.meanEnergy u₀ :=
    lqNorm_wEnergy_le hE hK hU hcS hu₀m hδ₁ hp0 hr2 hetop rfl H.higher
  have hZ0fin : lqNorm p0 (wEnergy E cS u₀ 0) E.law ≠ ∞ :=
    (hZ0p.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hetop.lt_top)).ne
  -- the six components
  have hpair := hSC.1 p p u₀ u₀ _ _ H.isSolution H.isSolution
  obtain ⟨cg, cj, hZeq⟩ := exists_components (p := p) (D₀ := T + Km) hE hU hcS0 (hsq n) hu₀m
    hstat hp01.le hZ0fin hpair.1 (hmean.current p u₀ H.isSolution) hθF
  have hcomp := fun c : Sampled E U cS u₀ (cubeCells lo L) θ =>
    component_bounds (N0 := N0) (p0 := p0) hE hK hU hcS hr hC₀ hδ ha0 ha1 ha2 haσ hk00 hp01.le
      hΘ20 hcm1 hcm2 H hstat hZ0p rfl hLr hθ1 hθ2
      (fun t a' c' htU hLt hsupp => hlv n S E K U hK hU hE p t L lo a' c' htU hL1 hLt hsupp)
      (fun t ht => by
        obtain ⟨h1, -, h2, -⟩ := haff n S E K U hK hU hE p t ht
        exact ⟨h1, h2⟩) c
  -- the sum of the six squares
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = U * min 1 (U ^ 2 / r) := ⟨_, rfl⟩
  rw [← hM] at hcomp ⊢
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hU0.le (le_min zero_le_one (div_nonneg (sq_nonneg _) hr0.le))
  have hMr : 1 / (U * r) ≤ M := by
    have h1 : 1 / (U * r) ≤ 1 := (div_le_one (zero_lt_one.trans_le hUr)).2 hUr
    rw [hM]
    rcases le_total (1 : ℝ) (U ^ 2 / r) with h | h
    · rw [min_eq_left h, mul_one]
      exact h1.trans hU
    · rw [min_eq_right h, show U * (U ^ 2 / r) = U ^ 3 / r by ring]
      exact (one_div_le_one_div_of_le hr0 (le_mul_of_one_le_left hr0.le hU)).trans
        (div_le_div_of_nonneg_right (one_le_pow₀ hU) hr0.le)
  set Z : Sample 3 S → ℝ≥0∞ := fun x => ∑ i, ((cg i).dev x + (cj i).dev x) with hZ
  have hgm : ∀ i, Measurable (cg i).dev := fun i => (cg i).measurable_dev hu₀m
  have hjm : ∀ i, Measurable (cj i).dev := fun i => (cj i).measurable_dev hu₀m
  have hZm : Measurable Z := Finset.measurable_sum _ fun i _ => (hgm i).add (hjm i)
  set A : ℝ := (2 * K) ^ cm * (U * r) ^ (δ / 2) * M with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
    (Real.rpow_nonneg (zero_le_one.trans hUr) _)) hM0
  have hZint : ∫⁻ x, Z x ∂E.law ≤ ENNReal.ofReal A * E.meanEnergy u₀ := by
    have h1 : ∫⁻ x, Z x ∂E.law =
        ∑ i, (∫⁻ x, (cg i).dev x ∂E.law + ∫⁻ x, (cj i).dev x ∂E.law) := by
      rw [hZ, lintegral_finsetSum _ fun i _ => by exact (hgm i).add (hjm i)]
      exact Finset.sum_congr rfl fun i _ => lintegral_add_left (hgm i) _
    have h2 : ENNReal.ofReal A * E.meanEnergy u₀ = ∑ _i : Fin 3,
        (ENNReal.ofReal ((2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 * M) * E.meanEnergy u₀ +
          ENNReal.ofReal ((2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 * M) * E.meanEnergy u₀) := by
      have h3 : 0 ≤ (2 * K) ^ cm * (U * r) ^ (δ / 2) / 6 * M :=
        mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
          (Real.rpow_nonneg (zero_le_one.trans hUr) _)) (by norm_num)) hM0
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_mul,
        ← mul_assoc, ← ENNReal.ofReal_add h3 h3, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hA]
      congr 2
      push_cast
      ring
    rw [h1, h2]
    exact Finset.sum_le_sum fun i _ => add_le_add (hcomp (cg i)).1 (hcomp (cj i)).1
  have hZp : lqNorm p0 Z E.law ≤ ENNReal.ofReal ((2 * K * (U * r)) ^ bb) * E.meanEnergy u₀ := by
    have h1 : lqNorm p0 Z E.law ≤
        ∑ i, (lqNorm p0 (cg i).dev E.law + lqNorm p0 (cj i).dev E.law) := by
      refine (lqNorm_sum_le Finset.univ (fun i => by exact (hgm i).add (hjm i)) hp01.le).trans ?_
      exact Finset.sum_le_sum fun i _ => lqNorm_add_le (hgm i) (hjm i) hp01.le
    refine h1.trans ((Finset.sum_le_sum fun i _ =>
      add_le_add (hcomp (cg i)).2 (hcomp (cj i)).2).trans ?_)
    have h3 : 0 ≤ 4 * Θ ^ 2 * cS * U * N0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcS0) hU0.le) hN00
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_mul,
      ← mul_assoc, ← ENNReal.ofReal_add h3 h3, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 := moment_numbers (Θ := Θ) (cS := cS) (α := c4 / (1 + δ₁))
      (β := s.cH (cS * r2) / r2) (X := bb) hK hU hr (le_max_left _ _)
    refine le_trans (le_of_eq ?_) h4
    rw [hN0]
    push_cast
    ring
  -- removing the near weight
  have h1 := hrem n S E K U hK hU hE (U * r) M cm (cL + max cm 0 + 1) Z (E.meanEnergy u₀) hUr hMr
    hZm le_rfl hZint hZp
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h1
  rw [hZeq]

end HDHC
