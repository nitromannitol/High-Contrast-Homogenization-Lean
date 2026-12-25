module

public import HDHC.Defs.SanityField
public import HDHC.Statements.Foundation.ScaleMoments
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proof of the moment bound for the random scale

With `M = 2K`, the growth condition gives `Ψ(M^j) ≥ M^{j(j-1)/2}`. The scale is cut at the levels
`M^j`, and the bounds of the pieces are summed.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- `Ψ((2K)^j) ≥ (2K)^{j(j-1)/2}`. -/
theorem IsGauge.rpow_le {Ψ : ℝ → ℝ} {K : ℝ} (h : IsGauge Ψ K) (hK : 1 < K) (j : ℕ) :
    (2 * K) ^ ((j : ℝ) * (j - 1) / 2) ≤ Ψ ((2 * K) ^ j) := by
  have hM : 1 ≤ 2 * K := by linarith
  induction j with
  | zero => simpa using h.one_le 1 zero_le_one
  | succ j ih =>
    have h1 : 1 ≤ (2 * K) ^ j := one_le_pow₀ hM
    have h2 := h.growth (2 * (2 * K) ^ j) (by linarith)
    have h3 : Ψ ((2 * K) ^ j) ≤ Ψ (2 * (2 * K) ^ j) :=
      h.monotone (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)
    have h4 := h.one_le (2 * (2 * K) ^ j) (by linarith)
    calc (2 * K) ^ (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) - 1) / 2)
        = (2 * K) ^ j * (2 * K) ^ ((j : ℝ) * (j - 1) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1
          push_cast
          ring
      _ ≤ (2 * K) ^ j * Ψ (2 * (2 * K) ^ j) := by gcongr; exact ih.trans h3
      _ ≤ 2 * (2 * K) ^ j * Ψ (2 * (2 * K) ^ j) := by nlinarith
      _ ≤ Ψ (K * (2 * (2 * K) ^ j)) := h2
      _ = _ := by congr 1; ring

/-- One piece: `M^{n(j+1)} M^{-j(j-1)/2} ≤ M^A 2^{-j}` with `A = n + (n + 3/2)² / 2`. -/
theorem rpow_piece_le {M n : ℝ} (hM : 2 ≤ M) (j : ℕ) :
    M ^ (n * (j + 1)) * (1 / M ^ ((j : ℝ) * (j - 1) / 2)) ≤
      M ^ (n + (n + 3 / 2) ^ 2 / 2) * (1 / 2) ^ j := by
  have h0 : 0 < M := by linarith
  calc _ = M ^ (n * (j + 1) - (j : ℝ) * (j - 1) / 2) := by
        rw [Real.rpow_sub h0, mul_one_div]
    _ ≤ M ^ (n + (n + 3 / 2) ^ 2 / 2 - j) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [sq_nonneg (n + 3 / 2 - j)])
    _ = M ^ (n + (n + 3 / 2) ^ 2 / 2) * (1 / M) ^ j := by
        rw [Real.rpow_sub h0, Real.rpow_natCast, one_div_pow, mul_one_div]
    _ ≤ _ := by gcongr

theorem max_one_rpow_le_tsum {M n s : ℝ} (hM : 2 ≤ M) (hn : 0 < n) :
    ENNReal.ofReal (max 1 s ^ n) ≤
      1 + ∑' j : ℕ, if M ^ j < s then ENNReal.ofReal (M ^ (n * (j + 1))) else 0 := by
  by_cases hs : s ≤ 1
  · rw [max_eq_left hs, Real.one_rpow, ENNReal.ofReal_one]
    exact le_self_add
  classical
  push Not at hs
  have hex : ∃ m : ℕ, s ≤ M ^ m :=
    (pow_unbounded_of_one_lt s (by linarith : 1 < M)).imp fun _ h => h.le
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex
    rw [h0, pow_zero] at this
    linarith
  have h1 : s ≤ M ^ (j + 1) := hj ▸ Nat.find_spec hex
  have h2 : M ^ j < s := not_le.1 (Nat.find_min hex (by omega))
  refine le_trans ?_ (le_add_left (ENNReal.le_tsum j))
  rw [ite_eq_left h2, max_eq_right hs.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc s ^ n ≤ (M ^ (j + 1)) ^ n := Real.rpow_le_rpow (by linarith) h1 hn.le
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm n]
      push_cast
      rfl

/-- The bound in the extended reals. -/
theorem CoarseEllipticity.lintegral_scale_le {d : ℕ} {P : Measure (CoeffSpace d)}
    [IsProbabilityMeasure P] {E₀ : BlockMat d} {γ K : ℝ} {Ψ : ℝ → ℝ} {S : CoeffSpace d → ℝ}
    (h : CoarseEllipticity P E₀ γ K Ψ S) {n : ℝ} (hn : 0 < n) :
    ∫⁻ a, ENNReal.ofReal ((3 * max 1 (S a)) ^ n) ∂P ≤
      ENNReal.ofReal ((2 * K) ^ (2 * n + (n + (n + 3 / 2) ^ 2 / 2 + 2))) := by
  have hK := h.one_lt_K
  set M : ℝ := 2 * K with hMd
  have hM : 2 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  set A : ℝ := n + (n + 3 / 2) ^ 2 / 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hset : ∀ j : ℕ, MeasurableSet {a | M ^ j < S a} := fun j =>
    measurableSet_lt measurable_const h.measurable_S
  have hpiece : ∀ j : ℕ,
      ∫⁻ a, (if M ^ j < S a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) ∂P ≤
        ENNReal.ofReal (M ^ A * (1 / 2) ^ j) := by
    intro j
    have e : (fun a => if M ^ j < S a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) =
        {a | M ^ j < S a}.indicator fun _ => ENNReal.ofReal (M ^ (n * (j + 1))) := by
      funext a
      simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [e, lintegral_indicator_const (hset j), ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (rpow_piece_le hM j))
    refine mul_le_mul_of_nonneg_left ((h.tail _ (by positivity)).trans ?_) (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (h.isGauge.rpow_le hK j)
  have hmain : ∫⁻ a, ENNReal.ofReal (max 1 (S a) ^ n) ∂P ≤ ENNReal.ofReal (1 + M ^ A * 2) := by
    calc _ ≤ ∫⁻ a, (1 + ∑' j : ℕ,
          if M ^ j < S a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) ∂P :=
          lintegral_mono fun a => max_one_rpow_le_tsum hM hn
      _ = 1 + ∑' j : ℕ,
          ∫⁻ a, (if M ^ j < S a then ENNReal.ofReal (M ^ (n * (j + 1))) else 0) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun j =>
              (Measurable.ite (hset j) measurable_const measurable_const).aemeasurable]
      _ ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (M ^ A * (1 / 2) ^ j) := by
          gcongr with j
          exact hpiece j
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two,
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have h3 : (3 : ℝ) ^ n ≤ M ^ (2 * n) := by
    rw [Real.rpow_mul h0.le, Real.rpow_two]
    exact Real.rpow_le_rpow (by norm_num) (by nlinarith) hn.le
  have h4 : 1 + M ^ A * 2 ≤ M ^ (A + 2) := by
    have h5 : 1 ≤ M ^ A := Real.one_le_rpow (by linarith) hA0
    rw [Real.rpow_add h0 A 2, Real.rpow_two]
    nlinarith [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ M ^ 2 by nlinarith)
      (zero_le_one.trans h5)]
  calc _ = ∫⁻ a, ENNReal.ofReal (3 ^ n) * ENNReal.ofReal (max 1 (S a) ^ n) ∂P := by
        refine lintegral_congr fun a => ?_
        rw [Real.mul_rpow (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (3 ^ n) * ∫⁻ a, ENNReal.ofReal (max 1 (S a) ^ n) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (3 ^ n) * ENNReal.ofReal (1 + M ^ A * 2) := by gcongr
    _ = ENNReal.ofReal (3 ^ n * (1 + M ^ A * 2)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_add h0 (2 * n)]
        exact mul_le_mul h3 h4 (by positivity) (by positivity)

/-- The moments of the random scale, with `C₀ = 3n + (n + 3/2)² / 2 + 2`. -/
theorem ScaleMoments : ScaleMoments.Stmt := by
  intro n hn
  refine ⟨2 * n + (n + (n + 3 / 2) ^ 2 / 2 + 2), fun K hK d P E₀ γ Ψ S hP h => ?_⟩
  have hb := h.lintegral_scale_le hn
  have hm : Measurable fun a => (3 * max 1 (S a)) ^ n :=
    ((measurable_const.max h.measurable_S).const_mul 3).pow_const n
  have h0 : ∀ a, 0 ≤ (3 * max 1 (S a)) ^ n := fun a => by positivity
  have hi : Integrable (fun a => (3 * max 1 (S a)) ^ n) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ h0)).1
      (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hle : ∫ a, (3 * max 1 (S a)) ^ n ∂P ≤
      (2 * K) ^ (2 * n + (n + (n + 3 / 2) ^ 2 / 2 + 2)) := by
    rwa [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  refine ⟨⟨hi, hle⟩, fun hst z => ?_⟩
  have hz : MeasurePreserving (translateCoeff z) P P := ⟨measurable_translateCoeff z, hst z⟩
  refine ⟨hz.integrable_comp_of_integrable hi, le_of_eq_of_le ?_ hle⟩
  have h5 := integral_map (μ := P) (measurable_translateCoeff z).aemeasurable
    (f := fun a => (3 * max 1 (S a)) ^ n) hm.aestronglyMeasurable
  rw [hst z] at h5
  exact h5.symm

end HDHC
