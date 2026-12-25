module

public import HDHC.Defs.Exterior.Blocks
public import HDHC.Defs.Exterior.ThinSetting
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Numbers and elementary probability for Proposition 9.1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

/-! ## The inequality for `P_*` -/

/-- From `q⁴ ≤ θ (q + q²)` and `θ = 3 k² T` with `T⁴ ≤ Z³`, `T² ≤ Z`. -/
theorem quartic_le {k T Z q : ℝ} (hk : 1 ≤ k) (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hq : 0 ≤ q)
    (h : q ^ 4 ≤ 3 * k ^ 2 * T * (q + q ^ 2)) (h4 : T ^ 4 ≤ Z ^ 3) (h2 : T ^ 2 ≤ Z) :
    q ^ 4 ≤ 144 * k ^ 6 * Z := by
  have hk6 : k ^ 4 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
  have hθ : 0 ≤ 3 * k ^ 2 * T := by positivity
  rcases hq.eq_or_lt with rfl | hq0
  · have : 0 ≤ 144 * k ^ 6 * Z := by positivity
    simpa using this
  rcases le_total q 1 with h1 | h1
  · have h5 : q ^ 3 ≤ 6 * k ^ 2 * T := by
      have h6 : q * q ^ 3 ≤ q * (6 * k ^ 2 * T) := by nlinarith [mul_nonneg hθ hq]
      exact le_of_mul_le_mul_left h6 hq0
    have h7 : (q ^ 4) ^ 3 ≤ (144 * k ^ 6 * Z) ^ 3 := by
      calc (q ^ 4) ^ 3 = (q ^ 3) ^ 4 := by ring
        _ ≤ (6 * k ^ 2 * T) ^ 4 := by gcongr
        _ = 1296 * k ^ 8 * T ^ 4 := by ring
        _ ≤ 2985984 * k ^ 18 * Z ^ 3 := by
            gcongr
            · norm_num
            · norm_num
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h7
  · have h5 : q ^ 2 ≤ 6 * k ^ 2 * T := by
      have h6 : q ^ 2 * q ^ 2 ≤ q ^ 2 * (6 * k ^ 2 * T) := by
        nlinarith [mul_nonneg hθ (by nlinarith : 0 ≤ q ^ 2 - q)]
      exact le_of_mul_le_mul_left h6 (by positivity)
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ ≤ (6 * k ^ 2 * T) ^ 2 := by gcongr
      _ = 36 * k ^ 4 * T ^ 2 := by ring
      _ ≤ 144 * k ^ 6 * Z := by gcongr; norm_num

/-- E50, the last step: the inequalities (11.9) and (11.10) with the four costs (11.12), all losses
at most `U^{5α}`, give `P_* ≤ 144 k⁶ U^{-1/160}`. -/
theorem projection_number {k U p : ℝ} (hk : 1 ≤ k) (hU : 1 ≤ U) (hp : 0 ≤ p)
    (h : p ≤ √(2 * k * (√(k * U ^ (8 * Exterior.alp)) *
            √(k * U ^ (5 * Exterior.alp) *
              (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp))) +
          √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (12 * Exterior.alp))) +
          k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (8 * Exterior.alp)) +
        √p * √(k * U ^ (-(1 / 10) + 8 * Exterior.alp))) :
    p ≤ 144 * k ^ 6 * U ^ (-(1 / 160) : ℝ) := by
  have hU0 : 0 < U := by linarith
  have hk0 : 0 < k := by linarith
  have mono : ∀ {x y : ℝ}, x ≤ y → U ^ x ≤ U ^ y := fun hxy =>
    Real.rpow_le_rpow_of_exponent_le hU hxy
  have add : ∀ x y : ℝ, U ^ x * U ^ y = U ^ (x + y) := fun x y => (Real.rpow_add hU0 x y).symm
  have pw : ∀ (x : ℝ) (j : ℕ), (U ^ x) ^ j = U ^ (x * j) := fun x j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
  have pos : ∀ x : ℝ, 0 < U ^ x := fun x => Real.rpow_pos_of_pos hU0 x
  have hk2 : k ≤ k ^ 2 := by nlinarith
  rcases le_total p (U ^ (-(1 / 160) : ℝ)) with h0 | h0
  · refine h0.trans (le_mul_of_one_le_left (pos _).le ?_)
    nlinarith [one_le_pow₀ (n := 6) hk]
  set s := √p with hs
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp
  have hs0 : 0 ≤ s := Real.sqrt_nonneg p
  have hsU : U ^ (-(1 / 320) : ℝ) ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pw]
    exact (mono (by norm_num)).trans h0
  set E := U ^ (-(1 / 100) + 10 * Exterior.alp) with hE
  have hE0 : 0 < E := pos _
  -- the near costs
  have h1 : √(k * U ^ (8 * Exterior.alp)) * √(k * U ^ (5 * Exterior.alp) *
      (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp))) ≤ 2 * k * E * s := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : U ^ (-(1 / 10) + 7 * Exterior.alp) ≤ U ^ (-(1 / 50) : ℝ) * p := by
      calc U ^ (-(1 / 10) + 7 * Exterior.alp)
          ≤ U ^ (-(1 / 50) + -(1 / 160) : ℝ) := mono (by norm_num [Exterior.alp])
        _ = U ^ (-(1 / 50) : ℝ) * U ^ (-(1 / 160) : ℝ) := (add _ _).symm
        _ ≤ _ := by gcongr
    calc k * U ^ (8 * Exterior.alp) * (k * U ^ (5 * Exterior.alp) *
          (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp)))
        ≤ k * U ^ (8 * Exterior.alp) * (k * U ^ (5 * Exterior.alp) *
          (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 50) : ℝ) * p)) := by gcongr
      _ = 2 * k ^ 2 * p *
          (U ^ (8 * Exterior.alp) * U ^ (5 * Exterior.alp) * U ^ (-(1 / 50) : ℝ)) := by ring
      _ ≤ 4 * k ^ 2 * p * E ^ 2 := by
          rw [add, add, hE, pw]
          gcongr
          · norm_num
          · norm_num [Exterior.alp]
      _ = (2 * k * E * s) ^ 2 := by rw [← hs2]; ring
  -- the far costs
  have hfar : U ^ (-(1 / 20) + 10 * Exterior.alp) ≤ E * s := by
    calc U ^ (-(1 / 20) + 10 * Exterior.alp)
        ≤ U ^ ((-(1 / 100) + 10 * Exterior.alp) + -(1 / 320)) :=
          mono (by linarith)
      _ = E * U ^ (-(1 / 320) : ℝ) := (add _ _).symm
      _ ≤ E * s := by gcongr
  have h2 : √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (12 * Exterior.alp)) ≤
      k * E * s := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc k * U ^ (-(1 / 10) + 8 * Exterior.alp) * (k * U ^ (12 * Exterior.alp))
        = k ^ 2 * (U ^ (-(1 / 10) + 8 * Exterior.alp) * U ^ (12 * Exterior.alp)) := by ring
      _ = (k * U ^ (-(1 / 20) + 10 * Exterior.alp)) ^ 2 := by
          rw [add, mul_pow, pw]
          congr 2
          push_cast
          ring
      _ ≤ (k * (E * s)) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : k * U ^ (-(1 / 10) + 8 * Exterior.alp) ≤ k ^ 2 * E * s := by
    calc k * U ^ (-(1 / 10) + 8 * Exterior.alp)
        ≤ k ^ 2 * U ^ (-(1 / 20) + 10 * Exterior.alp) := by
          exact mul_le_mul hk2 (mono (by norm_num [Exterior.alp])) (pos _).le (by positivity)
      _ ≤ k ^ 2 * (E * s) := by gcongr
      _ = _ := by ring
  set T := U ^ (-(1 / 200) + 9 * Exterior.alp) with hT
  have hT0 : 0 < T := pos _
  have hq2 : √s ^ 2 = s := Real.sq_sqrt hs0
  have h4 : √(2 * k * (√(k * U ^ (8 * Exterior.alp)) *
            √(k * U ^ (5 * Exterior.alp) *
              (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp))) +
          √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (12 * Exterior.alp))) +
          k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (8 * Exterior.alp)) ≤
      3 * k ^ 2 * T * √s := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ (2 * k * (2 * k * E * s + k * E * s) + k ^ 2 * E * s) *
          (k * U ^ (8 * Exterior.alp)) := by gcongr
      _ = 7 * k ^ 3 * s * (E * U ^ (8 * Exterior.alp)) := by ring
      _ ≤ 9 * k ^ 4 * s * T ^ 2 := by
          have h5 : E * U ^ (8 * Exterior.alp) = T ^ 2 := by
            rw [hE, add, hT, pw]
            congr 1
            push_cast
            ring
          rw [h5]
          have h6 : k ^ 3 ≤ k ^ 4 := pow_le_pow_right₀ hk (by norm_num)
          gcongr
          norm_num
      _ = (3 * k ^ 2 * T * √s) ^ 2 := by rw [mul_pow, hq2]; ring
  have h5 : s * √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) ≤ 3 * k ^ 2 * T * s := by
    have h6 : √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) ≤ 3 * k ^ 2 * T := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc k * U ^ (-(1 / 10) + 8 * Exterior.alp) ≤ (9 * k ^ 4) * T ^ 2 := by
            rw [hT, pw]
            refine mul_le_mul ?_ (mono (by norm_num [Exterior.alp])) (pos _).le (by positivity)
            nlinarith [pow_le_pow_right₀ hk (by norm_num : 1 ≤ 4), pow_pos hk0 4]
        _ = _ := by ring
    calc _ ≤ s * (3 * k ^ 2 * T) := by gcongr
      _ = _ := by ring
  have hp4 : √s ^ 4 = p := by
    calc √s ^ 4 = (√s ^ 2) ^ 2 := by ring
      _ = p := by rw [hq2, hs2]
  rw [← hp4]
  refine quartic_le hk hT0.le (pos _).le (Real.sqrt_nonneg s) ?_ ?_ ?_
  · rw [hp4, hq2]
    calc p ≤ _ := h
      _ ≤ 3 * k ^ 2 * T * √s + 3 * k ^ 2 * T * s := add_le_add h4 h5
      _ = _ := by ring
  · rw [hT, pw, pw]
    exact mono (by norm_num [Exterior.alp])
  · rw [hT, pw]
    exact mono (by norm_num [Exterior.alp])

/-- The number of slabs enters through a logarithm only. -/
theorem log_slabs_le {U : ℝ} (hU : 1 ≤ U) {k : ℕ} (hk : (k : ℝ) ≤ 8 * U ^ 20) :
    8 * (2 + Real.logb 2 k) ≤ 400000 * U ^ (1 / 1000 : ℝ) := by
  have hU0 : 0 < U := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
    norm_num at this ⊢
    linarith
  have h1 : Real.log U ≤ 1000 * U ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_rpow_div hU0.le (ε := 1 / 1000) (by norm_num)
    calc _ ≤ _ := this
      _ = _ := by ring
  have h2 : 1 ≤ U ^ (1 / 1000 : ℝ) := Real.one_le_rpow hU (by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp
    linarith
  have h3 : Real.logb 2 k ≤ 3 + 40 * Real.log U := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast h0
    calc Real.logb 2 k ≤ Real.logb 2 (8 * U ^ 20) :=
          Real.logb_le_logb_of_le (by norm_num) hk0 hk
      _ = 3 + 20 * Real.logb 2 U := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
            show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
      _ ≤ 3 + 40 * Real.log U := by
          have h4 : Real.logb 2 U ≤ 2 * Real.log U := by
            rw [Real.logb, div_le_iff₀ (by linarith)]
            nlinarith [Real.log_nonneg hU]
          linarith
  nlinarith

/-! ## Elementary probability -/

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The variance is at most the mean square distance from any number. -/
theorem evariance_le_lintegral_sub_sq [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (a : ℝ) :
    evariance X μ ≤ ∫⁻ x, ENNReal.ofReal ((X x - a) ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal ((X x - a) ^ 2) ∂μ = ∞
  · rw [h]
    exact le_top
  have hY : AEStronglyMeasurable (fun x => X x - a) μ := hX.sub aestronglyMeasurable_const
  have hi : Integrable (fun x => (X x - a) ^ 2) μ := by
    refine ⟨hY.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact lt_top_iff_ne_top.2 h
  have hY2 : MemLp (fun x => X x - a) 2 μ := (memLp_two_iff_integrable_sq hY).2 hi
  have hX2 : MemLp X 2 μ := by
    have h1 := hY2.add (memLp_const a)
    have h2 : (fun x => X x - a) + (fun _ => a) = X := by
      ext x
      simp
    rwa [h2] at h1
  rw [← hX2.ofReal_variance_eq, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => sq_nonneg _), ← variance_sub_const hX a]
  exact ENNReal.ofReal_le_ofReal (variance_le_expectation_sq hY)

/-- `x ↦ x` cut off at `±M` has values between `-M` and `M`. -/
theorem Exterior.abs_clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |Exterior.clip M x| ≤ M := by
  rw [abs_le, Exterior.clip]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The clipped number is the nearest one in `[-M, M]`. -/
theorem Exterior.abs_sub_clip_le {M : ℝ} (hM : 0 ≤ M) (x y : ℝ) :
    |x - Exterior.clip M x| ≤ |y - x| + |y - Exterior.clip M y| := by
  have h1 : |x - Exterior.clip M x| ≤ |x - Exterior.clip M y| := by
    have h2 := abs_le.1 (Exterior.abs_clip_le hM y)
    simp only [Exterior.clip] at h2 ⊢
    rcases le_total x M with h | h
    · rcases le_total (-M) x with h' | h'
      · rw [min_eq_right h, max_eq_right h', sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith)]
        rw [abs_of_nonpos (by linarith)]
        linarith
    · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      rw [abs_of_nonneg (by linarith)]
      linarith
  have h3 := abs_sub_le x y (Exterior.clip M y)
  rw [abs_sub_comm x y] at h3
  linarith

/-- The projections of a bounded function of the blocks have a finite sum of squares. -/
theorem blockSum_lt_top {I J : Type} {S : I → Type} [∀ i, MeasurableSpace (S i)] [Fintype J]
    [DecidableEq J] (b : I → J) (Q : Measure (∀ i, S i)) [IsProbabilityMeasure Q] (D : Finset J)
    {G : (∀ i, S i) → ℝ} {M : ℝ} (hG : ∀ x, |G x| ≤ M) : blockSum b Q D G < ∞ := by
  have h1 : ∀ D' x, |blockMean b Q D' G x| ≤ M := fun D' x => by
    have := norm_integral_le_of_norm_le_const (μ := Q)
      (f := fun x' => G (mergeBlocks b D' x x')) (C := M)
      (Filter.Eventually.of_forall fun x' => hG _)
    simpa [blockMean] using this
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  calc ∫⁻ x, ENNReal.ofReal (blockPart b Q D G j x ^ 2) ∂Q
      ≤ ∫⁻ _, ENNReal.ofReal ((2 * M) ^ 2) ∂Q := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        have h2 := h1 (insert j D) x
        have h3 := h1 D x
        rw [abs_le] at h2 h3
        refine sq_le_sq' ?_ ?_ <;> simp only [blockPart] <;> linarith [h2.1, h2.2, h3.1, h3.2]
    _ < ∞ := by simp

end

end HDHC
