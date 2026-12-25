module

public import HDHC.Proofs.Compact.MassLevel
public import HDHC.Proofs.Three.Samples
public import HDHC.Statements.Compact.LowerLevelFields
public import HDHC.Statements.Compact.LowerLevelMeans
public import HDHC.Statements.Three.EllipsoidDecay
public import HDHC.Statements.Three.LongWaves
public import HDHC.Statements.Three.UnitTestVariance

/-!
# Means over long ellipsoids: the assembly

The time `t` is the first dyadic time after `T₀ (l / S_U)²`. The order of the constants is `δ`; `κ`
and `a`, close to `min(1, (d-2)/2)`, relative to `δ / M`; the constants of DEC; the losses; `C`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

theorem le_rpow_two_mul {K y : ℝ} (hK : 1 < K) (hy : 0 ≤ y) : y ≤ (2 * K) ^ (2 * y) := by
  have := WalkW7.add_mul_rpow_le (b := 2 * K) (by linarith) hy le_rfl le_rfl le_rfl
  simpa using this

/-- The time of AC18f: the first dyadic time after `T₀ (l / r)²`. -/
theorem exists_long_time {U r l κ : ℝ} (hU : 1 ≤ U) (hr : 0 < r) (hl : r ≤ l) :
    ∃ j : ℕ, U * l ^ 2 * U ^ κ ≤ dyadicTime (U * r ^ 2 * U ^ κ) j ∧
      dyadicTime (U * r ^ 2 * U ^ κ) j ≤ 2 * (U * l ^ 2 * U ^ κ) := by
  have hU0 : 0 < U := by linarith
  have hlr : 1 ≤ (l / r) ^ 2 := one_le_pow₀ ((one_le_div hr).2 hl)
  obtain ⟨j, h1, h2⟩ := exists_nat_pow_near hlr one_lt_two
  have hTl : (l / r) ^ 2 * (U * r ^ 2 * U ^ κ) = U * l ^ 2 * U ^ κ := by field_simp
  have hT : 0 ≤ U * r ^ 2 * U ^ κ := by positivity
  have h3 : (2 : ℝ) ^ (j + 1) ≤ 2 * (l / r) ^ 2 := by rw [pow_succ']; linarith
  refine ⟨j + 1, ?_, ?_⟩
  · rw [dyadicTime, ← hTl]
    exact mul_le_mul_of_nonneg_right h2.le hT
  · rw [dyadicTime, ← hTl, ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right h3 hT

theorem long_time_le {K U l κ t M : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hκ : κ ≤ 1) (hl0 : 0 < l)
    (hl : l ≤ (2 * K * U) ^ M) (ht : t ≤ 2 * (U * l ^ 2 * U ^ κ)) :
    t ≤ (2 * K * U) ^ (2 * M + 2) := by
  have hU0 : 0 < U := by linarith
  have hB0 : 0 < 2 * K * U := by positivity
  have e1 : U ^ κ ≤ U := by
    conv_rhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU hκ
  have e2 : l ^ 2 ≤ (2 * K * U) ^ (2 * M) := by
    calc l ^ 2 ≤ ((2 * K * U) ^ M) ^ 2 := by gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; push_cast; ring
  have e3 : 2 * (U * U) ≤ (2 * K * U) ^ (2 : ℝ) := by
    have h : 2 ≤ (2 * K) * (2 * K) := by nlinarith
    rw [Real.rpow_two]
    calc 2 * (U * U) ≤ (2 * K) * (2 * K) * (U * U) := by gcongr
      _ = _ := by ring
  calc t ≤ 2 * (U * (2 * K * U) ^ (2 * M) * U) := ht.trans (by gcongr)
    _ = 2 * (U * U) * (2 * K * U) ^ (2 * M) := by ring
    _ ≤ (2 * K * U) ^ (2 : ℝ) * (2 * K * U) ^ (2 * M) := by gcongr
    _ = _ := by rw [← Real.rpow_add hB0, add_comm]

/-- `V_r(t) / V_l ≤ 2 U^κ (r / l)^{g₀}`. -/
theorem visitVolume_div_le {d n : ℕ} {S : Type*} {F : Level d n S} {r l t κ g₀ : ℝ} (hd : 2 ≤ d)
    (hU : 0 < F.U) (hA : 0 < F.A.det) (hr : 0 < r) (hl : r ≤ l) (hg : g₀ ≤ (d : ℝ) - 2)
    (ht0 : 0 < t) (ht : t ≤ 2 * (F.U * l ^ 2 * F.U ^ κ)) :
    F.visitVolume r t / (l ^ d * F.A.det) ≤ 2 * F.U ^ κ * (r / l) ^ g₀ := by
  have hl0 : 0 < l := by linarith
  have e1 : F.visitVolume r t / (l ^ d * F.A.det) = t / (F.U * l ^ 2) * (r / l) ^ (d - 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    rw [Level.visitVolume, Nat.add_sub_cancel, div_pow, pow_add, pow_add]
    field_simp
  have e2 : t / (F.U * l ^ 2) ≤ 2 * F.U ^ κ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e3 : (r / l) ^ (d - 2) ≤ (r / l) ^ g₀ := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hl0).2 hl)
      (by push_cast; linarith)
  rw [e1]; gcongr

/-- The remainder of DEC at the time of AC18f, for `a = g₀ / 2 - ε`. -/
theorem long_remainder_le {K U r l κ t g₀ ε M δ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hr : 1 ≤ r)
    (hl : r ≤ l) (hlM : l ≤ (2 * K * U) ^ M) (hε : 0 < ε) (ha : 0 ≤ g₀ / 2 - ε)
    (hεM : 2 * ε * M ≤ δ) (ht : U * l ^ 2 * U ^ κ ≤ t) :
    (U * r ^ 2 * U ^ κ / t) ^ (g₀ / 2 - ε) ≤ (2 * K) ^ δ * U ^ δ * (r / l) ^ g₀ := by
  have hU0 : 0 < U := by linarith
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l := by linarith
  have hK0 : 0 < 2 * K := by linarith
  have hB0 : 0 < 2 * K * U := by positivity
  have hB1 : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le (by linarith) hU
  have hq0 : 0 < r / l := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have e1 : U * r ^ 2 * U ^ κ / t ≤ (r / l) ^ (2 : ℝ) := by
    rw [div_le_iff₀ ht0, Real.rpow_two]
    calc U * r ^ 2 * U ^ κ = (r / l) ^ 2 * (U * l ^ 2 * U ^ κ) := by field_simp
      _ ≤ _ := by gcongr
  have e2 : ((r / l) ^ (2 : ℝ)) ^ (g₀ / 2 - ε) = (r / l) ^ g₀ * (l / r) ^ (2 * ε) := by
    rw [← Real.rpow_mul hq0.le, show 2 * (g₀ / 2 - ε) = g₀ + -(2 * ε) by ring, Real.rpow_add hq0,
      Real.rpow_neg hq0.le, ← Real.inv_rpow hq0.le, inv_div]
  have e3 : (l / r) ^ (2 * ε) ≤ (2 * K * U) ^ δ := by
    calc (l / r) ^ (2 * ε) ≤ ((2 * K * U) ^ M) ^ (2 * ε) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          exact (div_le_self hl0.le hr).trans hlM
      _ = (2 * K * U) ^ (2 * ε * M) := by rw [← Real.rpow_mul hB0.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB1 hεM
  calc _ ≤ ((r / l) ^ (2 : ℝ)) ^ (g₀ / 2 - ε) := Real.rpow_le_rpow (by positivity) e1 ha
    _ ≤ (r / l) ^ g₀ * (2 * K * U) ^ δ := by rw [e2]; gcongr
    _ = _ := by rw [Real.mul_rpow hK0.le hU0.le]; ring

/-- `(e e_t)^{1/2} ≤ (2K)^{C₀} e`. -/
theorem sqrt_energy_le {K x C₀ : ℝ} {y : ℝ≥0∞} (hK : 1 < K) (hx : 0 ≤ x)
    (hy : y ≤ ENNReal.ofReal ((2 * K) ^ C₀ * x)) :
    (ENNReal.ofReal x * y) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((2 * K) ^ max C₀ 0 * x) := by
  have hK2 : 1 ≤ 2 * K := by linarith
  have hc1 : (1 : ℝ) ≤ (2 * K) ^ max C₀ 0 := Real.one_le_rpow hK2 (le_max_right _ _)
  have hc2 : (2 * K) ^ C₀ ≤ (2 * K) ^ max C₀ 0 :=
    Real.rpow_le_rpow_of_exponent_le hK2 (le_max_left _ _)
  have h3 : ENNReal.ofReal x * y ≤ ENNReal.ofReal ((2 * K) ^ max C₀ 0 * x) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, sq]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hx hc1)) ?_
    exact hy.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul]; norm_num

/-- The loss of the range `T = (2KU)^M` with the exponent `δ / M`. -/
theorem timeBound_rpow {d n : ℕ} {S : Type*} {F : Level d n S} {K M δ : ℝ} (hK : 0 < K)
    (hU : 0 < F.U) (hM : 0 < M) :
    F.timeBound K M ^ (δ / M) = (2 * K) ^ δ * F.U ^ δ := by
  rw [Level.timeBound, ← Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) hU.le]
  congr 1; field_simp

/-- AC18f, first form: the cell samples at the length `l`. -/
theorem exists_long_sample (hLE : LevelEnvironment.Stmt) (hD : EllipsoidDecay.Stmt)
    (hUV : UnitTestVariance.Stmt) (hLF : LowerLevelFields.Stmt) (hSC : SampleComponents.Stmt)
    {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β e : ℝ} {m₀ : ℕ} {c E M : ℝ}
    (h : IsStandard d 𝔟 E₀ β e m₀ c E M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ l : ℝ, F.radius β e E K ≤ l → l ≤ (2 * K * F.U) ^ M →
    ∀ χ : Vec d → ℝ, IsKernel (m₀ + d + 2) χ → ∀ x : Vec d,
      sampleVariance V F F b u₁ u₂ l χ x ≤ ENNReal.ofReal C *
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ δ *
          (F.radius β e E K / l) ^ min ((d : ℝ) - 2) 2) := by
  have hβ := h.shape.half_lt
  have hM := h.one_le_range
  have hd := h.three_le
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- the exponents
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = min ((d : ℝ) - 2) 2 := ⟨_, rfl⟩
  have hg1 : 1 ≤ g₀ := hg₀ ▸ le_min (by linarith) (by norm_num)
  have hg2 : g₀ ≤ 2 := hg₀ ▸ min_le_right _ _
  have hg3 : g₀ ≤ (d : ℝ) - 2 := hg₀ ▸ min_le_left _ _
  have hM0 : 0 < M := by linarith
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε, 0 < ε ∧ ε ≤ g₀ / 4 ∧ 2 * ε * M ≤ δ / 2 := by
    refine ⟨min (δ / (4 * M)) (g₀ / 4), lt_min (by positivity) (by linarith), min_le_right _ _, ?_⟩
    have h : min (δ / (4 * M)) (g₀ / 4) ≤ δ / (4 * M) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have ha0 : 0 < g₀ / 2 - ε := by linarith
  have ha1 : g₀ / 2 - ε < min 1 (((d : ℝ) - 2) / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ κ ≤ δ / 2 :=
    ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hM'0 : 0 < 2 * M + 2 := by linarith
  have hstd : IsStandard d 𝔟 E₀ β e m₀ c E (2 * M + 2) :=
    { h with one_le_range := by linarith }
  -- the constants
  obtain ⟨s, hs⟩ := isMassLevel_of hLE d 𝔟 c (by omega) h.one_le_class
  obtain ⟨C₀, δ₁, cw, hδ₁, -, hD⟩ := hD d 𝔟 E₀ β e m₀ c E _ hstd s κ _ hκ0 (by linarith) ha0 ha1
  obtain ⟨C₁, hC₁, hUV⟩ := hUV d 𝔟 E₀ β e m₀ c E _ hstd s (δ / 2 / (2 * M + 2)) (by positivity)
  obtain ⟨C₂, hC₂, hLF⟩ := hLF d 𝔟 E₀ β e m₀ hd h.compare h.threshold h.shape h.two_le h.compact c E
    h.one_le_class h.radius s 0 0 (2 * M + 2) (δ / 2) le_rfl hM'0.le (by positivity) _ C₀ δ₁ cw ha0
    hδ₁
  obtain ⟨C₅, hC₅, hSV⟩ := sampleVariance_le hSC d (by omega)
  refine ⟨2 * C₅ + (C₁ + δ / 2 + 1 + max C₀ 0) + C₂, by positivity, ?_⟩
  intro n S _ _ V K hn hK hVe F hF b u₁ u₂ hb hmin l hl1 hl2 χ hχ x
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hK2 : 1 ≤ 2 * K := by linarith
  have hK0 : 0 < 2 * K := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le hK2 hU1
  obtain ⟨m, κ₀, hmass⟩ := hs n S V K hn hK hVe F hF
  have hr1 : 1 ≤ F.radius β e E K := (Real.one_le_rpow hU1 (by linarith)).trans
    (h.threshold.one_level β e c E h.shape h.one_le_class h.radius n S V K hn hK hVe F hF).1
  rw [← hg₀]
  obtain ⟨r, hr⟩ : ∃ r, r = F.radius β e E K := ⟨_, rfl⟩
  rw [← hr] at hr1 hl1 ⊢
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l := by linarith
  have hUκ : 1 ≤ F.U ^ κ := Real.one_le_rpow hU1 hκ0.le
  have hTs : 1 ≤ F.U * r ^ 2 := one_le_mul_of_one_le_of_one_le hU1 (one_le_pow₀ hr1)
  have hT₀1 : 1 ≤ F.U * r ^ 2 * F.U ^ κ := one_le_mul_of_one_le_of_one_le hTs hUκ
  have hdec := hD n S V K hn hK F m κ₀ hmass (F.U * r ^ 2 * F.U ^ κ) (by rw [hr])
    (by rw [← hr]; linarith)
  obtain ⟨j, ht1, ht2⟩ := exists_long_time (κ := κ) hU1 hr0 hl1
  have hrem := long_remainder_le hK hU1 hr1 hl1 hl2 hε0 ha0.le hε2 ht1
  obtain ⟨t, ht⟩ : ∃ t, t = dyadicTime (F.U * r ^ 2 * F.U ^ κ) j := ⟨_, rfl⟩
  rw [← ht] at ht1 ht2 hrem
  have htl : F.U * l ^ 2 ≤ t := (le_mul_of_one_le_right (by positivity) hUκ).trans ht1
  have htr : F.U * r ^ 2 ≤ t := le_trans (by gcongr) htl
  have ht0 : 0 < t := by linarith
  have htM := long_time_le hK hU1 (by linarith) hl0 hl2 ht2
  have hlM : l ≤ (2 * K * F.U) ^ (2 * M + 2) :=
    hl2.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith))
  have hvis := visitVolume_div_le (by omega) hU0 (Level.posDef_A hF).det_pos hr0 hl1 hg3 ht0 ht2
  have hχ0 : IsKernel 0 χ := ⟨hχ.contDiff, hχ.hasCompactSupport, hχ.support,
    fun k hk => hχ.deriv_le k (hk.trans (Nat.zero_le _))⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (r / l) ^ g₀ := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  rw [← hg] at hvis hrem ⊢
  have hR := hSV 𝔟 s c n S V K hn hK F F m κ₀ hmass hF b u₁ u₂ hb hmin l t χ x
    (ENNReal.ofReal ((2 * K) ^ (C₁ + δ / 2 + 1 + max C₀ 0) * F.U ^ δ * g))
    (ENNReal.ofReal ((2 * K) ^ (C₂ + δ / 2) * F.U ^ δ * g))
    hl0 hχ0 fun side b₁ hb₁ p u hu => ⟨?_, ?_⟩
  · refine hR.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₅,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : ∀ {y : ℝ}, y ≤ 2 * C₅ + (C₁ + δ / 2 + 1 + max C₀ 0) + C₂ →
        (2 * K) ^ y * F.U ^ δ * g ≤
          (2 * K) ^ (2 * C₅ + (C₁ + δ / 2 + 1 + max C₀ 0) + C₂) * F.U ^ δ * g := fun hy => by
      gcongr ?_ * _ * _
      exact Real.rpow_le_rpow_of_exponent_le hK2 hy
    have h1 := hm (y := C₁ + δ / 2 + 1 + max C₀ 0) (by linarith)
    have h2 := hm (y := C₂ + δ / 2) (by linarith [le_max_right C₀ 0])
    calc _ ≤ C₅ * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₅
      _ = 2 * C₅ * _ := by rw [← two_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_max_right C₀ 0]) (by positivity)
  · -- the variance at the time `t`
    have hset : IsUnitSetting 𝔟 s β e c E (2 * M + 2) K (m₀ + d + 2) V F m κ₀ t side χ b₁ :=
      ⟨hn, hK, hmass, by rw [← hr]; exact htr, htM, hχ, hb₁⟩
    have h1 := hUV n S V K F m κ₀ t side χ b₁ hset l (by rw [← hr]; exact hl1) hlM htl x p
    have hen := slopeEnergy_le_of_hasDecay hF hK hdec side p j
    rw [← ht] at hen
    rw [← hr] at h1
    have hsl : 0 ≤ F.slopeSq p := div_nonneg (vecNormSq_nonneg _) hU0.le
    rw [meanEnergy_eq_slopeSq hF m κ₀ side hu, ← ENNReal.ofReal_mul (by positivity),
      ← Level.unitTest_eq_testFlux]
    refine h1.trans ((mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hvis))
      (sqrt_energy_le hK hsl hen)).trans ?_)
    rw [lossFactor, timeBound_rpow (by linarith) hU0 hM'0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : F.U ^ (δ / 2) * F.U ^ κ ≤ F.U ^ δ := by
      rw [← Real.rpow_add hU0]
      exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
    calc _ = (2 * K) ^ C₁ * (2 * K) ^ (δ / 2) * 2 * (2 * K) ^ max C₀ 0 *
          (F.U ^ (δ / 2) * F.U ^ κ) * g * F.slopeSq p := by ring
      _ ≤ (2 * K) ^ C₁ * (2 * K) ^ (δ / 2) * (2 * K) * (2 * K) ^ max C₀ 0 *
          F.U ^ δ * g * F.slopeSq p := by gcongr; linarith
      _ = _ := by
          rw [Real.rpow_add hK0 (C₁ + δ / 2 + 1), Real.rpow_add hK0 (C₁ + δ / 2),
            Real.rpow_add hK0 C₁, Real.rpow_one]
  · -- the remainder
    have h2 := (hLF n S V K hn hK F F m κ₀ hmass hF rfl l χ x (by rw [← hr]; exact hl1) hlM hχ).2
      _ hT₀1 hdec
    have h3 := h2.1 (if side then -1 else 1) (by cases side <;> simp) b₁
      (by cases side <;> simpa [Level.sideForm] using hb₁) p u
      (by cases side
          · simpa [Level.sideEnv] using hu
          · have : ¬ ((-1 : ℝ) = 1) := by norm_num
            simpa [Level.sideEnv, this] using hu) j
      (by rw [neg_zero, Real.rpow_zero, one_mul, ← hr, ← ht]; exact htr)
      (by rw [← ht]; exact htM)
    rw [← ht] at h3
    have h4 : lossFactor K F.U C₂ (δ / 2) *
        ENNReal.ofReal ((F.U * r ^ 2 * F.U ^ κ / t) ^ (g₀ / 2 - ε)) ≤
        ENNReal.ofReal ((2 * K) ^ (C₂ + δ / 2) * F.U ^ δ * g) := by
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ (2 * K) ^ C₂ * F.U ^ (δ / 2) * ((2 * K) ^ (δ / 2) * F.U ^ (δ / 2) * g) := by gcongr
        _ = (2 * K) ^ C₂ * (2 * K) ^ (δ / 2) * (F.U ^ (δ / 2) * F.U ^ (δ / 2)) * g := by ring
        _ = _ := by rw [← Real.rpow_add hK0, ← Real.rpow_add hU0, add_halves]
    refine le_trans ?_ (mul_le_mul_left h4 _)
    cases side
    · simpa [Level.sideEnv] using h3
    · have : ¬ ((-1 : ℝ) = 1) := by norm_num
      simpa [Level.sideEnv, this] using h3

/-- AC18f, from AC18d(2), AC18e and C18. -/
theorem LongWaves_of (hLE : LevelEnvironment.Stmt) (hD : EllipsoidDecay.Stmt)
    (hUV : UnitTestVariance.Stmt) (hLF : LowerLevelFields.Stmt) (hLM : LowerLevelMeans.Stmt)
    (hSC : SampleComponents.Stmt) : LongWaves.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd hκ' hE₀ hsh hm₀ hcb ρ hρ c E M hc hE hM δ hδ
  have hβ := hsh.half_lt
  obtain ⟨C₁, hC₁, hS⟩ := exists_long_sample hLE hD hUV hLF hSC
    ⟨hd, hκ', hE₀, hsh, hm₀, hcb, hc, hE, hM⟩ hδ
  obtain ⟨C₃, hC₃, hLM⟩ := hLM d 𝔟 E₀ β e m₀ hd hκ' hE₀ hsh hm₀ hcb c E hc hE ρ hρ 0 M δ
    (by linarith) hδ
  refine ⟨2 * (C₃ * C₁) + C₁ + C₃ + 1, by positivity, ?_⟩
  intro n S _ _ V K hn hK hVe F hF b u₁ u₂ hb hmin l hl1 hl2 χ hχ x g
  have hU1 := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hK2 : 1 ≤ 2 * K := by linarith
  have hK0 : 0 < 2 * K := by linarith
  have hrU := (hE₀.one_level β e c E hsh hc hE n S V K hn hK hVe F hF).1
  have hR := hS n S V K hn hK hVe F hF b u₁ u₂ hb hmin l hl1 hl2 χ hχ x
  have key := (hLM n S V K hn hK hVe F F hF hF rfl b u₁ u₂ hb hmin l χ x hl1 hl2 hχ).2
  have hr0 : 0 < F.radius β e E K := (Real.rpow_pos_of_pos hU0 β).trans_le hrU
  have hl0 : 0 < l := by linarith
  have hg0 : 0 < g := by simp only [g]; positivity
  have hlast : F.U / l ^ 2 ≤ g := by
    have e1 : F.U ≤ F.radius β e E K ^ 2 := by
      calc F.U = F.U ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ F.U ^ (β * (2 : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hU1 (by push_cast; linarith)
        _ = (F.U ^ β) ^ 2 := by rw [Real.rpow_mul hU0.le, Real.rpow_natCast]
        _ ≤ _ := by gcongr
    calc F.U / l ^ 2 ≤ F.radius β e E K ^ 2 / l ^ 2 := by gcongr
      _ = (F.radius β e E K / l) ^ (2 : ℝ) := by rw [Real.rpow_two, div_pow]
      _ ≤ g := Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hl0).2 hl1)
          (min_le_right _ _)
  have hsum : ENNReal.ofReal C₃ * sampleVariance V F F b u₁ u₂ l χ x +
      lossFactor K F.U C₃ δ * ENNReal.ofReal (F.U / l ^ 2) ≤
      ENNReal.ofReal ((2 * K) ^ (2 * (C₃ * C₁) + C₁ + C₃ + 1) * F.U ^ δ * g) := by
    refine (add_le_add (mul_le_mul_right hR _) le_rfl).trans ?_
    change ENNReal.ofReal C₃ * (ENNReal.ofReal C₁ *
      ENNReal.ofReal ((2 * K) ^ C₁ * F.U ^ δ * g)) + _ ≤ _
    rw [lossFactor, ← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hC₃,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : ∀ {y z : ℝ}, y ≤ z → (2 * K) ^ y * (F.U ^ δ * g) ≤ (2 * K) ^ z * (F.U ^ δ * g) :=
      fun hy => mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK2 hy)
        (by positivity)
    have hCC : 0 ≤ C₃ * C₁ := by positivity
    have e1 : C₃ * (C₁ * ((2 * K) ^ C₁ * F.U ^ δ * g)) ≤
        (2 * K) ^ (2 * (C₃ * C₁) + C₁ + C₃) * (F.U ^ δ * g) := by
      calc _ = C₃ * C₁ * ((2 * K) ^ C₁ * (F.U ^ δ * g)) := by ring
        _ ≤ (2 * K) ^ (2 * (C₃ * C₁)) * ((2 * K) ^ C₁ * (F.U ^ δ * g)) := by
            gcongr; exact le_rpow_two_mul hK hCC
        _ = (2 * K) ^ (2 * (C₃ * C₁) + C₁) * (F.U ^ δ * g) := by rw [Real.rpow_add hK0]; ring
        _ ≤ _ := hm (by linarith)
    have e2 : (2 * K) ^ C₃ * F.U ^ δ * (F.U / l ^ 2) ≤
        (2 * K) ^ (2 * (C₃ * C₁) + C₁ + C₃) * (F.U ^ δ * g) := by
      calc _ ≤ (2 * K) ^ C₃ * F.U ^ δ * g := by gcongr
        _ = (2 * K) ^ C₃ * (F.U ^ δ * g) := by ring
        _ ≤ _ := hm (by linarith)
    calc _ ≤ 2 * ((2 * K) ^ (2 * (C₃ * C₁) + C₁ + C₃) * (F.U ^ δ * g)) := by linarith
      _ ≤ 2 * K * ((2 * K) ^ (2 * (C₃ * C₁) + C₁ + C₃) * (F.U ^ δ * g)) := by gcongr; linarith
      _ = _ := by rw [Real.rpow_add hK0 (2 * (C₃ * C₁) + C₁ + C₃), Real.rpow_one]; ring
  have key := key.trans hsum
  rw [lossFactor]
  constructor
  · have h1 := le_self_add.trans key
    have hUne : ENNReal.ofReal F.U ≠ 0 := (ENNReal.ofReal_pos.2 hU0).ne'
    rw [ENNReal.ofReal_inv_of_pos hU0, ← ENNReal.div_eq_inv_mul,
      ENNReal.div_le_iff hUne ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)] at h1
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine h1.trans (le_of_eq ?_)
    congr 1; ring
  · have h2 := le_add_self.trans key
    rw [div_self hU0.ne', ENNReal.ofReal_one, one_mul] at h2
    rwa [← ENNReal.ofReal_mul (by positivity)]

end HDHC
