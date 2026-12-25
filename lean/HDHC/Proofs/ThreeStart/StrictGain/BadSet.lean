module

public import HDHC.Proofs.ThreeStart.StrictGain.Average

/-!
# The unlikely event of a bad cube

Step 6, off the good event, of the proof of `StrictGain.Stmt` (section 4 and finding R3): Hölder's
inequality with the exponent `1 + δ₁ / 2`, where `1 + δ₁` is the higher moment of the energy of the
solution.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.StrictGain

variable {n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst} {K U : ℝ}

/-- The norm of a product of a power of the weight and an energy. -/
theorem weight_energy_lq_le (hE : E.IsEnvironment s K U) {w w' : Sample 3 S → Contact 3 n → ℝ}
    (hw : ∀ y, Measurable fun x => w x y) (hw' : ∀ y, Measurable fun x => w' x y)
    {c₁ p₀ q r₁ : ℝ} (hc₁ : 1 ≤ c₁) (hp₀ : 0 < p₀) (hpq : p₀ < q) (hq : 1 ≤ q)
    (hr₁ : 1 ≤ r₁) (hpqr : 1 / p₀ = 1 / q + 1 / r₁) (hK : 1 ≤ 2 * K) {B r : ℝ} (hB : 2 ≤ B)
    (hKB : 2 * K ≤ B) {V : Sample 3 S → Contact 3 n → ℝ} (hV : ∀ y, Measurable fun x => V x y)
    (hVle : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (V x)) ≤
      2 * ENNReal.ofReal (cellE (E.field x) 0 (w x)) +
        2 * ENNReal.ofReal (cellE (E.field x) 0 (w' x)))
    {M : ℝ≥0∞}
    (h1 : lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (w x))) E.law ≤ M)
    (h2 : lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (w' x))) E.law ≤ M) :
    lqNorm p₀ (fun x => ENNReal.ofReal (E.weights x 0) ^ c₁ *
        ENNReal.ofReal (cellE (E.field x) 0 (V x))) E.law ≤
      4 * M * mon B r |s.cH (c₁ * r₁)| 0 := by
  have hmeas : ∀ {v : Sample 3 S → Contact 3 n → ℝ}, (∀ y, Measurable fun x => v x y) →
      Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x)) := fun hv =>
    ((measurable_energy_map hE).comp (measurable_cellPair hv 0)).ennreal_ofReal
  have hg : Measurable fun x : Sample 3 S => ENNReal.ofReal (E.weights x 0) ^ c₁ :=
    (hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const c₁
  have h3 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp₀ hpq hpqr E.law
    (f := fun x => ENNReal.ofReal (cellE (E.field x) 0 (V x)))
    (g := fun x => ENNReal.ofReal (E.weights x 0) ^ c₁) (hmeas hV).aemeasurable hg.aemeasurable
  have h4 : lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (V x))) E.law ≤ 4 * M := by
    have h5 : lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (V x))) E.law ≤
        (∫⁻ x, ((fun x => 2 * ENNReal.ofReal (cellE (E.field x) 0 (w x))) +
          fun x => 2 * ENNReal.ofReal (cellE (E.field x) 0 (w' x))) x ^ q ∂E.law) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (hVle.mono fun x hx =>
        ENNReal.rpow_le_rpow hx (by linarith))) (by positivity)
    have h6 : ∀ {v : Sample 3 S → Contact 3 n → ℝ}, (∀ y, Measurable fun x => v x y) →
        lqNorm q (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law ≤ M →
        (∫⁻ x, (2 * ENNReal.ofReal (cellE (E.field x) 0 (v x))) ^ q ∂E.law) ^ (1 / q) ≤
          2 * M := by
      intro v hv h
      have hq0 : 0 ≤ q := by linarith
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0]
      rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.mul_rpow_of_nonneg _ _
        (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
      exact mul_le_mul_right h 2
    refine h5.trans ((ENNReal.lintegral_Lp_add_le ((hmeas hw).const_mul 2).aemeasurable
      ((hmeas hw').const_mul 2).aemeasurable hq).trans ?_)
    exact (add_le_add (h6 hw h1) (h6 hw' h2)).trans_eq (by ring)
  have h7 : (∫⁻ x, (ENNReal.ofReal (E.weights x 0) ^ c₁) ^ r₁ ∂E.law) ^ (1 / r₁) ≤
      mon B r |s.cH (c₁ * r₁)| 0 := by
    have h8 : (1 : ℝ) ≤ c₁ * r₁ := one_le_mul_of_one_le_of_one_le hc₁ hr₁
    simp only [← ENNReal.rpow_mul]
    have h9 : ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ (c₁ * r₁) ∂E.law ≤
        mon B r |s.cH (c₁ * r₁)| 0 := by
      refine (weights_moment hE 0 h8).trans (ofReal_le_mon ?_)
      rw [Real.rpow_zero, mul_one]
      exact rpow_le_base_rpow hK hKB
    refine (ENNReal.rpow_le_rpow h9 (by positivity)).trans ?_
    have h10 : 1 ≤ mon B r |s.cH (c₁ * r₁)| 0 := by
      rw [mon, Real.rpow_zero, mul_one]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (abs_nonneg _))
    exact (ENNReal.rpow_le_rpow_of_exponent_le h10
      ((div_le_one (by linarith)).2 hr₁)).trans_eq (ENNReal.rpow_one _)
  have h11 : lqNorm p₀ (fun x => ENNReal.ofReal (E.weights x 0) ^ c₁ *
      ENNReal.ofReal (cellE (E.field x) 0 (V x))) E.law =
      (∫⁻ x, ((fun x => ENNReal.ofReal (cellE (E.field x) 0 (V x))) *
        fun x => ENNReal.ofReal (E.weights x 0) ^ c₁) x ^ p₀ ∂E.law) ^ (1 / p₀) := by
    simp only [lqNorm, Pi.mul_apply, mul_comm]
  rw [h11]
  exact h3.trans (mul_le_mul' h4 h7)

/-- The norm of the average over a cube. -/
theorem avgFlux_lq_le (hE : E.IsEnvironment s K U) (D₀ : Mat 3)
    {V : Sample 3 S → Contact 3 n → ℝ} (hV : ∀ y, Measurable fun x => V x y)
    (hVd : HasStationaryDiff E.law V) {c₁ p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    (Q : Finset (Fin 3 → ℤ)) (hQ : Q.Nonempty) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpt : ∀ᵐ x ∂E.law, ∀ z, ENNReal.ofReal (vecNormSq
      (fluxDefect U D₀ (E.field x z) (cellVolt (V x) z))) ≤
        C * (ENNReal.ofReal (E.weights x z) ^ c₁ *
          ENNReal.ofReal (cellE (E.field x) z (V x)))) :
    lqNorm p₀ (fun x => ENNReal.ofReal (vecNormSq (avgFlux E U D₀ V Q x))) E.law ≤
      C * lqNorm p₀ (fun x => ENNReal.ofReal (E.weights x 0) ^ c₁ *
        ENNReal.ofReal (cellE (E.field x) 0 (V x))) E.law := by
  set Ψ : (Fin 3 → ℤ) → Sample 3 S → ℝ≥0∞ := fun z x =>
    ENNReal.ofReal (E.weights x z) ^ c₁ * ENNReal.ofReal (cellE (E.field x) z (V x)) with hΨ
  have hp0 : 0 ≤ p₀ := by linarith
  have hΨm : ∀ z, Measurable (Ψ z) := fun z =>
    ((hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal.pow_const c₁).mul
      ((measurable_energy_map hE).comp (measurable_cellPair hV z)).ennreal_ofReal
  have hshift : ∀ z, ∫⁻ x, Ψ z x ^ p₀ ∂E.law = ∫⁻ x, Ψ 0 x ^ p₀ ∂E.law := by
    intro z
    refine lintegral_cell hE hV hVd
      (fun y v => (ENNReal.ofReal (E.weight y) ^ c₁ * ENNReal.ofReal (energy (E.map y) v)) ^ p₀)
      ?_ (fun y v v' c hn hv => ?_) z
    · exact (((hE.measurable_weight.comp measurable_fst).ennreal_ofReal.pow_const c₁).mul
        (measurable_energy_map hE).ennreal_ofReal).pow_const p₀
    · rw [energy_add_const hn hv]
  have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (vecNormSq (avgFlux E U D₀ V Q x)) ^ p₀ ≤
      C ^ p₀ * ((Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q, Ψ z x ^ p₀) := by
    refine hpt.mono fun x hx => ?_
    have h2 : ENNReal.ofReal (vecNormSq (avgFlux E U D₀ V Q x)) ≤
        C * ((Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q, Ψ z x) := by
      refine (ENNReal.ofReal_le_ofReal (vecNormSq_average_le Q hQ _)).trans ?_
      rw [ofReal_average Q hQ fun _ _ => vecNormSq_nonneg _, mul_left_comm C, Finset.mul_sum Q _ C]
      exact mul_le_mul_right (Finset.sum_le_sum fun z _ => hx z) _
    refine (ENNReal.rpow_le_rpow h2 hp0).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    exact mul_le_mul_right (rpow_average_le Q hQ _ hp₀) _
  have h3 : ∫⁻ x, ENNReal.ofReal (vecNormSq (avgFlux E U D₀ V Q x)) ^ p₀ ∂E.law ≤
      C ^ p₀ * ∫⁻ x, Ψ 0 x ^ p₀ ∂E.law := by
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 hC),
      lintegral_average Q hQ (f := fun z x => Ψ z x ^ p₀) fun z => (hΨm z).pow_const p₀]
    exact mul_le_mul_right (average_le Q hQ fun z _ => (hshift z).le) _
  refine (ENNReal.rpow_le_rpow h3 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel (by linarith), ENNReal.rpow_one]
  rfl

/-- Hölder's inequality for a small event. -/
theorem setLIntegral_le_lq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {N : Set Ω} (hN : MeasurableSet N) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x in N, X x ∂μ ≤ lqNorm p X μ * μ N ^ (1 - 1 / p) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hX.aemeasurable
    (g := N.indicator 1) ((measurable_const.indicator hN).aemeasurable)
  have h1 : ∫⁻ x, (X * N.indicator (1 : Ω → ℝ≥0∞)) x ∂μ = ∫⁻ x in N, X x ∂μ := by
    rw [← lintegral_indicator hN]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ N <;> simp [hx]
  have h2 : ∫⁻ x, (N.indicator 1 : Ω → ℝ≥0∞) x ^ (p / (p - 1)) ∂μ = μ N := by
    rw [← lintegral_indicator_one hN]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ N <;> simp [hx, hq0]
  have h3 : 1 / (p / (p - 1)) = 1 - 1 / p := by
    have : p - 1 ≠ 0 := by linarith
    have : p ≠ 0 := by linarith
    field_simp
  rw [h1, h2, h3] at h
  exact h

end HDHC.StrictGain
