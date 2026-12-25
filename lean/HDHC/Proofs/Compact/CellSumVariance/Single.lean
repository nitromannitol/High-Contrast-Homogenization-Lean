module

public import HDHC.Statements.Walk.FluxVariance
public import HDHC.Defs.Compact.Decay
public import HDHC.Proofs.Compact.CellSumVariance.Flux
public import HDHC.Proofs.Compact.StartSet
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.LossMoments.Weights

/-!
# The variance of sums of cell moments: one environment and one slope

Proof of `CellSumVariance.Stmt`, node C7g. For the voltage `v` of DEC the functional `𝓕(v)` is split
as `𝓕(u_t) - 𝓕(u_t - v)`. The first part is bounded by (6.6), with (6.5) from C6b; the second one by
the weighted decay.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.K7

/-- `Var (X - Y) ≤ 2 Var X + 2 𝔼 Y²`, with the second moment of `Y`. -/
theorem evariance_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {A B : ℝ} (hA : 0 ≤ A)
    (hXv : evariance X μ ≤ ENNReal.ofReal A) (hY2 : ∫ x, Y x ^ 2 ∂μ ≤ B) :
    evariance (fun x => X x - Y x) μ ≤ ENNReal.ofReal (2 * A + 2 * B) := by
  have hXY : MemLp (fun x => X x - Y x) 2 μ := hX.sub hY
  set c := ∫ x, X x ∂μ with hc
  have h1 : variance X μ ≤ A := by
    rw [← hX.ofReal_variance_eq] at hXv
    exact (ENNReal.ofReal_le_ofReal_iff hA).1 hXv
  have h2 : variance (fun x => X x - Y x) μ ≤ ∫ x, (X x - Y x - c) ^ 2 ∂μ := by
    have h3 := variance_le_expectation_sq (μ := μ) (X := fun x => X x - Y x - c)
      (hXY.aestronglyMeasurable.sub aestronglyMeasurable_const)
    rwa [variance_sub_const hXY.aestronglyMeasurable] at h3
  have hXc : MemLp (fun x => X x - c) 2 μ := hX.sub (memLp_const c)
  have hXi : Integrable (fun x => (X x - c) ^ 2) μ := hXc.integrable_sq
  have hYi : Integrable (fun x => Y x ^ 2) μ := hY.integrable_sq
  have h4 : ∫ x, (X x - Y x - c) ^ 2 ∂μ ≤ ∫ x, (2 * (X x - c) ^ 2 + 2 * Y x ^ 2) ∂μ := by
    refine integral_mono (hXY.sub (memLp_const c)).integrable_sq
      ((hXi.const_mul 2).add (hYi.const_mul 2)) fun x => ?_
    change (X x - Y x - c) ^ 2 ≤ 2 * (X x - c) ^ 2 + 2 * Y x ^ 2
    nlinarith [sq_nonneg (X x - c + Y x)]
  have h5 : ∫ x, (X x - c) ^ 2 ∂μ = variance X μ :=
    (variance_eq_integral hX.aestronglyMeasurable.aemeasurable).symm
  rw [integral_add (hXi.const_mul 2) (hYi.const_mul 2), integral_const_mul, integral_const_mul,
    h5] at h4
  rw [← hXY.ofReal_variance_eq]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The reversed walk and the walk itself: the massive voltage of the slope zero is zero. -/
theorem volt_zero_slope {d n : ℕ} {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (t : ℝ)
    (x : Sample d S) : E.volt 0 t x = 0 := by
  funext y
  have h : ∀ y : Contact d n, vecDot (0 : Vec d) y.point = 0 := fun y => by simp [vecDot]
  simp [WalkEnv.volt, KilledWalk.resolvent, KilledWalk.expect, h]

/-- The energy of one cell of a difference of two functions with stationary differences is
stationary. -/
theorem ae_cellE_shift {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S}
    {g : Sample d S → Contact d n → ℝ} (hg : HasStationaryDiff E.law g) (z : Fin d → ℤ)
    (hnet : ∀ᵐ x ∂E.law, IsNetwork (E.field x z)) :
    ∀ᵐ x ∂E.law, cellE (E.field x) z (g x) =
      cellE (E.field (shiftSample z x)) 0 (g (shiftSample z x)) := by
  filter_upwards [hg z, hnet] with x hx hn
  have hf : E.field (shiftSample z x) 0 = E.field x z := by
    simp [WalkEnv.field, shiftSample]
  have hglue : ∀ a : Terminal d n, shiftContact z (glue 0 a) = glue z a := by
    intro a
    obtain ⟨i, p, s⟩ := a
    cases p
    · simp only [shiftContact, glue, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      abel
    · simp [shiftContact, glue]
  unfold cellE
  rw [hf, hn.energy_eq, hn.energy_eq]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  have h := hx (glue 0 a) (glue 0 b)
  rw [hglue, hglue] at h
  simp only [cellVolt, h]

theorem measurable_cellVolt_mulVec {d n : ℕ} {S : Type*} [MeasurableSpace S]
    {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U)
    {g : Sample d S → Contact d n → ℝ} (hg : ∀ y, Measurable fun x => g x y) (z : Fin d → ℤ)
    (a : Terminal d n) :
    Measurable fun x => (E.field x z *ᵥ cellVolt (g x) z) a := by
  refine Finset.measurable_sum _ fun b _ => ?_
  exact ((hE.measurable_map a b).comp (measurable_pi_apply z)).mul (hg _)

theorem measurable_cellE {d n : ℕ} {S : Type*} [MeasurableSpace S]
    {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U)
    {g : Sample d S → Contact d n → ℝ} (hg : ∀ y, Measurable fun x => g x y) (z : Fin d → ℤ) :
    Measurable fun x => cellE (E.field x) z (g x) := by
  have h : (fun x => cellE (E.field x) z (g x)) =
      fun x => ∑ a, cellVolt (g x) z a * (E.field x z *ᵥ cellVolt (g x) z) a := by
    funext x
    exact pairing_eq_dotProduct _ _ _
  rw [h]
  exact Finset.measurable_sum _ fun a _ => (hg _).mul (measurable_cellVolt_mulVec hE hg z a)

theorem measurable_fluxTerm {d n : ℕ} {S : Type*} [MeasurableSpace S]
    {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U)
    {g : Sample d S → Contact d n → ℝ} (hg : ∀ y, Measurable fun x => g x y)
    (α γ : (Fin d → ℤ) → Vec d) (U' : ℝ) (z : Fin d → ℤ) :
    Measurable fun x => fluxTerm U' (E.field x) α γ (g x) z := by
  have h1 : Measurable fun x => ∑ a, (E.field x z *ᵥ cellVolt (g x) z) a *
      cellFlatVolt (α z) a :=
    Finset.measurable_sum _ fun a _ => (measurable_cellVolt_mulVec hE hg z a).mul_const _
  have h2 : Measurable fun x => ∑ a, flatCurrent (γ z) a * cellVolt (g x) z a :=
    Finset.measurable_sum _ fun a _ => (hg _).const_mul _
  exact h1.add (h2.const_mul _)

/-- The variance of `𝓕(v)` for the voltage `v` of DEC with slope `p`. -/
theorem exists_variance_single (hFlux : FluxVariance.Stmt) (d : ℕ) (s : WalkConst) (a C₀ : ℝ)
    (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (hd : 1 ≤ d) (ha : 0 < a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (E : WalkEnv d n S) (K U T₀ δ₁ : ℝ), 1 ≤ K → 1 ≤ U → 1 ≤ T₀ → E.IsEnvironment s K U →
      ∀ (p : Vec d) (v : Sample d S → Contact d n → ℝ), IsDecayVoltage E K U T₀ a C₀ δ₁ cw p v →
      E.meanEnergy v ≤ 1 →
      ∀ (r Θ q : ℝ) (y : Vec d) (ψ : (Fin d → ℤ) → ℝ) (α γ : (Fin d → ℤ) → Vec d)
        (Z : Finset (Fin d → ℤ)) (j : ℕ), 1 ≤ r → (∀ z ∉ Z, ψ z = 0) →
        (∀ z, ψ z ≠ 0 → eucDist (intVec z) y ≤ r) → (∃ z, ψ z ≠ 0) →
        ∑ z ∈ Z, |ψ z| ≤ Θ → ∑ z ∈ Z, ψ z ^ 2 ≤ q → (∀ z ∉ Z, α z = 0 ∧ γ z = 0) →
        (∀ z, vecNormSq (α z) ≤ ψ z ^ 2) → (∀ z, vecNormSq (γ z) ≤ ψ z ^ 2) →
        let t := dyadicTime T₀ j
        U ≤ t → r ^ 2 ≤ t →
        MemLp (fun x => Observation.fluxValue U (E.field x) α γ (v x)) 2 E.law ∧
          evariance (fun x => Observation.fluxValue U (E.field x) α γ (v x)) E.law ≤
            ENNReal.ofReal ((2 * K) ^ C * t ^ δ * (U * t * q + Θ ^ 2 * (T₀ / t) ^ a)) := by
  obtain ⟨cP, hcP, hterm⟩ := exists_sq_fluxTerm_le d hd s.c
  set Cc : ℝ := 18 * cP + 16 * d with hCc
  have hCc0 : 0 ≤ Cc := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  set prof : ℝ → ℝ → ℝ := fun q _ => Cc + max (s.cH (cP * q)) 0 with hprof
  obtain ⟨b', prof', hb', hpp, hss⟩ := StartSet.proof d s 3 prof hd (by norm_num)
  obtain ⟨cc, hflux⟩ := hFlux d s b' prof' hd δ hδ
  set a' : ℝ := a - min (δ / 2) (a / 2) with ha'
  have ha'0 : 0 < a' := by
    have := min_le_right (δ / 2) (a / 2)
    linarith
  have ha'a : a' < a := by
    have : 0 < min (δ / 2) (a / 2) := lt_min (by linarith) (by linarith)
    linarith
  have haa : a - a' ≤ δ / 2 := by
    have := min_le_left (δ / 2) (a / 2)
    linarith
  set cwv : ℝ := cw a' cP 0 (δ / 2) with hcwv
  set C1 : ℝ := max (cc + max C₀ 0) 0 with hC1
  set C2 : ℝ := 6 * cP + max cwv 0 with hC2
  set C : ℝ := max C1 C2 + 2 with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ C1 := le_max_right _ _
    linarith [le_max_left C1 C2]
  refine ⟨C, hC0, ?_⟩
  intro n S _ _ E K U T₀ δ₁ hK hU hT₀ hE p v hv hv1 r Θ q y ψ α γ Z j hr hψZ hψr hψne hΘ hq
    hZ hα hγ t hUt hrt
  have := hE.isProbabilityMeasure
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have ht : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  have htj : t = 2 ^ j * T₀ := rfl
  have hTt : T₀ ≤ t := by
    rw [htj]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have hΘ0 : 0 ≤ Θ := (Finset.sum_nonneg fun z _ => abs_nonneg (ψ z)).trans hΘ
  obtain ⟨z₀, hz₀⟩ := hψne
  have hz₀Z : z₀ ∈ Z := by
    by_contra h
    exact hz₀ (hψZ z₀ h)
  have hq0 : 0 < q :=
    lt_of_lt_of_le (by positivity) ((Finset.single_le_sum (f := fun z => ψ z ^ 2)
      (fun _ _ => sq_nonneg _) hz₀Z).trans hq)
  set F : Sample d S → ℝ := fun x => Observation.fluxValue U (E.field x) α γ (v x) with hF
  set g : Sample d S → Contact d n → ℝ := fun x y => E.volt p t x y - v x y with hg
  set Fu : Sample d S → ℝ := fun x => Observation.fluxValue U (E.field x) α γ (E.volt p t x)
    with hFu
  set Fg : Sample d S → ℝ := fun x => Observation.fluxValue U (E.field x) α γ (g x) with hFg
  have hFsub : F = fun x => Fu x - Fg x := by
    funext x
    have h : Fg x = Fu x - F x := by
      simp only [hFg, hFu, hF, hg]
      rw [fluxValue_eq_sum hZ, fluxValue_eq_sum hZ, fluxValue_eq_sum hZ,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => fluxTerm_sub _ _ _ _ _ _ _
    rw [h]; ring
  -- measurability
  obtain ⟨cA, cqA, haff⟩ := AffineEnvironment.proof d s hd
  obtain ⟨hcorr, -, hvoltd, -⟩ := haff n S E K U hK hU hE p t ht
  have hvm : ∀ y, Measurable fun x => v x y := hv.isSolution.measurable_volt
  have huvm : ∀ y, Measurable fun x => E.volt p t x y := fun y => by
    have h : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point := by
      funext x; simp [WalkEnv.corr]
    rw [h]; exact (hcorr y).add_const _
  have hgm : ∀ y, Measurable fun x => g x y := fun y => (huvm y).sub (hvm y)
  have hFm : ∀ w : Sample d S → Contact d n → ℝ, (∀ y, Measurable fun x => w x y) →
      Measurable fun x => Observation.fluxValue U (E.field x) α γ (w x) := by
    intro w hw
    have h : (fun x => Observation.fluxValue U (E.field x) α γ (w x)) =
        fun x => ∑ z ∈ Z, fluxTerm U (E.field x) α γ (w x) z := by
      funext x; exact fluxValue_eq_sum hZ _
    rw [h]
    exact Finset.measurable_sum _ fun z _ => measurable_fluxTerm hE hw α γ U z
  have hae : ∀ᵐ x ∂E.law, IsNetworkField U s.c E.rateBound (E.field x) (E.weights x) :=
    hE.isNetworkField
  -- the remainder
  set W : ℝ := (2 * K) ^ cwv * t ^ δ * (T₀ / t) ^ a with hW
  have hW0 : 0 ≤ W :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))
      (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _)
  have hgstat : HasStationaryDiff E.law g := by
    intro b
    filter_upwards [hvoltd b, hv.isSolution.volt_diff b] with x h1 h2 y y'
    have h3 := h1 y y'
    have h4 := h2 y y'
    simp only [hg]
    linear_combination h3 - h4
  have hcell : ∀ z, ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cP * cellE (E.field x) z (g x))
      ∂E.law ≤ ENNReal.ofReal W := by
    intro z
    set Φ : Sample d S → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (E.weights x 0 ^ cP * cellE (E.field x) 0 (g x)) with hΦ
    have hΦm : Measurable Φ :=
      (((WalkW7.measurable_weights hE 0).pow_const _).mul
        (measurable_cellE hE hgm 0)).ennreal_ofReal
    have h1 : ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cP * cellE (E.field x) z (g x)) ∂E.law =
        ∫⁻ x, Φ x ∂E.law := by
      rw [← (WalkW7.measurePreserving_shift hE z).lintegral_comp hΦm]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_cellE_shift hgstat z (hae.mono fun x hx => (hx.regular z).isNetwork)]
        with x hx
      have hwz : E.weights (shiftSample z x) 0 = E.weights x z := by
        simp [WalkEnv.weights, shiftSample]
      simp only [hΦ, hx, hwz]
    have h2 := (hv.weighted a' cP (δ / 2) 0 ha'0 ha'a hcP (by linarith)).1 j
    have h3 : ∫⁻ x, Φ x ∂E.law ≤ ∫⁻ x, E.nearWeight 0 x ^ cP *
        (ENNReal.ofReal
            (cellE (E.field x) 0 fun y => E.volt p (dyadicTime T₀ j) x y - v x y) +
          ENNReal.ofReal ((dyadicTime T₀ j)⁻¹ *
            faceSum 0 fun y => E.mass x y * E.corr p (dyadicTime T₀ j) x y ^ 2)) ∂E.law := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with x hx
      have hw1 : 1 ≤ E.weights x 0 := hx.one_le_H 0
      have hnw : ENNReal.ofReal (E.weights x 0) ≤ E.nearWeight 0 x :=
        Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z))
          (mem_latticeBox_iff.2 fun i => by simp)
      simp only [hΦ]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
        ← ENNReal.ofReal_rpow_of_pos (by linarith : 0 < E.weights x 0)]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hnw (by linarith)) le_self_add
    rw [h1]
    refine (h3.trans h2).trans ((mul_le_mul' le_rfl hv1).trans ?_)
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : U ^ (δ / 2) ≤ t ^ (δ / 2) :=
      Real.rpow_le_rpow (by linarith) hUt (by linarith)
    have h5 : (2 : ℝ) ^ (-(a' * j)) ≤ (T₀ / t) ^ a * t ^ (δ / 2) := by
      have hx : T₀ / t = ((2 : ℝ) ^ (j : ℝ))⁻¹ := by
        rw [htj, Real.rpow_natCast]
        field_simp
      have h6 : (2 : ℝ) ^ (-(a' * j)) = (T₀ / t) ^ a * (t / T₀) ^ (a - a') := by
        have h7 : t / T₀ = (2 : ℝ) ^ (j : ℝ) := by
          rw [htj, Real.rpow_natCast]
          field_simp
        rw [hx, h7, Real.inv_rpow (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
        congr 1; ring
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _)
      have h8 : t / T₀ ≤ t := div_le_self ht0.le hT₀
      exact (Real.rpow_le_rpow (div_nonneg ht0.le (by linarith)) h8 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le ht haa)
    have h9 : t ^ δ = t ^ (δ / 2) * t ^ (δ / 2) := by
      rw [← Real.rpow_add ht0, add_halves]
    have h10 := mul_le_mul (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h2K0.le cwv)) h5
      (Real.rpow_nonneg zero_le_two _)
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))
    refine h10.trans_eq ?_
    rw [hW, h9]; ring
  -- the second moment of the remainder
  set G : ℝ := 6 * cP * Θ ^ 2 * W with hG
  have hG0 : 0 ≤ G := by
    have : 0 ≤ cP := by linarith
    positivity
  have hFg2 : ∫⁻ x, ENNReal.ofReal (Fg x ^ 2) ∂E.law ≤ ENNReal.ofReal G := by
    have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (Fg x ^ 2) ≤ ENNReal.ofReal Θ *
        ∑ z ∈ Z, ENNReal.ofReal (6 * cP * |ψ z|) *
          ENNReal.ofReal (E.weights x z ^ cP * cellE (E.field x) z (g x)) := by
      filter_upwards [hae] with x hx
      have hw : ∀ z, 0 ≤ E.weights x z ^ cP := fun z =>
        Real.rpow_nonneg (zero_le_one.trans (hx.one_le_H z)) _
      have hE0 : ∀ z, 0 ≤ cellE (E.field x) z (g x) := fun z =>
        (hx.regular z).isNetwork.energy_nonneg _
      have hX : ∀ z, 0 ≤ 6 * cP * (E.weights x z ^ cP * cellE (E.field x) z (g x)) := fun z =>
        mul_nonneg (by linarith) (mul_nonneg (hw z) (hE0 z))
      have h2 : Fg x ^ 2 ≤ (∑ z ∈ Z, |ψ z|) *
          ∑ z ∈ Z, |ψ z| * (6 * cP * (E.weights x z ^ cP * cellE (E.field x) z (g x))) := by
        have h3 : Fg x = ∑ z ∈ Z, fluxTerm U (E.field x) α γ (g x) z := fluxValue_eq_sum hZ _
        rw [h3]
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Z (fun z _ => abs_nonneg _)
          (fun z _ => mul_nonneg (abs_nonneg _) (hX z)) fun z _ => ?_
        have h4 := (hterm n U (E.field x) (E.weights x) α γ z (ψ z) hU (hx.one_le_H z)
          (hx.regular z) (hα z) (hγ z)).2 (g x)
        refine h4.trans_eq ?_
        rw [← sq_abs (ψ z)]; ring
      have h5 : Fg x ^ 2 ≤ Θ * ∑ z ∈ Z,
          6 * cP * |ψ z| * (E.weights x z ^ cP * cellE (E.field x) z (g x)) := by
        refine h2.trans (mul_le_mul hΘ (le_of_eq ?_)
          (Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hX z)) hΘ0)
        exact Finset.sum_congr rfl fun z _ => by ring
      refine (ENNReal.ofReal_le_ofReal h5).trans_eq ?_
      have h6 : ∀ z, 0 ≤ 6 * cP * |ψ z| := fun z =>
        mul_nonneg (by linarith) (abs_nonneg _)
      rw [ENNReal.ofReal_mul hΘ0, ENNReal.ofReal_sum_of_nonneg fun z _ =>
        mul_nonneg (h6 z) (mul_nonneg (hw z) (hE0 z))]
      exact congrArg _ (Finset.sum_congr rfl fun z _ => ENNReal.ofReal_mul (h6 z))
    have hm : ∀ z, Measurable fun x =>
        ENNReal.ofReal (E.weights x z ^ cP * cellE (E.field x) z (g x)) := fun z =>
      (((WalkW7.measurable_weights hE z).pow_const _).mul
        (measurable_cellE hE hgm z)).ennreal_ofReal
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun z _ => (hm z).const_mul _]
    have h2 : ∑ z ∈ Z, ∫⁻ x, ENNReal.ofReal (6 * cP * |ψ z|) *
        ENNReal.ofReal (E.weights x z ^ cP * cellE (E.field x) z (g x)) ∂E.law ≤
        ENNReal.ofReal (6 * cP * Θ * W) := by
      have h3 : ∀ z ∈ Z, ∫⁻ x, ENNReal.ofReal (6 * cP * |ψ z|) *
          ENNReal.ofReal (E.weights x z ^ cP * cellE (E.field x) z (g x)) ∂E.law ≤
          ENNReal.ofReal (6 * cP * |ψ z| * W) := by
        intro z _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (mul_nonneg (by linarith) (abs_nonneg _))]
        exact mul_le_mul' le_rfl (hcell z)
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ =>
        mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) hW0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ (by linarith)) hW0
    refine (mul_le_mul' le_rfl h2).trans_eq ?_
    rw [← ENNReal.ofReal_mul hΘ0]
    congr 1; rw [hG]; ring
  have hFgL : MemLp Fg 2 E.law ∧ ∫ x, Fg x ^ 2 ∂E.law ≤ G := by
    have hm : Measurable Fg := hFm g hgm
    have hfin : ∫⁻ x, ENNReal.ofReal (Fg x ^ 2) ∂E.law < ⊤ :=
      hFg2.trans_lt ENNReal.ofReal_lt_top
    have hi : Integrable (fun x => Fg x ^ 2) E.law :=
      ⟨(hm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)).2 hfin⟩
    refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hG0 hFg2
  -- the massive part
  set V : ℝ := (2 * K) ^ C1 * t ^ δ * (U * t * q) with hV
  have hV0 : 0 ≤ V :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))
      (mul_nonneg (mul_nonneg (by linarith) ht0.le) hq0.le)
  have hFuL : MemLp Fu 2 E.law ∧ evariance Fu E.law ≤ ENNReal.ofReal V := by
    have hm : Measurable Fu := hFm _ huvm
    have key : evariance Fu E.law ≤ ENNReal.ofReal V → MemLp Fu 2 E.law ∧
        evariance Fu E.law ≤ ENNReal.ofReal V := fun h =>
      ⟨(evariance_lt_top_iff_memLp hm.aestronglyMeasurable).1
        (h.trans_lt ENNReal.ofReal_lt_top), h⟩
    refine key ?_
    by_cases hp : p = 0
    · have h0 : Fu = fun _ => 0 := by
        funext x
        simp only [hFu, hp, volt_zero_slope, fluxValue_eq_sum hZ]
        refine Finset.sum_eq_zero fun z _ => ?_
        have : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
        simp [fluxTerm, this]
      rw [h0, show (fun _ : Sample d S => (0 : ℝ)) = 0 from rfl, evariance_zero]
      exact zero_le
    have hp0 : 0 < vecNormSq p := by
      refine lt_of_le_of_ne (vecNormSq_nonneg' _) fun h => hp ?_
      funext i
      have h1 := Finset.single_le_sum (f := fun i => p i * p i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      have h2 : p i * p i ≤ 0 := h1.trans_eq h.symm
      exact mul_self_eq_zero.1 (le_antisymm h2 (mul_self_nonneg _))
    -- the box of the data
    set lo : Fin d → ℤ := fun i => ⌈y i - r⌉ with hlo
    set hi : Fin d → ℤ := fun i => ⌊y i + r⌋ with hhi
    have hnear : ∀ z, ψ z ≠ 0 → ∀ i, |(z i : ℝ) - y i| ≤ r := by
      intro z hz i
      have h1 := hψr z hz
      have h2 : |(intVec z - y) i| ≤ eucDist (intVec z) y := by
        rw [eucDist, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        rw [sq]
        exact Finset.single_le_sum (f := fun k => (intVec z - y) k * (intVec z - y) k)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
      exact h2.trans h1
    have hbox : ∀ z, ψ z ≠ 0 → z ∈ Set.Icc lo hi := by
      intro z hz
      refine ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
      · linarith [(abs_le.1 (hnear z hz i)).1]
      · linarith [(abs_le.1 (hnear z hz i)).2]
    have hψ0 : ∀ z, ψ z = 0 → α z = 0 ∧ γ z = 0 := by
      intro z hz
      have h : ∀ w : Vec d, vecNormSq w ≤ ψ z ^ 2 → w = 0 := by
        intro w hw
        rw [hz, zero_pow two_ne_zero] at hw
        funext i
        have h1 := Finset.single_le_sum (f := fun i => w i * w i)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
        have h2 : w i * w i ≤ 0 := h1.trans hw
        exact mul_self_eq_zero.1 (le_antisymm h2 (mul_self_nonneg _))
      exact ⟨h _ (hα z), h _ (hγ z)⟩
    set o : Observation d := Observation.flux α γ with ho
    have hsupp : o.SupportedIn (Set.Icc lo hi) := by
      intro z hz
      refine hψ0 z ?_
      by_contra h
      exact hz (hbox z h)
    have hrsq : r ≤ √t := Real.le_sqrt_of_sq_le hrt
    have hrt' : r ≤ t := by
      have h1 : r ≤ r ^ 2 := le_self_pow₀ hr two_ne_zero
      linarith
    have h8 : (8 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
      have h1 : (2 : ℝ) ^ (3 : ℝ) ≤ (2 * K) ^ (3 : ℝ) :=
        Real.rpow_le_rpow zero_le_two h2K (by norm_num)
      refine le_trans (le_of_eq ?_) h1
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hside : ∀ i, (hi i : ℝ) - lo i + 1 ≤ 3 * t := by
      intro i
      have h1 := Int.floor_le (y i + r)
      have h2 := Int.le_ceil (y i - r)
      simp only [hlo, hhi]
      linarith
    -- the profile
    have hprofile : HasLossProfile prof K t (E.totalCost U t o) (ENNReal.ofReal q) E.law := by
      intro m δ' hm hδ'
      have hm0 : 0 < m := by linarith
      set Y : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
        ENNReal.ofReal (E.weights x z) ^ cP with hY
      have hYm : ∀ z, Measurable (Y z) := fun z =>
        ((WalkW7.measurable_weights hE z).ennreal_ofReal).pow_const _
      set M : ℝ := max (s.cH (cP * m)) 0 with hM
      have hMbound : ∀ z, lqNorm m (Y z) E.law ≤ ENNReal.ofReal ((2 * K) ^ M) := by
        intro z
        have hcm : 1 ≤ cP * m := one_le_mul_of_one_le_of_one_le hcP hm
        have h1 := WalkW7.lintegral_weights_rpow_le hE z hcm
        have h2 : ∫⁻ x, Y z x ^ m ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ M) := by
          have h3 : ∀ x, Y z x ^ m = ENNReal.ofReal (E.weights x z) ^ (cP * m) := fun x => by
            rw [ENNReal.rpow_mul]
          rw [lintegral_congr h3]
          exact h1.trans (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)))
        unfold lqNorm
        refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans ?_
        have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ M) :=
          ENNReal.one_le_ofReal.2 (Real.one_le_rpow h2K1 (le_max_right _ _))
        refine (ENNReal.rpow_le_rpow_of_exponent_le h4 ?_).trans_eq (ENNReal.rpow_one _)
        rw [div_le_one hm0]; exact hm
      have hbound : ∀ᵐ x ∂E.law, E.totalCost U t o x ≤
          ENNReal.ofReal Cc * ∑ z ∈ Z, ENNReal.ofReal (ψ z ^ 2) * Y z x := by
        filter_upwards [hae, hE.isSpeedMass] with x hx hsm
        have hprice : ∀ z, unitPrice U (E.field x z) (cellFlatVolt (α z)) (flatCurrent (γ z)) ≤
            3 * cP * E.weights x z ^ cP * ψ z ^ 2 := fun z =>
          (hterm n U (E.field x) (E.weights x) α γ z (ψ z) hU (hx.one_le_H z)
            (hx.regular z) (hα z) (hγ z)).1
        have h1 := totalCost_le (t := t) hd ht hx hsm hZ hprice
        have h2 := tsum_dataCost_le (t := t) hU α γ ψ hα hγ
        have h3 : ∑' z, ENNReal.ofReal (ψ z ^ 2) = ∑ z ∈ Z, ENNReal.ofReal (ψ z ^ 2) :=
          tsum_eq_sum fun z hz => by rw [hψZ z hz, zero_pow two_ne_zero, ENNReal.ofReal_zero]
        have h4 : ∀ z, (1 : ℝ≥0∞) ≤ Y z x := fun z =>
          ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 (hx.one_le_H z)) (by linarith)
        have h5 : ∑ z ∈ Z, ENNReal.ofReal (ψ z ^ 2) ≤
            ∑ z ∈ Z, ENNReal.ofReal (ψ z ^ 2) * Y z x :=
          Finset.sum_le_sum fun z _ => le_mul_of_one_le_right' (h4 z)
        have h6 : ∀ z, ENNReal.ofReal (3 * cP * E.weights x z ^ cP * ψ z ^ 2) =
            ENNReal.ofReal (3 * cP) * (ENNReal.ofReal (ψ z ^ 2) * Y z x) := by
          intro z
          have hw1 : 1 ≤ E.weights x z := hx.one_le_H z
          have hw0 : 0 ≤ E.weights x z ^ cP := Real.rpow_nonneg (by linarith) _
          rw [hY]
          simp only
          rw [ENNReal.ofReal_rpow_of_pos (by linarith : 0 < E.weights x z),
            ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (by linarith : 0 ≤ 3 * cP)]
          congr 1; ring
        rw [Finset.sum_congr rfl fun z _ => h6 z, ← Finset.mul_sum, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)] at h1
        refine h1.trans ((add_le_add le_rfl (h2.trans (mul_le_mul' le_rfl
          (h3.le.trans h5)))).trans_eq ?_)
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by positivity), hCc]
        congr 2; ring
      refine (CompactK2.lqNorm_mono_ae hm0.le hbound).trans ?_
      rw [CompactK2.lqNorm_const_mul hm0 ENNReal.ofReal_ne_top]
      have h1 : lqNorm m (fun x => ∑ z ∈ Z, ENNReal.ofReal (ψ z ^ 2) * Y z x) E.law ≤
          ENNReal.ofReal ((2 * K) ^ M) * ENNReal.ofReal q := by
        refine (CompactK2.lqNorm_sum_le hm Z fun z _ =>
          ((hYm z).const_mul _).aemeasurable).trans ?_
        have h2 : ∀ z ∈ Z, lqNorm m (fun x => ENNReal.ofReal (ψ z ^ 2) * Y z x) E.law ≤
            ENNReal.ofReal (ψ z ^ 2) * ENNReal.ofReal ((2 * K) ^ M) := fun z _ => by
          rw [CompactK2.lqNorm_const_mul hm0 ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (hMbound z)
        refine (Finset.sum_le_sum h2).trans ?_
        rw [← Finset.sum_mul, mul_comm,
          ← ENNReal.ofReal_sum_of_nonneg fun z _ => sq_nonneg _]
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hq)
      refine (mul_le_mul' le_rfl h1).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_mul hCc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Cc ≤ (2 * K) ^ Cc := const_le_rpow hCc0 hK
      refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h2K0.le _)).trans ?_
      rw [← Real.rpow_add h2K0]
      exact le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _) (Real.one_le_rpow ht hδ'.le)
    have hset : IsVarianceSetting E K U 3 t q prof o lo hi :=
      { level_le := hUt
        pos := hq0
        side := fun i => (hside i).trans
          (mul_le_mul_of_nonneg_right (le_trans (by norm_num) h8) ht0.le)
        supported := hsupp
        profile := hprofile }
    have hball : ∀ z, α z ≠ 0 ∨ γ z ≠ 0 → ‖intVec z - intVec z₀‖ ≤ (2 * K) ^ (3 : ℝ) * √t := by
      intro z hz
      have hψz : ψ z ≠ 0 := fun h => by
        obtain ⟨h1, h2⟩ := hψ0 z h
        rcases hz with hz | hz
        exacts [hz h1, hz h2]
      have h1 : ‖intVec z - intVec z₀‖ ≤ 2 * r := by
        refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
        have h2 := abs_sub_le ((intVec z) i) (y i) ((intVec z₀) i)
        have h3 := hnear z hψz i
        have h4 := hnear z₀ hz₀ i
        rw [abs_sub_comm] at h4
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact h2.trans ((add_le_add h3 h4).trans_eq (by ring))
      refine h1.trans ?_
      exact mul_le_mul (le_trans (by norm_num) h8) hrsq (by linarith)
        (Real.rpow_nonneg h2K0.le _)
    have hstart := hss n S E K U hK hU hE p (intVec z₀) t q α γ lo hi hset hball
    have hb'8 : (8 : ℝ) ≤ (2 * K) ^ b' :=
      h8.trans (Real.rpow_le_rpow_of_exponent_le h2K1 hb')
    have hset' : IsVarianceSetting E K U b' t q prof' o lo hi :=
      { level_le := hUt
        pos := hq0
        side := fun i => (hside i).trans
          (mul_le_mul_of_nonneg_right (le_trans (by norm_num) hb'8) ht0.le)
        supported := hsupp
        profile := fun m δ' hm hδ' => (hprofile m δ' hm hδ').trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le h2K1 (hpp m δ'))
            (Real.rpow_nonneg ht0.le _))) le_rfl) }
    have hbox₀ := hbox z₀ hz₀
    have hres := hflux n S E K U hK hU hE p (intVec z₀) t q √(vecNormSq p) α γ lo hi hset'
      (fun i => by
        have h1 : (lo i : ℝ) ≤ z₀ i := by exact_mod_cast hbox₀.1 i
        have h2 : (z₀ i : ℝ) ≤ hi i := by exact_mod_cast hbox₀.2 i
        change (lo i : ℝ) - 1 / 2 ≤ (z₀ i : ℝ) ∧ (z₀ i : ℝ) ≤ hi i + 1 / 2
        constructor <;> linarith)
      (Real.sqrt_pos.2 hp0)
      (by
        have h1 : (2 * K) ^ (-b') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2K1 (by linarith)
        have h2 : (1 : ℝ) ≤ √U := Real.one_le_sqrt.2 hU
        rw [div_le_iff₀ (by linarith)]
        refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans ?_
        rw [one_mul]
        exact le_mul_of_one_le_right (Real.sqrt_nonneg _) h2)
      (fun i => by
        have h1 : t ≤ t ^ 3 := le_self_pow₀ ht (by norm_num)
        have h2 := mul_le_mul hb'8 h1 ht0.le (Real.rpow_nonneg h2K0.le _)
        linarith [hside i])
      hstart
    change evariance Fu E.law ≤ _ at hres
    refine hres.trans ?_
    -- the numbers `L_p` and `e_t`
    set C₁' : ℝ := max C₀ 0 with hC₁'
    have hC₁0 : 0 ≤ C₁' := le_max_right _ _
    have hC₀1 : (2 * K) ^ C₀ ≤ (2 * K) ^ C₁' :=
      Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)
    have hsl : E.slopeEnergy p t ≤ ENNReal.ofReal ((2 * K) ^ C₁') := by
      refine (hv.energy_le j).trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hC₀1) hv1).trans ?_)
      rw [mul_one]
    have hpU : vecNormSq p ≤ (2 * K) ^ C₁' * U := by
      have h1 := hv.slope_le.trans (mul_le_mul' le_rfl hv1)
      rw [mul_one] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (by linarith))).1 h1
      exact h2.trans (mul_le_mul_of_nonneg_right hC₀1 (by linarith))
    have hUe : (ENNReal.ofReal U * E.slopeEnergy p t) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal √((2 * K) ^ C₁' * U) := by
      have h1 : ENNReal.ofReal U * E.slopeEnergy p t ≤
          ENNReal.ofReal ((2 * K) ^ C₁' * U) := by
        refine (mul_le_mul' le_rfl hsl).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ U), mul_comm]
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (by linarith)) (by norm_num),
        Real.sqrt_eq_rpow]
    have hLp : √(vecNormSq p) ≤ √((2 * K) ^ C₁' * U) := Real.sqrt_le_sqrt hpU
    set Q : ℝ := (2 * K) ^ C₁' * U with hQ
    have hQ0 : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg h2K0.le _) (by linarith)
    have htq : 0 ≤ t * q := mul_nonneg ht0.le hq0.le
    refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hLp htq))) hUe).trans ?_
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg ht0.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg ht0.le _)) (mul_nonneg htq (Real.sqrt_nonneg _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * K) ^ cc * t ^ δ * (t * q * √Q) * √Q =
        (2 * K) ^ cc * (2 * K) ^ C₁' * t ^ δ * (U * t * q) := by
      have h2 : √Q * √Q = Q := Real.mul_self_sqrt hQ0
      linear_combination ((2 * K) ^ cc * t ^ δ * (t * q)) * h2
    rw [h1, ← Real.rpow_add h2K0, hV]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)) (Real.rpow_nonneg ht0.le _))
      (mul_nonneg (mul_nonneg (by linarith) ht0.le) hq0.le)
  -- the sum
  refine ⟨by rw [hFsub]; exact hFuL.1.sub hFgL.1, ?_⟩
  rw [hFsub]
  refine (evariance_sub_le hFuL.1 hFgL.1 hV0 hFuL.2 hFgL.2).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set P1 : ℝ := t ^ δ * (U * t * q) with hP1
  set P2 : ℝ := t ^ δ * (Θ ^ 2 * (T₀ / t) ^ a) with hP2
  have hP10 : 0 ≤ P1 := mul_nonneg (Real.rpow_nonneg ht0.le _)
    (mul_nonneg (mul_nonneg (by linarith) ht0.le) hq0.le)
  have hP20 : 0 ≤ P2 := mul_nonneg (Real.rpow_nonneg ht0.le _)
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _))
  have h4 : ∀ e : ℝ, e ≤ max C1 C2 → 4 * (2 * K) ^ e ≤ (2 * K) ^ C := by
    intro e he
    have h1 : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    rw [hC, Real.rpow_add h2K0, mul_comm ((2 * K) ^ max C1 C2)]
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le h2K1 he) (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg h2K0.le _)
  have hVb : 2 * V ≤ (2 * K) ^ C * P1 := by
    have h1 := mul_le_mul_of_nonneg_right (h4 C1 (le_max_left _ _)) hP10
    have h2 : V = (2 * K) ^ C1 * P1 := by rw [hV, hP1]; ring
    have h3 : 0 ≤ (2 * K) ^ C1 * P1 := mul_nonneg (Real.rpow_nonneg h2K0.le _) hP10
    rw [h2]; linarith
  have hGb : 2 * G ≤ (2 * K) ^ C * P2 := by
    have h1 : G = 6 * cP * (2 * K) ^ cwv * P2 := by rw [hG, hW, hP2]; ring
    have h2 : 6 * cP * (2 * K) ^ cwv ≤ (2 * K) ^ C2 := by
      have h3 : 6 * cP ≤ (2 * K) ^ (6 * cP) := const_le_rpow (by linarith) hK
      rw [hC2, Real.rpow_add h2K0]
      exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _))
        (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _)
    have h5 := mul_le_mul_of_nonneg_right h2 hP20
    have h6 := mul_le_mul_of_nonneg_right (h4 C2 (le_max_right _ _)) hP20
    have h7 : 0 ≤ (2 * K) ^ C2 * P2 := mul_nonneg (Real.rpow_nonneg h2K0.le _) hP20
    rw [h1]; linarith
  have h5 : (2 * K) ^ C * t ^ δ * (U * t * q + Θ ^ 2 * (T₀ / t) ^ a) =
      (2 * K) ^ C * P1 + (2 * K) ^ C * P2 := by rw [hP1, hP2]; ring
  rw [h5]
  exact add_le_add hVb hGb

end HDHC.K7
