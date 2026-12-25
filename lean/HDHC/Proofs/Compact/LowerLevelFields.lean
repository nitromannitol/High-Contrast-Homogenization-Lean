module

public import HDHC.Proofs.Compact.LowerLevelFields.FiniteTime
public import HDHC.Proofs.Compact.LowerLevelFields.Remainder
public import HDHC.Statements.Compact.LowerLevelFields

/-!
# `LowerLevelFields.Stmt`: observations at a lower level

The other targets used as hypotheses: `LowerLevelLoads`, `EllipsoidStartSet`, `FluxVariance` and
`LevelDecay`; the last one only for the matrices of the lower level.

The third part is the sum of the first two: `u_± = (u_±)_t + (u_± - (u_±)_t)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

namespace CompactK12

variable {d n : ℕ}

theorem fluxValue_add {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {a c : (Fin d → ℤ) → Vec d}
    {Z : Finset (Fin d → ℤ)} (hZ : ∀ z ∉ Z, a z = 0 ∧ c z = 0) (v w : Contact d n → ℝ) :
    Observation.fluxValue U A a c (v + w) =
      Observation.fluxValue U A a c v + Observation.fluxValue U A a c w := by
  have h : ∀ u : Contact d n → ℝ, Observation.fluxValue U A a c u =
      ∑ z ∈ Z, ((A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt u z)) := by
    intro u
    refine tsum_eq_sum fun z hz => ?_
    have e1 : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
      funext x; simp [cellFlatVolt, vecDot]
    have e2 : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
      funext x; simp [flatCurrent, vecDot]
    rw [(hZ z hz).1, (hZ z hz).2, e1, e2, dotProduct_zero, zero_dotProduct, mul_zero, add_zero]
  rw [h, h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : cellVolt (v + w) z = cellVolt v z + cellVolt w z := rfl
  rw [e, mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- The variance of `X + Y` by the variance of `X` and the second moment of `Y`. -/
theorem evariance_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F X : Ω → ℝ} (hF : MemLp F 2 μ) (hX : Measurable X) :
    evariance F μ ≤ 2 * evariance X μ + 2 * ∫⁻ x, ENNReal.ofReal ((F x - X x) ^ 2) ∂μ := by
  set a : ℝ := ∫ x, X x ∂μ with ha
  have h1 : evariance F μ ≤ ∫⁻ x, ENNReal.ofReal ((F x - a) ^ 2) ∂μ := by
    have hm : MemLp (fun x => F x - a) 2 μ := hF.sub (memLp_const a)
    rw [← hF.ofReal_variance_eq, ← variance_sub_const hF.aestronglyMeasurable a]
    refine (ENNReal.ofReal_le_ofReal
      (variance_le_expectation_sq hm.aestronglyMeasurable)).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (F x - a))
  refine h1.trans ?_
  rw [evariance_eq_lintegral_ofReal, ← ha, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_add_left (((hX.sub_const a).pow_const 2).ennreal_ofReal.const_mul 2)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
      (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (X x - a - (F x - X x))]

end CompactK12

open CompactK12 in
theorem LowerLevelFields.proof_of (hlow : LowerLevelLoads.Stmt)
    (hstart : EllipsoidStartSet.Stmt) (hflux : FluxVariance.Stmt) (hdec : LevelDecay.Stmt) :
    LowerLevelFields.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE s N A M δ hA hM hδ a C₀ δ₁ cw ha hδ₁
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C1, hC1, h1⟩ := exists_finiteTime hlow hstart hflux hdec d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs
    hm hC c E hc hE s N A M δ hA hM hδ
  obtain ⟨C2, hC2, h2⟩ := exists_remainder hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E hc hE s N
    A M δ a C₀ δ₁ cw hA hM hδ ha hδ₁
  set C3 : ℝ := C1 + C2 + |C₀| + 2 with hC3
  set C : ℝ := 8 * d + C3 with hCdef
  have h8d : (0 : ℝ) ≤ 8 * d := mul_nonneg (by norm_num) hd0
  have hC3C : C3 ≤ C := by rw [hCdef]; linarith
  have hC1C : C1 ≤ C := le_trans (by rw [hC3]; linarith [abs_nonneg C₀]) hC3C
  have hC2C : C2 ≤ C := le_trans (by rw [hC3]; linarith [abs_nonneg C₀]) hC3C
  refine ⟨C, le_trans hC1 hC1C, fun n S _ _ V K hn hK F W m κ₀ hF hW hchain r χ y hr hrM
    hχ => ?_⟩
  intro ψ vol 𝓦 late
  have hU1 := hF.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hV := hF.cellEnv
  have hprob := hV.isProbabilityMeasure
  obtain ⟨hS1, hr0, -, -, -⟩ := posDef_and_radius hd1 hE₀ hs hc hE hn hK hV hW hr
  have h𝓦 : ∀ σ ∈ ({1, -1} : Set ℝ), ∃ side : Bool,
      𝓦 σ = F.sideEnv V m κ₀ side ∧ sideSign side = σ := by
    intro σ hσ
    rcases hσ with rfl | hσ
    · exact ⟨false, ite_eq_left rfl, rfl⟩
    · rw [Set.mem_singleton_iff] at hσ
      subst hσ
      refine ⟨true, ite_eq_right (by norm_num), rfl⟩
  have hlateW : ∀ t, late t → (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ t := by
    intro t ht
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (hr.trans (le_max_right _ _)) 2) hU0.le)
      (Real.rpow_nonneg h2K0.le _)) ht.2.2
  refine ⟨fun σ hσ b₁ hb₁ p u hu t ht => ?_, fun T₀ hT₀ hD => ⟨fun σ hσ b₁ hb₁ p u hu j => ?_,
    fun b u₁ u₂ hb hu j => ?_⟩⟩
  · obtain ⟨side, he, rfl⟩ := h𝓦 σ hσ
    rw [he] at hu ⊢
    refine (h1 n S V K hn hK F W hW m κ₀ hF hchain r χ y hr hrM hχ side b₁ hb₁ p u hu t ht.1
      ht.2.1 ht.2.2).trans ?_
    exact mul_le_mul_left (mul_le_mul_left (lossFactor_mono hK hU0.le hC1C) _) _
  · intro t htA htM
    obtain ⟨side, he, rfl⟩ := h𝓦 σ hσ
    rw [he] at hu ⊢
    refine (h2 n S V K hn hK F W hW m κ₀ hF hchain r χ y hr hχ T₀ hT₀ hD side b₁ hb₁ p u hu j
      htA htM).trans ?_
    exact mul_le_mul_left (mul_le_mul_left (lossFactor_mono hK hU0.le hC2C) _) _
  intro t hlt
  have htW := hlateW t hlt
  have ht1 : 1 ≤ t := hU1.trans hlt.1
  set Q : ℝ≥0∞ := ENNReal.ofReal (√F.U * t / vol) with hQ
  set R : ℝ≥0∞ := ENNReal.ofReal ((T₀ / t) ^ a) with hR
  have hflux : ∀ (side : Bool) (i : Fin d) (κ : Bool),
      evariance (fluxSample (F.sideEnv V m κ₀ side) F.U (sampleWeight χ (r • W.A) y)
        (testLoad W side i κ) (sideVolt u₁ u₂ side)) V.law ≤ lossFactor K F.U C3 δ * (Q + R) := by
    intro side i κ
    set Es := F.sideEnv V m κ₀ side with hEs
    set g := sideVolt u₁ u₂ side with hgdef
    set p := sideSlope F b side with hpdef
    set b₁ := testLoad W side i κ with hb₁def
    have henv : Es.IsEnvironment s K F.U := isEnvironment_side hF side
    have hlaw : Es.law = V.law := sideEnv_law side
    have hg : Es.IsSolution F.U p g := isSolution_side hu side
    have hb₁ : W.form (b₁.1, sideSign side • b₁.2) ≤ 1 :=
      le_of_eq (form_testLoad hW side i κ)
    have hEmem : Es ∈ ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} :
        Set (WalkEnv d n S)) := by
      rw [hEs]
      cases side
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- the energies
    obtain ⟨u', hu'⟩ := hD Es hEmem p
    have hdiff := (StationaryCancellation.proof_of
      (StationaryParts.proof_of GlobalNetwork.proof) d s hd1 n S Es K F.U hK.le hU1 henv).2 _ _ _
      hg hu'.isSolution
    have hDu : Es.meanEnergy u' = Es.meanEnergy g := by
      refine lintegral_congr_ae ?_
      filter_upwards [hdiff, henv.isNetworkField] with x hx hn'
      rw [cellE_eq_of_diff (hn'.regular 0).isNetwork hx]
    have hD1 : Es.meanEnergy g ≤ 1 := by
      have h := meanEnergy_side_add (m := m) (κ₀ := κ₀) hF.level hu hb
      have h' : Es.meanEnergy g ≤ ENNReal.ofReal (1 / 2) := by
        rw [← h, hEs, hgdef]
        cases side
        · exact le_self_add
        · exact le_add_self
      refine h'.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have het : Es.slopeEnergy p t ≤ ENNReal.ofReal ((2 * K) ^ |C₀|) := by
      have h := hu'.energy_le j
      rw [hDu] at h
      refine h.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _))) hD1).trans_eq (mul_one _))
    -- the observation of the finite time
    set ψ' := sampleWeight χ (r • W.A) y with hψ'
    obtain ⟨Z, hZ⟩ := exists_finset_sampleWeight hχ.support (r • W.A) y
    have hZ' : ∀ z ∉ Z, ψ' z • b₁.1 = 0 ∧ ψ' z • b₁.2 = 0 := fun z hz => by
      rw [show ψ' z = 0 from hZ z hz, zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    set X : Sample d S → ℝ := Es.observe F.U p t (testFlux ψ' b₁) with hX
    set Y : Sample d S → ℝ := fun x => Observation.fluxValue F.U (Es.field x)
      (fun z => ψ' z • b₁.1) (fun z => ψ' z • b₁.2) (fun y' => g x y' - Es.volt p t x y') with hY
    have hsum : ∀ x, fluxSample Es F.U ψ' b₁ g x - X x = Y x := by
      intro x
      have e : g x = Es.volt p t x + fun y' => g x y' - Es.volt p t x y' := by
        funext y'
        simp
      have h := fluxValue_add (U := F.U) (A := Es.field x) hZ' (Es.volt p t x)
        (fun y' => g x y' - Es.volt p t x y')
      rw [← e] at h
      change Observation.fluxValue F.U (Es.field x) _ _ (g x) -
        Observation.fluxValue F.U (Es.field x) _ _ (Es.volt p t x) = _
      rw [h, add_sub_cancel_left]
    have hXm : Measurable X := (W8.isMeasurableEnv henv).observe F.U p t (B := Z)
      fun z hz => hZ' z (by simpa using hz)
    have hmem := memLp_fluxSample henv hU0 hg hZ b₁
    rw [hlaw] at hmem
    have h3 := evariance_le_add hmem hXm
    have h4 : evariance X V.law ≤ lossFactor K F.U C1 δ * Q *
        ENNReal.ofReal ((2 * K) ^ |C₀|) := by
      refine (h1 n S V K hn hK F W hW m κ₀ hF hchain r χ y hr hrM hχ side b₁ hb₁ p g hg t hlt.1
        hlt.2.1 hlt.2.2).trans (mul_le_mul_right ?_ _)
      have h5 : Es.slopeEnergy p t * Es.meanEnergy g ≤ ENNReal.ofReal ((2 * K) ^ |C₀|) :=
        (mul_le_mul' het hD1).trans_eq (mul_one _)
      have h7 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * K) ^ |C₀|) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h2K (abs_nonneg _))
      exact (ENNReal.rpow_le_rpow h5 (by norm_num)).trans
        ((ENNReal.rpow_le_rpow_of_exponent_le h7 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (ENNReal.rpow_one _))
    have h6 : ∫⁻ x, ENNReal.ofReal ((fluxSample Es F.U ψ' b₁ g x - X x) ^ 2) ∂V.law ≤
        lossFactor K F.U C2 δ * R := by
      have h := h2 n S V K hn hK F W hW m κ₀ hF hchain r χ y hr hχ T₀ hT₀ hD side b₁ hb₁ p g hg
        j htW hlt.2.1
      rw [lintegral_congr fun x => by rw [hsum x]]
      exact h.trans ((mul_le_mul_right hD1 _).trans_eq (mul_one _))
    refine h3.trans ((add_le_add (mul_le_mul_right h4 2) (mul_le_mul_right h6 2)).trans ?_)
    have hnum : ∀ C' : ℝ, C' + |C₀| + 1 ≤ C3 →
        2 * (lossFactor K F.U C' δ * ENNReal.ofReal ((2 * K) ^ |C₀|)) ≤
          lossFactor K F.U C3 δ := by
      intro C' hC'
      unfold lossFactor
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (mul_nonneg
          (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)),
        ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 : (2 : ℝ) * ((2 * K) ^ C' * (2 * K) ^ |C₀|) ≤ (2 * K) ^ C3 := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h2K hC')
        rw [Real.rpow_add h2K0 (C' + |C₀|), Real.rpow_add h2K0 C', Real.rpow_one, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
      calc (2 : ℝ) * ((2 * K) ^ C' * F.U ^ δ * (2 * K) ^ |C₀|)
          = 2 * ((2 * K) ^ C' * (2 * K) ^ |C₀|) * F.U ^ δ := by ring
        _ ≤ (2 * K) ^ C3 * F.U ^ δ :=
            mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg hU0.le _)
    have h8 := hnum C1 (by rw [hC3]; linarith)
    have h9 : 2 * lossFactor K F.U C2 δ ≤ lossFactor K F.U C3 δ := by
      refine le_trans (mul_le_mul_right ?_ _) (hnum C2 (by rw [hC3]; linarith))
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h2K (abs_nonneg _))
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have e : 2 * (lossFactor K F.U C1 δ * Q * ENNReal.ofReal ((2 * K) ^ |C₀|)) =
          2 * (lossFactor K F.U C1 δ * ENNReal.ofReal ((2 * K) ^ |C₀|)) * Q := by ring
      rw [e]
      exact mul_le_mul_left h8 _
    · rw [← mul_assoc]
      exact mul_le_mul_left h9 _
  refine (sampleVariance_le_of_bound hd1 hK.le hF hW hu r χ y hχ.support
    (fun _ => lossFactor K F.U C3 δ * (Q + R)) hflux).trans ?_
  have hQR : Q + R = ENNReal.ofReal (√F.U * t / vol + (T₀ / t) ^ a) := by
    have hvol : 0 < vol := ((posDef_levelA hW).smul hr0).det_pos
    rw [hQ, hR, ← ENNReal.ofReal_add (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (by linarith)) hvol.le) (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)]
  rw [hQR, ← two_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ofReal_mul_lossFactor hK ?_) _
  have h8 : (1 : ℝ) ≤ 8 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  exact (le_of_eq (by ring)).trans (self_le_two_mul_rpow hK h8)

end HDHC
