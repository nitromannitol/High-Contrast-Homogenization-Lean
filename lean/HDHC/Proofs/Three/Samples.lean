module

public import HDHC.Defs.Three.FirstSize
public import HDHC.Proofs.Compact.AssemblyLongGain
public import HDHC.Proofs.Three.LongRecord.Constants
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Statements.Three.SampleComponents

/-!
# Cell samples from the variance at a finite time and the remainder

Used for AC18f and AC20d.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The variance of a sum is at most twice the variance of the first term and twice the second
moment of the other. -/
theorem evariance_add_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f Q) (hg : AEStronglyMeasurable g Q) :
    evariance (fun x => f x + g x) Q ≤
      2 * evariance f Q + 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂Q := by
  by_cases h1 : evariance f Q = ∞
  · simp [h1]
  by_cases h2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂Q = ∞
  · simp [h2]
  have hf2 : MemLp f 2 Q := (evariance_lt_top_iff_memLp hf).1 (lt_top_iff_ne_top.2 h1)
  have hg2 : MemLp g 2 Q := by
    refine (memLp_two_iff_integrable_sq hg).2 ?_
    exact (lintegral_ofReal_ne_top_iff_integrable (hg.pow 2)
      (ae_of_all _ fun x => sq_nonneg _)).1 h2
  have hs : MemLp (fun x => f x + g x) 2 Q := hf2.add hg2
  have hc : MemLp (fun x => f x - ∫ x', f x' ∂Q) 2 Q := hf2.sub (memLp_const _)
  rw [← hs.ofReal_variance_eq, ← hf2.ofReal_variance_eq,
    ← ofReal_integral_eq_lintegral_ofReal hg2.integrable_sq (ae_of_all _ fun x => sq_nonneg _)]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two (variance_nonneg _ _))
      (mul_nonneg zero_le_two (integral_nonneg fun x => sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : Var[fun x => f x + g x; Q] = Var[fun x => f x + g x - ∫ x', f x' ∂Q; Q] :=
    (variance_sub_const hs.aestronglyMeasurable _).symm
  have e2 : Var[f; Q] = ∫ x, (f x - ∫ x', f x' ∂Q) ^ 2 ∂Q := variance_eq_integral hf.aemeasurable
  rw [e1, e2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hc.integrable_sq.const_mul 2) (hg2.integrable_sq.const_mul 2)]
  refine (variance_le_expectation_sq (hs.sub (memLp_const _)).aestronglyMeasurable).trans ?_
  refine integral_mono (hs.sub (memLp_const _)).integrable_sq
    ((hc.integrable_sq.const_mul 2).add (hg2.integrable_sq.const_mul 2)) fun x => ?_
  simp only [Pi.pow_apply, Pi.sub_apply]
  nlinarith [sq_nonneg (f x - ∫ x', f x' ∂Q - g x)]

section

variable {d n : ℕ}

/-- The weight of a sample vanishes off a finite box. -/
theorem exists_box_sampleWeight {χ : Vec d → ℝ} (hχ : IsKernel 0 χ) {L : Mat d} (hL : L.PosDef)
    (y : Vec d) : ∃ lo hi : Fin d → ℤ, ∀ z ∉ Set.Icc lo hi, sampleWeight χ L y z = 0 := by
  refine ⟨fun i => ⌊y i - opNorm L⌋, fun i => ⌈y i + opNorm L⌉, fun z hz => ?_⟩
  by_contra h
  refine hz ?_
  have h1 : χ (L⁻¹ *ᵥ (y - intVec z)) ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨w, hw, he⟩ := hχ.support (subset_tsupport _ h1)
  rw [zero_add, one_mulVec] at he
  have h2 : y - intVec z = L *ᵥ w := by
    rw [← he, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hL.isUnit),
      one_mulVec]
  have h3 : ∀ i, |y i - z i| ≤ opNorm L := fun i => by
    have := LongRecord.abs_mulVec_le L w hw i
    rw [← h2] at this
    exact this
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (h3 i)).2
    exact Int.cast_le.1 ((Int.floor_le _).trans (by linarith))
  · have := (abs_le.1 (h3 i)).1
    exact Int.cast_le.1 (le_trans (by linarith) (Int.le_ceil _))

/-- An observation with finitely many data is additive in the voltage. -/
theorem fluxValue_add (U : ℝ) (A : (Fin d → ℤ) → CellMap d n) {a c : (Fin d → ℤ) → Vec d}
    {lo hi : Fin d → ℤ} (h : ∀ z ∉ Set.Icc lo hi, a z = 0 ∧ c z = 0) (v w : Contact d n → ℝ) :
    Observation.fluxValue U A a c (fun y => v y + w y) =
      Observation.fluxValue U A a c v + Observation.fluxValue U A a c w := by
  have h0 : ∀ v : Contact d n → ℝ, Observation.fluxValue U A a c v = ∑ z ∈ Finset.Icc lo hi,
      ((A z *ᵥ cellVolt v z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt v z)) := by
    intro v
    refine tsum_eq_sum fun z hz => ?_
    obtain ⟨h1, h2⟩ := h z fun hz' => hz (Finset.mem_Icc.2 hz')
    have h3 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by funext y; simp [cellFlatVolt, vecDot]
    have h4 : flatCurrent (n := n) (0 : Vec d) = 0 := by funext y; simp [flatCurrent, vecDot]
    rw [h1, h2, h3, h4]
    simp
  rw [h0, h0, h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h5 : cellVolt (fun y => v y + w y) z = cellVolt v z + cellVolt w z := rfl
  rw [h5, mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- An observation of a measurable voltage is measurable. -/
theorem measurable_fluxValue_of_box {S : Type} [MeasurableSpace S] {E : WalkEnv d n S}
    {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U) (U' : ℝ) {a c : (Fin d → ℤ) → Vec d}
    {lo hi : Fin d → ℤ} (h : ∀ z ∉ Set.Icc lo hi, a z = 0 ∧ c z = 0)
    {v : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y) :
    Measurable fun x => Observation.fluxValue U' (E.field x) a c (v x) := by
  have h0 : (fun x => Observation.fluxValue U' (E.field x) a c (v x)) = fun x =>
      ∑ z ∈ Finset.Icc lo hi, ((E.field x z *ᵥ cellVolt (v x) z) ⬝ᵥ cellFlatVolt (a z) +
        (√U')⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt (v x) z)) := by
    funext x
    refine tsum_eq_sum fun z hz => ?_
    obtain ⟨h1, h2⟩ := h z fun hz' => hz (Finset.mem_Icc.2 hz')
    have h3 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by funext y; simp [cellFlatVolt, vecDot]
    have h4 : flatCurrent (n := n) (0 : Vec d) = 0 := by funext y; simp [flatCurrent, vecDot]
    rw [h1, h2, h3, h4]
    simp
  rw [h0]
  refine Finset.measurable_sum _ fun z _ => Measurable.add ?_ (Measurable.const_mul ?_ _)
  · simp only [dotProduct, mulVec, cellVolt]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul_const ?_ _
    exact Finset.measurable_sum _ fun j _ =>
      ((hE.measurable_map i j).comp (measurable_pi_apply z)).mul (hv _)
  · simp only [dotProduct, cellVolt]
    exact Finset.measurable_sum _ fun i _ => (hv _).const_mul _

end

section

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- `e = |A_U p|² / U = p · T_U p / √U`. -/
theorem Level.slopeSq_eq (F : Level d n S) (hU : 1 ≤ F.U) (hT : F.T.PosDef) (p : Vec d) :
    F.slopeSq p = (p ⬝ᵥ F.T *ᵥ p) / √F.U := by
  have hs : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
  have hM : F.M.PosSemidef := (hT.smul hs).posSemidef
  have h1 : vecNormSq (F.A *ᵥ p) = p ⬝ᵥ F.M *ᵥ p := by
    change (F.A *ᵥ p) ⬝ᵥ (F.A *ᵥ p) = _
    have h : F.M = F.A * F.A := (psdSqrt_mul_self hM).symm
    rw [h, ← mulVec_mulVec, dotProduct_mulVec p, ← mulVec_transpose]
    congr 1
    change _ = (psdSqrt F.M)ᵀ *ᵥ p
    rw [psdSqrt_transpose]; rfl
  rw [Level.slopeSq, h1]
  change p ⬝ᵥ (√F.U • F.T) *ᵥ p / F.U = _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h : F.U = √F.U * √F.U := (Real.mul_self_sqrt (by linarith)).symm
  field_simp
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem Level.sideEnv_mem (F : Level d n S) (V : CellEnv d S) (m : Sample d S → Contact d n → ℝ)
    (κ₀ : ℝ) (side : Bool) : F.sideEnv V m κ₀ side ∈
      ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} : Set (WalkEnv d n S)) := by
  cases side
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The energy of a solution is `e`. -/
theorem meanEnergy_eq_slopeSq {c : ℝ} {V : CellEnv d S} {F : Level d n S} (hF : IsLevel V c F)
    (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) (side : Bool) {p : Vec d}
    {u : Sample d S → Contact d n → ℝ} (hu : (F.sideEnv V m κ₀ side).IsSolution F.U p u) :
    (F.sideEnv V m κ₀ side).meanEnergy u = ENNReal.ofReal (F.slopeSq p) := by
  have hs : 0 < √F.U := Real.sqrt_pos.2 (by linarith [hF.one_le])
  have h : ENNReal.ofReal (p ⬝ᵥ F.T *ᵥ p) = ENNReal.ofReal (√F.U) *
      (F.sideEnv V m κ₀ side).meanEnergy u := by
    cases side
    · exact hF.isMeanMatrix.energy _ (Or.inl rfl) p u hu
    · exact hF.isMeanMatrix.energy _ (Or.inr rfl) p u hu
  rw [F.slopeSq_eq hF.one_le hF.isMeanMatrix.posDef, ENNReal.ofReal_div_of_pos hs, h, mul_comm,
    ENNReal.mul_div_cancel_right (by simpa using hs) ENNReal.ofReal_ne_top]

/-- DEC gives `e_t ≤ (2K)^{C₀} e` at every dyadic time, for both orientations. -/
theorem slopeEnergy_le_of_hasDecay {c K : ℝ} {V : CellEnv d S} {F : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hF : IsLevel V c F) (hK : 1 < K) (hd : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw)
    (side : Bool) (p : Vec d) (j : ℕ) :
    (F.sideEnv V m κ₀ side).slopeEnergy p (dyadicTime T₀ j) ≤
      ENNReal.ofReal ((2 * K) ^ C₀ * F.slopeSq p) := by
  obtain ⟨u, hu⟩ := hd _ (F.sideEnv_mem V m κ₀ side) p
  rw [ENNReal.ofReal_mul (by positivity), ← meanEnergy_eq_slopeSq hF m κ₀ side hu.isSolution]
  exact hu.energy_le j

/-- DEC gives `|p|² ≤ (2K)^{C₀} |A_U p|²`. -/
theorem vecNormSq_le_of_hasDecay {c K : ℝ} {V : CellEnv d S} {F : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hF : IsLevel V c F) (hK : 1 < K) (hd : HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw)
    (p : Vec d) : vecNormSq p ≤ (2 * K) ^ C₀ * vecNormSq (F.A *ᵥ p) := by
  have hU : 0 < F.U := by linarith [hF.one_le]
  obtain ⟨u, hu⟩ := hd _ (Or.inl rfl) p
  have h := hu.slope_le
  have h1 := meanEnergy_eq_slopeSq hF m κ₀ false hu.isSolution
  change (F.walkEnv V m κ₀).meanEnergy u = _ at h1
  have h0 : 0 ≤ F.slopeSq p := div_nonneg (vecNormSq_nonneg _) hU.le
  rw [h1, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) h0)] at h
  refine h.trans (le_of_eq ?_)
  rw [Level.slopeSq]
  field_simp

/-- The unit test at the length `l` is the test of C18 with the matrix `l A_U`. -/
theorem Level.unitTest_eq_testFlux {d n : ℕ} {S : Type*} (F : Level d n S) (l : ℝ)
    (χ : Vec d → ℝ) (y : Vec d) (b : BlockVec d) :
    F.unitTest l χ y b = testFlux (sampleWeight χ (l • F.A) y) b := by
  have h : (l • F.A).det = l ^ d * F.A.det := by rw [det_smul, Fintype.card_fin]
  simp only [Level.unitTest, testFlux, sampleWeight, h]

/-- The second moment of the cell samples from the variance at the time `t` and the remainder. -/
theorem sampleVariance_le (hSC : SampleComponents.Stmt) (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (𝔟 : CompactBase) (s : WalkConst) (c : ℝ) (n : ℕ) (S : Type) [MeasurableSpace S]
      [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K →
    ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (r t : ℝ) (χ : Vec d → ℝ) (y : Vec d) (X Y : ℝ≥0∞), 0 < r → IsKernel 0 χ →
        let ψ := sampleWeight χ (r • W.A) y
        (∀ (side : Bool) (b₁ : BlockVec d), W.sideForm side b₁ ≤ 1 →
          ∀ p u, (F.sideEnv V m κ₀ side).IsSolution F.U p u →
            evariance ((F.sideEnv V m κ₀ side).observe F.U p t (testFlux ψ b₁)) V.law ≤
              X * (F.sideEnv V m κ₀ side).meanEnergy u ∧
            ∫⁻ x, ENNReal.ofReal (Observation.fluxValue F.U ((F.sideEnv V m κ₀ side).field x)
              (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2)
              (fun y' => u x y' - (F.sideEnv V m κ₀ side).volt p t x y') ^ 2) ∂V.law ≤
                Y * (F.sideEnv V m κ₀ side).meanEnergy u) →
        sampleVariance V F W b u₁ u₂ r χ y ≤ ENNReal.ofReal C * (X + Y) := by
  obtain ⟨C, hC, H⟩ := hSC d hd
  refine ⟨2 * C, by positivity, ?_⟩
  intro 𝔟 s c n S _ _ V K hn hK F W m κ₀ hF hW b u₁ u₂ hb hmin r t χ y X Y hr hχ ψ h
  have hprob : IsProbabilityMeasure V.law := hF.environment.isProbabilityMeasure
  obtain ⟨lo, hi, hbox⟩ := exists_box_sampleWeight hχ ((Level.posDef_A hW).smul hr) y
  refine (H 𝔟 s c n S V K hn hK F W m κ₀ hF hW b u₁ u₂ hb hmin r χ y (2 * (X + Y)) hr hχ
    fun side b₁ hb₁ p u hu => ?_).trans (le_of_eq ?_)
  · obtain ⟨h1, h2⟩ := h side b₁ hb₁ p u hu
    have hE := LongRecord.isEnvironment_sideEnv hF.environment side
    have hψ : ∀ z ∉ Set.Icc lo hi, ψ z • b₁.1 = 0 ∧ ψ z • b₁.2 = 0 := fun z hz => by
      rw [show ψ z = 0 from hbox z hz]; simp
    have hv := WalkW7.measurable_volt WalkMeasurable.proof hE p t
    have m1 := measurable_fluxValue_of_box hE F.U hψ hv
    have m2 := measurable_fluxValue_of_box hE F.U hψ fun y' => (hu.measurable_volt y').sub (hv y')
    have h3 := evariance_add_le (Q := V.law) m1.aestronglyMeasurable m2.aestronglyMeasurable
    have h4 : (fun x => Observation.fluxValue F.U ((F.sideEnv V m κ₀ side).field x)
        (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2) (u x)) = fun x =>
        Observation.fluxValue F.U ((F.sideEnv V m κ₀ side).field x) (fun z => ψ z • b₁.1)
          (fun z => ψ z • b₁.2) ((F.sideEnv V m κ₀ side).volt p t x) +
        Observation.fluxValue F.U ((F.sideEnv V m κ₀ side).field x) (fun z => ψ z • b₁.1)
          (fun z => ψ z • b₁.2) (fun y' => u x y' - (F.sideEnv V m κ₀ side).volt p t x y') := by
      funext x
      rw [← fluxValue_add _ _ hψ]
      congr 1
      funext y'
      ring
    rw [h4]
    refine h3.trans ((add_le_add (mul_le_mul_right h1 2) (mul_le_mul_right h2 2)).trans
      (le_of_eq ?_))
    ring
  · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    ring

end

end HDHC
