module

public import HDHC.Statements.Compact.CellSumVariance
public import HDHC.Proofs.Compact.CellSumVariance.Single
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Walk.Closing

/-!
# The variance of sums of cell moments

`CellSumVariance.Stmt`, node C7g; from `FluxVariance.Stmt` (6.6). The solutions `u_±` are replaced
by the voltages of DEC with the same slopes, by (6.19), and the mean price (6.20) gives `𝒟(u_+) +
𝒟^T(u_-) = 1/2`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.K7

/-- `Var (c (X + Y)) ≤ c² (2 Var X + 2 Var Y)`. -/
theorem evariance_const_mul_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {A : ℝ}
    (hA : 0 ≤ A) (hXv : evariance X μ ≤ ENNReal.ofReal A)
    (hYv : evariance Y μ ≤ ENNReal.ofReal A) (c : ℝ) :
    evariance (fun x => c * (X x + Y x)) μ ≤ ENNReal.ofReal (c ^ 2 * (4 * A)) := by
  have hXY : MemLp (fun x => X x + Y x) 2 μ := hX.add hY
  have hv : ∀ {Z : Ω → ℝ}, MemLp Z 2 μ → evariance Z μ ≤ ENNReal.ofReal A → variance Z μ ≤ A := by
    intro Z hZ h
    rw [← hZ.ofReal_variance_eq] at h
    exact (ENNReal.ofReal_le_ofReal_iff hA).1 h
  have h1 := hv hX hXv
  have h2 := hv hY hYv
  set a := ∫ x, X x ∂μ with ha
  set b := ∫ x, Y x ∂μ with hb
  have h3 : variance (fun x => X x + Y x) μ ≤ ∫ x, (X x + Y x - (a + b)) ^ 2 ∂μ := by
    have h4 := variance_le_expectation_sq (μ := μ) (X := fun x => X x + Y x - (a + b))
      (hXY.aestronglyMeasurable.sub aestronglyMeasurable_const)
    rwa [variance_sub_const hXY.aestronglyMeasurable] at h4
  have hXi : Integrable (fun x => (X x - a) ^ 2) μ := (hX.sub (memLp_const a)).integrable_sq
  have hYi : Integrable (fun x => (Y x - b) ^ 2) μ := (hY.sub (memLp_const b)).integrable_sq
  have h5 : ∫ x, (X x + Y x - (a + b)) ^ 2 ∂μ ≤
      ∫ x, (2 * (X x - a) ^ 2 + 2 * (Y x - b) ^ 2) ∂μ := by
    refine integral_mono (hXY.sub (memLp_const (a + b))).integrable_sq
      ((hXi.const_mul 2).add (hYi.const_mul 2)) fun x => ?_
    change (X x + Y x - (a + b)) ^ 2 ≤ 2 * (X x - a) ^ 2 + 2 * (Y x - b) ^ 2
    nlinarith [sq_nonneg (X x - a - (Y x - b))]
  rw [integral_add (hXi.const_mul 2) (hYi.const_mul 2), integral_const_mul, integral_const_mul,
    ← variance_eq_integral hX.aestronglyMeasurable.aemeasurable,
    ← variance_eq_integral hY.aestronglyMeasurable.aemeasurable] at h5
  have h6 : MemLp (fun x => c * (X x + Y x)) 2 μ := hXY.const_mul c
  rw [← h6.ofReal_variance_eq, variance_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg c))

/-- The term of one cell does not change if a constant is added to the voltage. -/
theorem fluxTerm_congr_const {d n : ℕ} (U : ℝ) {A : (Fin d → ℤ) → CellMap d n}
    (α γ : (Fin d → ℤ) → Vec d) {g g' : Contact d n → ℝ} (z : Fin d → ℤ) (hA : IsNetwork (A z))
    (h : ∀ y y', g y - g y' = g' y - g' y') :
    fluxTerm U A α γ g z = fluxTerm U A α γ g' z := by
  rcases isEmpty_or_nonempty (Terminal d n) with he | ⟨⟨a₀⟩⟩
  · simp [fluxTerm, dotProduct]
  set c : ℝ := g (glue z a₀) - g' (glue z a₀) with hc
  have h1 : cellVolt g z = cellVolt g' z + fun _ => c := by
    funext a
    have := h (glue z a) (glue z a₀)
    simp only [cellVolt, Pi.add_apply, hc]
    linarith
  have h2 : A z *ᵥ (fun _ => c) = 0 := by
    funext a
    change ∑ b, A z a b * c = 0
    rw [← Finset.sum_mul, hA.row_sum, zero_mul]
  have h3 : flatCurrent (γ z) ⬝ᵥ (fun _ : Terminal d n => c) = 0 := by
    have h4 : ∑ a : Terminal d n, flatCurrent (γ z) a = 0 := WalkW10.sum_flatCurrent _
    change ∑ a, flatCurrent (γ z) a * c = 0
    rw [← Finset.sum_mul, h4, zero_mul]
  simp only [fluxTerm, h1, mulVec_add, h2, add_zero, dotProduct_add, h3]

theorem fluxTerm_slope {d n : ℕ} (U : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    (ψ : (Fin d → ℤ) → ℝ) (ν : Vec d) (g : Contact d n → ℝ) (z : Fin d → ℤ) :
    fluxTerm U A 0 (fun z => ψ z • ν) g z =
      (√U)⁻¹ * (ψ z * vecDot ν (cellSlope (cellVolt g z))) := by
  have h : flatCurrent (ψ z • ν) ⬝ᵥ cellVolt g z = ψ z * vecDot ν (cellSlope (cellVolt g z)) := by
    rw [WalkW10.flatCurrent_dotProduct]
    unfold vecDot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [fluxTerm, Pi.zero_apply, cellFlatVolt_zero, dotProduct_zero, zero_add, h]

theorem fluxTerm_moment {d n : ℕ} (U : ℝ) {A : (Fin d → ℤ) → CellMap d n}
    (ψ : (Fin d → ℤ) → ℝ) (ν : Vec d) (g : Contact d n → ℝ) (z : Fin d → ℤ)
    (hA : IsNetwork (A z)) :
    fluxTerm U A (fun z => ψ z • ν) 0 g z =
      ψ z * vecDot ν (cellMoment (A z *ᵥ cellVolt g z)) := by
  have h0 : IsZeroTotal (A z *ᵥ cellVolt g z) := by
    change ∑ x, ∑ y, A z x y * cellVolt g z y = 0
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hA.col_sum, zero_mul]
  have h1 : (cellFlatVolt (ψ z • ν) : Terminal d n → ℝ) =
      fun a => vecDot (ψ z • ν) a.point + 0 := by
    funext a; rw [add_zero]; rfl
  have h2 : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := flatCurrent_zero
  simp only [fluxTerm, Pi.zero_apply, h2, zero_dotProduct, mul_zero, add_zero]
  rw [h1, WalkW10.dotProduct_flat h0]
  unfold vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

end HDHC.K7

namespace HDHC

open K7

/-- C7g, from (6.6). -/
theorem CellSumVariance.proof_of (hFlux : FluxVariance.Stmt) : CellSumVariance.Stmt := by
  intro d 𝔟 s c a C₀ δ₁ cw hd _ ha _ δ hδ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC, hsingle⟩ := exists_variance_single hFlux d s a C₀ cw hd1 ha δ hδ
  refine ⟨C + 3, by linarith, ?_⟩
  intro n S _ _ V K _ hK F m κ₀ T₀ hML hT₀ hdec b u₁ u₂ hform hmin r Θ q y ν ψ j hr hν hψr
    hΘ hq t hUt hrt
  set E := F.walkEnv V m κ₀ with hEdef
  have hE : E.IsEnvironment s K F.U := hML.environment
  have := hE.isProbabilityMeasure
  have hlaw : V.law = E.law := rfl
  rw [hlaw]
  have hK1 : 1 ≤ K := hK.le
  have hU : 1 ≤ F.U := by
    obtain ⟨x, hx⟩ := hE.isNetworkField.exists
    exact hx.one_le_U
  have ht0 : 0 < t := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  -- the case of the zero weight
  by_cases hψ : ∀ z, ψ z = 0
  · have h0 : ∀ f : Sample d S → (Fin d → ℤ) → ℝ,
        evariance (fun x => ∑' z, ψ z * f x z) E.law = 0 := by
      intro f
      have : (fun x => ∑' z, ψ z * f x z) = 0 := by
        funext x
        simp [hψ]
      rw [this, evariance_zero]
    rw [h0, h0, add_zero]
    exact zero_le
  push Not at hψ
  -- the support of the weight
  set Z : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc ⌈y i - r⌉ ⌊y i + r⌋ with hZ
  have hdist : ∀ z, ψ z ≠ 0 → eucDist (intVec z) y ≤ r := fun z hz => by
    by_contra h
    exact hz (hψr z (not_le.1 h))
  have hψZ : ∀ z ∉ Z, ψ z = 0 := by
    intro z hz
    by_contra hne
    refine hz (Fintype.mem_piFinset.2 fun i => ?_)
    have h2 : |(intVec z - y) i| ≤ eucDist (intVec z) y := by
      rw [eucDist, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun k => (intVec z - y) k * (intVec z - y) k)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h3 := abs_le.1 (h2.trans (hdist z hne))
    simp only [Pi.sub_apply, intVec] at h3
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith [h3.1]),
      Int.le_floor.2 (by linarith [h3.2])⟩
  have hsum : ∀ f : (Fin d → ℤ) → ℝ, ∑' z, ψ z * f z = ∑ z ∈ Z, ψ z * f z := fun f =>
    tsum_eq_sum fun z hz => by rw [hψZ z hz, zero_mul]
  have hΘ' : ∑ z ∈ Z, |ψ z| ≤ Θ := by
    rwa [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, abs_zero]] at hΘ
  have hq' : ∑ z ∈ Z, ψ z ^ 2 ≤ q := by
    rwa [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, zero_pow two_ne_zero]] at hq
  -- the solutions
  have hET : E.transpose.IsEnvironment s K F.U :=
    (EnvironmentTranspose.proof d n s S E K F.U hE).1
  set p₁ := splitSlope F.T F.Km b.1 b.2 1 with hp₁
  set p₂ := splitSlope F.T F.Km b.1 b.2 (-1) with hp₂
  obtain ⟨v₁, hv₁⟩ := hdec E (Or.inl rfl) p₁
  obtain ⟨v₂, hv₂⟩ := hdec E.transpose (Or.inr rfl) p₂
  have hsol : E.HasSolutions K F.U C₀ := by
    intro E' hE' p
    obtain ⟨u, hu⟩ := hdec E' hE' p
    exact ⟨u, hu.isSolution, hu.slope_le⟩
  have hM : E.IsMeanMatrix F.U F.T F.Km := by
    have h := hML.level.isMeanMatrix
    refine ⟨h.posDef, h.skew, h.current, h.current_transpose, fun E' hE' p u hu => ?_⟩
    rcases hE' with rfl | rfl
    · exact h.energy (F.bareEnv V) (Or.inl rfl) p u hu
    · exact h.energy (F.bareEnv V).transpose (Or.inr rfl) p u hu
  have hprice := (MeanPrice.proof d s C₀ hd1 n S E K F.U hK1 hU hE hsol).2 F.T F.Km hM
    b.1 b.2 v₁ v₂ hv₁.isSolution hv₂.isSolution
  have hG : meanForm F.T F.Km b.1 b.2 = √F.U := by
    have hU0 : √F.U ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [Level.form, div_eq_one_iff_eq hU0] at hform
    exact hform
  have hhalf : E.meanEnergy v₁ + E.transpose.meanEnergy v₂ ≤ 1 := by
    have h := hprice.2.2.2.1
    rw [hG] at h
    have h0 : ENNReal.ofReal √F.U ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by linarith))).ne'
    refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 ?_
    rw [mul_one]
    refine le_trans ?_ h.le
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul' le_rfl (le_mul_of_one_le_left' one_le_two)
  have hv1e : E.meanEnergy v₁ ≤ 1 := le_trans le_self_add hhalf
  have hv2e : E.transpose.meanEnergy v₂ ≤ 1 := le_trans le_add_self hhalf
  -- the four observations
  set α : (Fin d → ℤ) → Vec d := fun z => ψ z • ν with hα
  have hαsq : ∀ z, vecNormSq (α z) ≤ ψ z ^ 2 := fun z => by
    rw [hα]
    simp only
    rw [vecNormSq_smul', hν, mul_one]
  have h0sq : ∀ z, vecNormSq ((0 : (Fin d → ℤ) → Vec d) z) ≤ ψ z ^ 2 := fun z => by
    have : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    rw [Pi.zero_apply, this]
    exact sq_nonneg _
  have hz0 : ∀ z ∉ Z, α z = 0 := fun z hz => by
    rw [hα]
    simp only
    rw [hψZ z hz, zero_smul]
  set B : ℝ := (2 * K) ^ C * t ^ δ * (F.U * t * q + Θ ^ 2 * (T₀ / t) ^ a) with hB
  have hq0 : 0 ≤ q := (Finset.sum_nonneg fun z _ => sq_nonneg (ψ z)).trans hq'
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ F.U * t * q := mul_nonneg (mul_nonneg (by linarith) ht0.le) hq0
    have h2 : 0 ≤ Θ ^ 2 * (T₀ / t) ^ a :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg (by linarith) ht0.le) _)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))
      (add_nonneg h1 h2)
  have obs : ∀ (E' : WalkEnv d n S), E'.IsEnvironment s K F.U → ∀ (p : Vec d)
      (v : Sample d S → Contact d n → ℝ), IsDecayVoltage E' K F.U T₀ a C₀ δ₁ cw p v →
      E'.meanEnergy v ≤ 1 → ∀ β γ : (Fin d → ℤ) → Vec d, (∀ z ∉ Z, β z = 0 ∧ γ z = 0) →
      (∀ z, vecNormSq (β z) ≤ ψ z ^ 2) → (∀ z, vecNormSq (γ z) ≤ ψ z ^ 2) →
      MemLp (fun x => Observation.fluxValue F.U (E'.field x) β γ (v x)) 2 E'.law ∧
        evariance (fun x => Observation.fluxValue F.U (E'.field x) β γ (v x)) E'.law ≤
          ENNReal.ofReal B := by
    intro E' hE' p v hv hve β γ h0 hβ hγ
    exact hsingle n S E' K F.U T₀ δ₁ hK1 hU hT₀ hE' p v hv hve r Θ q y ψ β γ Z j hr hψZ
      hdist hψ hΘ' hq' h0 hβ hγ hUt hrt
  have hA := obs E hE p₁ v₁ hv₁ hv1e α 0 (fun z hz => ⟨hz0 z hz, rfl⟩) hαsq h0sq
  have hAT := obs E.transpose hET p₂ v₂ hv₂ hv2e α 0 (fun z hz => ⟨hz0 z hz, rfl⟩) hαsq h0sq
  have hS := obs E hE p₁ v₁ hv₁ hv1e 0 α (fun z hz => ⟨rfl, hz0 z hz⟩) h0sq hαsq
  have hST := obs E.transpose hET p₂ v₂ hv₂ hv2e 0 α (fun z hz => ⟨rfl, hz0 z hz⟩) h0sq hαsq
  -- the sums of cell moments are these observations
  have huniq := (StationaryCancellation.proof d s hd1 n S E K F.U hK1 hU hE).2
  have huniqT := (StationaryCancellation.proof d s hd1 n S E.transpose K F.U hK1 hU hET).2
  have h1 := huniq p₁ u₁ v₁ hmin.forward hv₁.isSolution
  have h2 := huniqT p₂ u₂ v₂ hmin.adjoint hv₂.isSolution
  have hsU : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
  have hslope : (fun x => ∑' z, ψ z *
        vecDot ν (cellSlope (cellVolt (u₁ x + u₂ x) z))) =ᵐ[E.law]
      fun x => √F.U * (Observation.fluxValue F.U (E.field x) 0 α (v₁ x) +
        Observation.fluxValue F.U (E.transpose.field x) 0 α (v₂ x)) := by
    filter_upwards [h1, h2, hE.isNetworkField] with x hx1 hx2 hx
    have hsum0 : ∀ z ∉ Z, (0 : (Fin d → ℤ) → Vec d) z = 0 ∧ α z = 0 :=
      fun z hz => ⟨rfl, hz0 z hz⟩
    rw [hsum, fluxValue_eq_sum hsum0, fluxValue_eq_sum hsum0, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hn : IsNetwork (E.field x z) := (hx.regular z).isNetwork
    have hnT : IsNetwork (E.transpose.field x z) := hn.transpose
    rw [← fluxTerm_congr_const F.U 0 α z hn hx1, ← fluxTerm_congr_const F.U 0 α z hnT hx2,
      hα, fluxTerm_slope, fluxTerm_slope, ← mul_add, ← mul_assoc, mul_inv_cancel₀ hsU.ne',
      one_mul, ← mul_add]
    have hadd : cellSlope (cellVolt (u₁ x + u₂ x) z) =
        cellSlope (cellVolt (u₁ x) z) + cellSlope (cellVolt (u₂ x) z) := by
      funext i
      simp only [cellSlope, cellVolt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hdot : ∀ w w' : Vec d, vecDot ν (w + w') = vecDot ν w + vecDot ν w' := fun w w' => by
      simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, hdot]
  have hflux : (fun x => ∑' z, ψ z *
        vecDot ν (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z))) =ᵐ[E.law]
      fun x => √F.U * (Observation.fluxValue F.U (E.field x) α 0 (v₁ x) +
        -Observation.fluxValue F.U (E.transpose.field x) α 0 (v₂ x)) := by
    filter_upwards [h1, h2, hE.isNetworkField] with x hx1 hx2 hx
    have hsum0 : ∀ z ∉ Z, α z = 0 ∧ (0 : (Fin d → ℤ) → Vec d) z = 0 :=
      fun z hz => ⟨hz0 z hz, rfl⟩
    rw [hsum, fluxValue_eq_sum hsum0, fluxValue_eq_sum hsum0, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hn : IsNetwork (E.field x z) := (hx.regular z).isNetwork
    have hnT : IsNetwork (E.transpose.field x z) := hn.transpose
    rw [← fluxTerm_congr_const F.U α 0 z hn hx1, ← fluxTerm_congr_const F.U α 0 z hnT hx2,
      hα, fluxTerm_moment F.U ψ ν (u₁ x) z hn, fluxTerm_moment F.U ψ ν (u₂ x) z hnT]
    have hpair : cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) =
        √F.U • (cellMoment (E.field x z *ᵥ cellVolt (u₁ x) z) -
          cellMoment (E.transpose.field x z *ᵥ cellVolt (u₂ x) z)) := by
      have h3 : pairCurrent F (u₁ x) (u₂ x) x z =
          √F.U • (E.field x z *ᵥ cellVolt (u₁ x) z -
            E.transpose.field x z *ᵥ cellVolt (u₂ x) z) := rfl
      rw [h3]
      funext i
      simp only [cellMoment, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hdot : ∀ (e : ℝ) (w w' : Vec d),
        vecDot ν (e • (w - w')) = e * (vecDot ν w - vecDot ν w') := fun e w w' => by
      simp only [vecDot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hpair, hdot]
    ring
  rw [evariance_congr hslope, evariance_congr hflux]
  have hV1 := evariance_const_mul_add_le (μ := E.law) hS.1 hST.1 hB0 hS.2 hST.2 √F.U
  obtain ⟨hm, hv⟩ : MemLp (fun x => Observation.fluxValue F.U (E.transpose.field x) α 0 (v₂ x))
      2 E.law ∧ evariance (fun x =>
        Observation.fluxValue F.U (E.transpose.field x) α 0 (v₂ x)) E.law ≤
          ENNReal.ofReal B := hAT
  have hnegv : evariance (-fun x => Observation.fluxValue F.U (E.transpose.field x) α 0 (v₂ x))
      E.law ≤ ENNReal.ofReal B := by
    refine le_of_eq_of_le ?_ hv
    rw [← hm.neg.ofReal_variance_eq, variance_neg, hm.ofReal_variance_eq]
  have hV2 := evariance_const_mul_add_le (μ := E.law) hA.1 hm.neg hB0 hA.2
    hnegv √F.U
  refine (add_le_add hV1 hV2).trans ?_
  have hsq : √F.U ^ 2 = F.U := Real.sq_sqrt (by linarith)
  have hUB : 0 ≤ F.U * (4 * B) := mul_nonneg (by linarith) (by linarith)
  rw [hsq, ← ENNReal.ofReal_add hUB hUB, lossFactor,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : (8 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
    have h3 : (2 : ℝ) ^ (3 : ℝ) ≤ (2 * K) ^ (3 : ℝ) :=
      Real.rpow_le_rpow zero_le_two (by linarith) (by norm_num)
    refine le_trans (le_of_eq ?_) h3
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h9 := mul_le_mul_of_nonneg_right h8 (mul_nonneg (by linarith : 0 ≤ F.U) hB0)
  rw [Real.rpow_add h2K0]
  refine le_trans (le_of_eq ?_) (h9.trans_eq ?_)
  · ring
  · rw [hB]; ring

end HDHC
