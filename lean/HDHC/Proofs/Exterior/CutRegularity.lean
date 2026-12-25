module

public import HDHC.Statements.Exterior.CutRegularity
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import HDHC.Proofs.Walk.PlateVoltage.Positions
public import HDHC.Proofs.Walk.WalkProjection.Moments
public import HDHC.Proofs.Three.Samples
public import HDHC.Proofs.Compact.GoodPatches
public import HDHC.Proofs.Exterior.FamilyMeasurable

/-!
# `CutRegularity.Stmt`: the primed observation, costs and energies of a cut

Measurability is that of a measurable family of fields and masses. The square of the primed
observation is at most `6 μ_m ‖f₀‖²` times the price of the data, by duality of the resolvents and
(6.3) with zero correction; both factors are bounded by powers of a finite sum of weights.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace ExtG

/-- The square of the observation of the solution with a datum `f₀` of finite support, for data of
finite support: at most `6 Σ m f₀²` times the sum of the prices of the data. -/
theorem sq_fluxValue_resolvent_le {d n k : ℕ} {U κ₀ c t : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hd : 1 ≤ d)
    (ht : 1 ≤ t) (hA : IsNetworkField U c κ₀ A H) (hm : IsSpeedMass c k A H m)
    {a b : (Fin d → ℤ) → Vec d} {T : Finset (Fin d → ℤ)} (hsupp : ∀ z ∉ T, a z = 0 ∧ b z = 0)
    {f₀ : Contact d n → ℝ} {P : Finset (Contact d n)} (hP : ∀ x ∉ P, f₀ x = 0)
    (hzero : ∀ z ∉ T, unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (b z)) = 0) :
    Observation.fluxValue U A a b ((fieldWalk κ₀ A m t).resolvent f₀) ^ 2 ≤
      6 * (∑ x ∈ P, m x * f₀ x ^ 2) *
        ∑ z ∈ T, unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (b z)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  set F : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
    (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (b z) with hF
  have h0v : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
    funext x; simp [cellFlatVolt, vecDot]
  have h0c : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
    funext x; simp [flatCurrent, vecDot]
  have hF0 : ∀ z ∉ T, F z = 0 := fun z hz => by
    obtain ⟨ha, hb⟩ := hsupp z hz
    simp [hF, ha, hb, h0v, h0c]
  have hgfin : (glueSum F).support.Finite := AdjointObservation.finite_support_glueSum hF0
  set g := glueSum F with hg
  set W := fieldWalk κ₀ A m t with hWdef
  set W' := fieldWalk κ₀ (fun z => (A z)ᵀ) m t with hW'def
  have hW : W.IsAdmissible :=
    AdjointObservation.isAdmissible_fieldWalk GlobalNetwork.proof hd hA ht0 hm.area_le
  have htr : W.transpose = W' :=
    (AdjointObservation.fieldWalk_transpose GlobalNetwork.proof hd hA).symm
  have hW' : W'.IsAdmissible := htr ▸ AdjointObservation.isAdmissible_transpose hW
  have hm0 : ∀ x, 0 < m x := hW.mass_pos
  set u := W.resolvent f₀ with hu
  set w : Contact d n → ℝ := fun x => t * W'.resolvent (fun y => g y / m y) x with hw
  have hval : Observation.fluxValue U A a b u = ∑' x, g x * u x := by
    have h : ∀ z, (A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (b z) ⬝ᵥ cellVolt u z) = F z ⬝ᵥ cellVolt u z := fun z => by
      rw [hF, add_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
        ← dotProduct_mulVec, dotProduct_comm]
    change ∑' z, _ = _
    rw [tsum_congr h, AdjointObservation.tsum_dotProduct_eq hF0,
      (AdjointObservation.hasSum_glueSum_mul hF0 u).tsum_eq]
  -- duality of the resolvents
  have hdual : ∑' x, g x * u x = t⁻¹ * ∑ x ∈ P, m x * f₀ x * w x := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ y, |g y / m y| ≤ M := by
      have hfs : (fun y => g y / m y).support.Finite := hgfin.subset fun y hy => by
        simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hy ⊢
        exact hy.1
      refine ⟨∑ y ∈ hfs.toFinset, |g y / m y|, fun y => ?_⟩
      by_cases hy : g y / m y = 0
      · rw [hy, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact Finset.single_le_sum (f := fun y => |g y / m y|) (fun _ _ => abs_nonneg _)
          (hfs.mem_toFinset.2 hy)
    have hfin : ∑' x, ENNReal.ofReal (W.mass x) * (ENNReal.ofReal |f₀ x| *
        W.transpose.lresolvent (fun y => ENNReal.ofReal |g y / m y|) x) < ∞ := by
      rw [htr, tsum_eq_sum (s := P) fun x hx => by
        rw [hP x hx, abs_zero, ENNReal.ofReal_zero, zero_mul, mul_zero]]
      refine ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      exact (AdjointSolution.lresolvent_le_of_le hW'
        (fun y => ENNReal.ofReal_le_ofReal (hM y)) x).trans_lt ENNReal.ofReal_lt_top
    have h := ((WalkInvariance.proof _ _ W hW).2.2.2.2.2 f₀ (fun y => g y / m y) hfin).2.2
    rw [htr] at h
    have h1 : ∑' x, W.mass x * (W.resolvent f₀ x * (g x / m x)) = ∑' x, g x * u x :=
      tsum_congr fun x => by
        change m x * (u x * (g x / m x)) = g x * u x
        have := (hm0 x).ne'
        field_simp
    have h2 : ∑' x, W.mass x * (f₀ x * W'.resolvent (fun y => g y / m y) x) =
        t⁻¹ * ∑ x ∈ P, m x * f₀ x * w x := by
      rw [tsum_eq_sum (s := P) fun x hx => by rw [hP x hx, zero_mul, mul_zero], Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change m x * (f₀ x * W'.resolvent (fun y => g y / m y) x) =
        t⁻¹ * (m x * f₀ x * (t * W'.resolvent (fun y => g y / m y) x))
      have := ht0.ne'
      field_simp
    rw [← h1, h, h2]
  -- (6.3) with zero correction
  have hprice0 : ∀ z, 0 ≤ unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (b z)) := fun z =>
    WalkW5.unitPrice_nonneg (hA.regular z).isNetwork (hA.regular z).isIrreducible U _
      (WalkW10.sum_flatCurrent _)
  set Φ := ∑ z ∈ T, unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (b z)) with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun z _ => hprice0 z
  have hcorr : ∑ x ∈ P, m x * w x ^ 2 ≤ t * (6 * Φ) := by
    have hl : (fun z => (cellFlatVolt (a z) : Terminal d n → ℝ)).support.Finite :=
      T.finite_toSet.subset fun z hz => by
        by_contra h
        exact hz (show cellFlatVolt (a z) = 0 by rw [(hsupp z h).1, h0v])
    have hk : (fun z => (flatCurrent (b z) : Terminal d n → ℝ)).support.Finite :=
      T.finite_toSet.subset fun z hz => by
        by_contra h
        exact hz (show flatCurrent (b z) = 0 by rw [(hsupp z h).2, h0c])
    have h := CorrectionPrice.proof d n k U κ₀ c c t A H m hd ht hA hm
      (fun z => cellFlatVolt (a z)) (fun z => flatCurrent (b z)) 0 hl hk (by simp)
      (fun z => WalkW10.sum_flatCurrent (b z))
      ⟨fun z => by simp [IsZeroTotal], fun x => by simp [glueSum]⟩ 0 (by simp)
    have hy : massNormSq m (0 : Contact d n → ℝ) = 0 := by simp [massNormSq]
    have hv : ∀ z, cellVolt (0 : Contact d n → ℝ) z = 0 := fun z => rfl
    simp only [hy, mul_zero, add_zero, hv, Pi.zero_apply] at h
    have hsum : ∑' z, ENNReal.ofReal (unitPrice U (A z) (cellFlatVolt (a z)) (flatCurrent (b z))) =
        ENNReal.ofReal Φ := by
      rw [tsum_eq_sum (s := T) fun z hz => by rw [hzero z hz, ENNReal.ofReal_zero], hΦ,
        ENNReal.ofReal_sum_of_nonneg fun z _ => hprice0 z]
    rw [hsum] at h
    have h' : ENNReal.ofReal t⁻¹ * ENNReal.ofReal (∑ x ∈ P, m x * w x ^ 2) ≤
        ENNReal.ofReal (6 * Φ) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
      refine le_trans (mul_le_mul_right ?_ _) (le_trans le_add_self h)
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hm0 x).le (sq_nonneg _)]
      exact ENNReal.sum_le_tsum P
    rw [← ENNReal.ofReal_mul hti, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    calc ∑ x ∈ P, m x * w x ^ 2 = t * (t⁻¹ * ∑ x ∈ P, m x * w x ^ 2) := by
          rw [mul_inv_cancel_left₀ ht0.ne']
      _ ≤ t * (6 * Φ) := mul_le_mul_of_nonneg_left h' ht0.le
  -- Cauchy and Schwarz
  set N := ∑ x ∈ P, m x * f₀ x ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ => mul_nonneg (hm0 x).le (sq_nonneg _)
  have hcs : (∑ x ∈ P, m x * f₀ x * w x) ^ 2 ≤ N * ∑ x ∈ P, m x * w x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun x => √(m x) * f₀ x) fun x => √(m x) * w x
    have e1 : ∀ x, √(m x) * f₀ x * (√(m x) * w x) = m x * f₀ x * w x := fun x => by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hm0 x).le, mul_assoc]
    have e2 : ∀ (v : Contact d n → ℝ) x, (√(m x) * v x) ^ 2 = m x * v x ^ 2 := fun v x => by
      rw [mul_pow, Real.sq_sqrt (hm0 x).le]
    simpa only [e1, e2] using h
  rw [hval, hdual, mul_pow]
  calc t⁻¹ ^ 2 * (∑ x ∈ P, m x * f₀ x * w x) ^ 2 ≤ t⁻¹ ^ 2 * (N * (t * (6 * Φ))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hcorr hN0))
          (sq_nonneg _)
    _ = t⁻¹ * (6 * N * Φ) := by
        have := ht0.ne'
        field_simp
    _ ≤ 6 * N * Φ :=
        mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ht)

variable {n : ℕ} {S : Type} [MeasurableSpace S] {q : ThinConst} {D : ThinData n S}
  {C : ThinCut D}

/-- The entries of the field of a cut are measurable functions of the array. -/
theorem measurable_field (hset : IsThinSetting q D) (z : Fin 4 → ℤ) (a b : Terminal 4 n) :
    Measurable fun X : C.Input => C.field X z a b := by
  have hF := hset.level.massLevel.level.measurable_net
  have hG := hset.level.level_one.measurable_net
  unfold ThinCut.field
  by_cases h : z ∈ D.gaps C.lam C.r₀
  · simp only [dite_eq_left h]; exact measurable_const
  simp only [dite_eq_right h]
  split_ifs
  · unfold ThinData.companion
    split_ifs
    · exact ((hG b a).comp (measurable_pi_apply _)).const_mul _
    · exact ((hG a b).comp (measurable_pi_apply _)).const_mul _
  · unfold ThinData.env Level.sideEnv
    cases D.side
    · exact ((hF a b).comp (measurable_pi_apply _)).const_mul _
    · exact ((hF b a).comp (measurable_pi_apply _)).const_mul _

/-- The length of the test is positive and the matrix `A_W` is positive definite. -/
theorem length_pos (hset : IsThinSetting q D) : 0 < D.l ∧ D.W.A.PosDef := by
  refine ⟨lt_of_lt_of_le ?_ hset.radius_le, Level.posDef_A hset.lower⟩
  have hM : D.W.M.PosDef := hset.lower.isMeanMatrix.posDef.smul
    (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hset.lower.one_le))
  have hM0 : D.W.M ≠ 0 := fun h => by
    have := hM.diag_pos (i := 0)
    rw [h] at this
    exact lt_irrefl _ this
  have hop : 0 < opNorm D.W.M := norm_pos_iff.2 fun h => hM0
    ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)).injective (h.trans (map_zero _).symm))
  have hK : 0 < 2 * D.K := by linarith only [hset.one_lt]
  have hU : 0 < D.W.U := lt_of_lt_of_le one_pos hset.lower.one_le
  unfold Level.radius
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hU _))
    (Real.rpow_pos_of_pos hop _)

/-- The datum has finite support. -/
theorem finite_support_datum (D : ThinData n S) : {x : Contact 4 n | D.datum x ≠ 0}.Finite := by
  set L := (2 * D.F.U ^ (2 * Exterior.tau) * D.timeLength) • D.F.A with hL
  refine (W3.finite_contacts_dist (fun i => ⌊D.x₀ i⌋) ((∑ i, ∑ j, |L i j|) + 1)).subset
    fun x hx => ?_
  have hmem : x.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) := by
    by_contra h
    exact hx (ite_eq_right h)
  obtain ⟨v, hv, he⟩ := hmem
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hv1 : ∀ j, |v j| ≤ 1 := fun j => by
    have h1 : v j * v j ≤ vecNormSq v :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith only [h1, hv]
  have h2 : |(L *ᵥ v) i| ≤ ∑ j, |L i j| := by
    simp only [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs (fun j => L i j * v j) _).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv1 j)
  have h3 : ∑ j, |L i j| ≤ ∑ i, ∑ j, |L i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |L i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h4 : |D.x₀ i - (⌊D.x₀ i⌋ : ℝ)| ≤ 1 := by
    have h5 := Int.floor_le (D.x₀ i)
    have h6 := Int.lt_floor_add_one (D.x₀ i)
    exact abs_le.2 ⟨by linarith only [h5], by linarith only [h6]⟩
  have h7 : x.point i = D.x₀ i + (L *ᵥ v) i := congrFun he i
  change |x.point i - (⌊D.x₀ i⌋ : ℝ)| ≤ _
  have h8 : x.point i - (⌊D.x₀ i⌋ : ℝ) = (D.x₀ i - ⌊D.x₀ i⌋) + (L *ᵥ v) i := by
    rw [h7]; ring
  rw [h8]
  exact (abs_add_le _ _).trans (by linarith only [h2, h3, h4])

/-- A power of a finite sum of the weights of a cut has a finite mean. -/
theorem lintegral_sum_weights_ne_top (hset : IsThinSetting q D) (Z : Finset (Fin 4 → ℤ)) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ X, (∑ z ∈ Z, ENNReal.ofReal (C.weights X z)) ^ p ∂C.law ≠ ∞ := by
  have hV := hset.level.massLevel.cellEnv
  have := hV.isProbabilityMeasure
  have hw : ∀ z, Measurable fun X : C.Input => C.weights X z := fun z => by
    unfold ThinCut.weights
    by_cases h : z ∈ D.gaps C.lam C.r₀
    · simp only [dite_eq_left h]; exact measurable_const
    · simp only [dite_eq_right h]; exact hV.measurable_weight.comp (measurable_pi_apply _)
  have hm : ∀ z, Measurable fun X : C.Input => ENNReal.ofReal (C.weights X z) ^ p := fun z =>
    (hw z).ennreal_ofReal.pow_const _
  have hr : Measurable C.restrict := Measurable.of_eval fun z => measurable_pi_apply z.1
  have h1 : ∀ z, ∫⁻ X, ENNReal.ofReal (C.weights X z) ^ p ∂C.law ≠ ∞ := fun z => by
    rw [ThinCut.law, lintegral_map (hm z) hr]
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (1 + ENNReal.ofReal (D.V.weight (x z)) ^ p) ∂D.V.law)
      ?_ (lintegral_mono fun x => ?_)
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        CompactK5.lintegral_weight_eq hV z p]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV.moment p hp)⟩
    · unfold ThinCut.weights
      by_cases h : z ∈ D.gaps C.lam C.r₀
      · simp only [dite_eq_left h, ENNReal.ofReal_one, ENNReal.one_rpow]; exact le_self_add
      · simp only [dite_eq_right h]; exact le_add_self
  refine ne_top_of_le_ne_top (b := ∫⁻ X, (Z.card : ℝ≥0∞) ^ (p - 1) *
    ∑ z ∈ Z, ENNReal.ofReal (C.weights X z) ^ p ∂C.law) ?_
    (lintegral_mono fun X => ENNReal.rpow_sum_le_const_mul_sum_rpow Z _ hp)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun z _ => hm z),
    lintegral_finsetSum _ fun z _ => hm z]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith only [hp]) (by simp))
    (ENNReal.sum_ne_top.2 fun z _ => h1 z)

end ExtG

open ExtG in
/-- The primed observation of a cut is measurable and square integrable, and its costs and energies
are measurable. -/
theorem CutRegularity.proof : CutRegularity.Stmt := by
  intro q hq c k hc n S _ _ D hset C hC
  have hA := measurable_field (C := C) hset
  have hm := hC.measurable_mass
  obtain ⟨hl, hPD⟩ := length_pos hset
  have hker : IsKernel 0 D.χ := ⟨hset.kernel.contDiff, hset.kernel.hasCompactSupport,
    hset.kernel.support, fun k hk => hset.kernel.deriv_le k (hk.trans (Nat.zero_le _))⟩
  obtain ⟨lo, hi, hbox⟩ := exists_box_sampleWeight hker
    (hPD.smul hl) D.x₀
  set T := Finset.Icc lo hi with hT
  have hsupp : ∀ z ∉ T, D.slopes z = 0 ∧ D.loads z = 0 := fun z hz => by
    have h : sampleWeight D.χ (D.l • D.W.A) D.x₀ z = 0 :=
      hbox z (by simpa [hT] using hz)
    simp [ThinData.slopes, ThinData.loads, h]
  have hu : ∀ y, Measurable fun X => C.volt X y := fun y =>
    ExtE.measurable_family_resolvent hA hm C.κ₁ D.t (g := fun _ => D.datum)
      (fun _ => measurable_const) y
  have hvalue : Measurable C.value := ExtE.measurable_family_fluxValue hA D.F.U T hsupp hu
  refine ⟨hvalue, ?_, fun z =>
      ExtE.measurable_family_cost hA hm C.κ₁ D.F.U D.t (.flux D.slopes D.loads) z,
    fun k' z => ExtE.measurable_family_datumEnergy hA hm D.t (f₀ := fun _ => D.datum)
      (s := fun _ => D.datumSize k') hu (fun _ => measurable_const)
      (fun _ => measurable_const) z⟩
  -- the square integrability
  have hfin := finite_support_datum D
  set P := hfin.toFinset with hP
  have hP0 : ∀ x ∉ P, D.datum x = 0 := fun x hx => by
    by_contra h
    exact hx (hfin.mem_toFinset.2 h)
  obtain ⟨c₀, hc₀, hup⟩ := UnitPriceBounds.proof 4 c (by norm_num)
  set Z := T ∪ P.biUnion fun x => latticeBox k x.1 with hZ
  set N : (Fin 4 → ℤ) → ℝ := fun z =>
    √(vecNormSq (D.slopes z)) ^ 2 + currentNormSq (flatCurrent (n := n) (D.loads z)) with hN
  have hN0 : ∀ z, 0 ≤ N z := fun z => add_nonneg (sq_nonneg _) (WalkW5.currentNormSq_nonneg _)
  set K := 6 * (c * ∑ x ∈ P, D.datum x ^ 2) * (c₀ * ∑ z ∈ T, N z) with hK
  have hp : 1 ≤ c + c₀ := by linarith only [hc, hc₀]
  refine W8.memLp_two_of_sq_le hvalue
    (g := fun X => ENNReal.ofReal K * (∑ z ∈ Z, ENNReal.ofReal (C.weights X z)) ^ (c + c₀)) ?_ ?_
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_sum_weights_ne_top hset Z hp)
  filter_upwards [hC.networkField, hC.isSpeedMass] with X hF hM
  set H := C.weights X with hH
  set W := ∑ z ∈ Z, H z with hW
  have hH0 : ∀ z, 0 ≤ H z := fun z => zero_le_one.trans (hF.one_le_H z)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun z _ => hH0 z
  have hle : ∀ z ∈ Z, H z ≤ W := fun z hz => Finset.single_le_sum (fun z _ => hH0 z) hz
  have hU : 1 ≤ D.F.U := hF.one_le_U
  have ht : 1 ≤ D.t :=
    (Real.one_le_rpow hU (by norm_num [Exterior.alp])).trans hset.le_time
  have hb : ∀ z, unitPrice D.F.U (C.field X z) (cellFlatVolt (D.slopes z))
      (flatCurrent (D.loads z)) ≤ c₀ * H z ^ c₀ * N z := fun z =>
    (hup n D.F.U (H z) hU (hF.one_le_H z) _ (hF.regular z)).2.2.2 _ _ _ (Real.sqrt_nonneg _)
      (WalkW10.hasLipBound_cellFlatVolt _) (WalkW10.sum_flatCurrent _)
  have hzero : ∀ z ∉ T, unitPrice D.F.U (C.field X z) (cellFlatVolt (D.slopes z))
      (flatCurrent (D.loads z)) = 0 := fun z hz => by
    refine le_antisymm ((hb z).trans_eq ?_) (WalkW5.unitPrice_nonneg (hF.regular z).isNetwork
      (hF.regular z).isIrreducible _ _ (WalkW10.sum_flatCurrent _))
    have h0 : (flatCurrent (0 : Vec 4) : Terminal 4 n → ℝ) = 0 := by
      funext x; simp [flatCurrent, vecDot]
    have h1 : N z = 0 := by
      simp [hN, (hsupp z hz).1, (hsupp z hz).2, h0, vecNormSq, vecDot, currentNormSq]
    rw [h1, mul_zero]
  have hmain := sq_fluxValue_resolvent_le (by norm_num) ht hF hM hsupp hP0 hzero
  have hmass : ∑ x ∈ P, C.mass X x * D.datum x ^ 2 ≤
      (c * ∑ x ∈ P, D.datum x ^ 2) * W ^ c := by
    rw [mul_right_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hm0 : ∀ y, 0 ≤ C.mass X y := fun y => (contactArea_pos 4 n).le.trans (hM.area_le y)
    refine le_trans ?_ (hM.mass_le x.1 W fun z' hz' => hle z' (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, hx, hz'⟩)))
    exact Finset.single_le_sum (f := fun s => C.mass X (x.1, s)) (fun _ _ => hm0 _)
      (Finset.mem_univ x.2)
  have hprice : ∑ z ∈ T, unitPrice D.F.U (C.field X z) (cellFlatVolt (D.slopes z))
      (flatCurrent (D.loads z)) ≤ (c₀ * ∑ z ∈ T, N z) * W ^ c₀ := by
    rw [mul_right_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => (hb z).trans (mul_le_mul_of_nonneg_right ?_ (hN0 z))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH0 z)
      (hle z (Finset.mem_union_left _ hz)) (by linarith only [hc₀])) (by linarith only [hc₀])
  have hsq : C.value X ^ 2 ≤ K * W ^ (c + c₀) := by
    refine hmain.trans ?_
    have h1 : 0 ≤ ∑ z ∈ T, unitPrice D.F.U (C.field X z) (cellFlatVolt (D.slopes z))
        (flatCurrent (D.loads z)) := Finset.sum_nonneg fun z _ =>
      WalkW5.unitPrice_nonneg (hF.regular z).isNetwork (hF.regular z).isIrreducible _ _
        (WalkW10.sum_flatCurrent _)
    have h2 : 0 ≤ (c * ∑ x ∈ P, D.datum x ^ 2) * W ^ c :=
      mul_nonneg (mul_nonneg (by linarith only [hc])
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Real.rpow_nonneg hW0 _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hprice h1
      (mul_nonneg (by norm_num) h2)).trans_eq ?_
    rw [hK, Real.rpow_add_of_nonneg hW0 (by linarith only [hc]) (by linarith only [hc₀])]
    ring
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hc])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (mul_nonneg (by linarith only [hc₀])
    (Finset.sum_nonneg fun z _ => hN0 z))
  refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
  rw [ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_rpow_of_nonneg hW0 (by linarith only [hp]), hW,
    ENNReal.ofReal_sum_of_nonneg fun z _ => hH0 z]

end HDHC
