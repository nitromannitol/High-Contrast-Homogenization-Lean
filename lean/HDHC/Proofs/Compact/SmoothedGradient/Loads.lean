module

public import HDHC.Proofs.Compact.SmoothedGradient.Pairing
public import HDHC.Proofs.Compact.SmoothedGradient.Kernel
public import HDHC.Proofs.Compact.RadiusCovering.Cost

/-!
# The correction of the load of one test function

Helper for `SmoothedGradient.Stmt`: for the load `(0, σ Ψ w)` the family of `LowerLevelLoads` gives
a correction supported near the point, and on the good event its cost is at most `Λ / det L`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2

variable {d n : ℕ} {S : Type*}

/-- The constant of the cost. -/
noncomputable def costConst (d h : ℕ) : ℝ :=
  overlapConst d * (∑ i ∈ Finset.range (h + 1), (d : ℝ) ^ i) * ballVol d

theorem costConst_nonneg (hd : 1 ≤ d) (h : ℕ) : 0 ≤ costConst d h := by
  have := overlapConst_nonneg hd
  have := ballVol_nonneg d
  unfold costConst
  positivity

/-! ## Supports -/

theorem eLen_le_of_radius {A : Mat d} {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (hA : (r • A).det ≠ 0)
    (hA' : (a • A).det ≠ 0) (v : Vec d) : eLen ((r • A)⁻¹ *ᵥ v) ≤ eLen ((a • A)⁻¹ *ᵥ v) := by
  have hr : 0 < r := ha.trans_le har
  have h1 : (r • A)⁻¹ *ᵥ v = (a / r) • ((a • A)⁻¹ *ᵥ v) := by
    have h2 : (r • A) *ᵥ ((a / r) • ((a • A)⁻¹ *ᵥ v)) = v := by
      rw [mulVec_smul, smul_mulVec, smul_smul, div_mul_cancel₀ a hr.ne', ← smul_mulVec,
        mulVec_inv_mulVec hA']
    conv_lhs => rw [← h2]
    rw [inv_mulVec_mulVec hA]
  rw [h1, eLen_smul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (eLen_nonneg _) ((div_le_one hr).2 har)

/-- A patch of the lower level that meets the support of the load has its correction near the
point. -/
theorem patchCells_subset {A : Mat d} {a r Γ : ℝ} (ha : 0 < a) (har : a ≤ r) (hΓ : 1 ≤ Γ)
    (hA : (r • A).det ≠ 0) (hA' : (a • A).det ≠ 0) (x : Vec d) {k : Fin d → ℤ}
    (hk : ∃ y ∈ patch (a • A) k, y ∈ ellipsoid x ((1 : ℝ) • (r • A))) :
    patchCells (a • A) Γ k ⊆ cellsMeeting (ellipsoid x ((Γ + 3) • (r • A))) := by
  obtain ⟨y, hy, hyx⟩ := hk
  rintro z ⟨q, hq, hz⟩
  refine ⟨q, hq, ?_⟩
  have hΓ0 : 0 < Γ := lt_of_lt_of_le one_pos hΓ
  rw [mem_ellipsoid_smul_iff hA (by linarith)]
  rw [mem_ellipsoid_smul_iff hA' hΓ0] at hz
  rw [patch, mem_ellipsoid_smul_iff hA' two_pos] at hy
  rw [mem_ellipsoid_smul_iff hA one_pos] at hyx
  have h1 := (eLen_le_of_radius ha har hA hA' (intVec z + q - patchCenter (a • A) k)).trans_lt hz
  have h2 := (eLen_le_of_radius ha har hA hA' (y - patchCenter (a • A) k)).trans_lt hy
  have h3 : intVec z + q - x = (intVec z + q - patchCenter (a • A) k) -
      (y - patchCenter (a • A) k) + (y - x) := by abel
  have h4 := eLen_add_le ((r • A)⁻¹ *ᵥ (intVec z + q - patchCenter (a • A) k) -
    (r • A)⁻¹ *ᵥ (y - patchCenter (a • A) k)) ((r • A)⁻¹ *ᵥ (y - x))
  have h5 := eLen_sub_le ((r • A)⁻¹ *ᵥ (intVec z + q - patchCenter (a • A) k)) 0
    ((r • A)⁻¹ *ᵥ (y - patchCenter (a • A) k))
  rw [sub_zero, zero_sub, eLen_neg] at h5
  rw [h3, mulVec_add, mulVec_sub]
  linarith

/-! ## The overlap of the patches -/

theorem tsum_patch_le (hd : 1 ≤ d) {L : Mat d} (hL : L.det ≠ 0) {f : Vec d → ℝ≥0∞}
    (hf : Measurable f) {Λ : ℝ≥0∞} {Z : (Fin d → ℤ) → ℝ≥0∞}
    (hZ : ∀ k, (∃ y ∈ patch L k, f y ≠ 0) → Z k ≤ Λ) :
    ∑' k, Z k * ∫⁻ y in patch L k, f y ≤
      Λ * ENNReal.ofReal (overlapConst d) * ∫⁻ y, f y := by
  have hm : ∀ k, MeasurableSet (patch L k) := fun k => measurableSet_ellipsoid_smul hL two_pos _
  have h1 : ∀ k, Z k * ∫⁻ y in patch L k, f y ≤ Λ * ∫⁻ y in patch L k, f y := by
    intro k
    by_cases h : ∃ y ∈ patch L k, f y ≠ 0
    · exact mul_le_mul_left (hZ k h) _
    · have h2 : ∫⁻ y in patch L k, f y = 0 := by
        refine setLIntegral_eq_zero (hm k) fun y hy => ?_
        by_contra h3
        exact h ⟨y, hy, h3⟩
      rw [h2, mul_zero, mul_zero]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc]
  refine mul_le_mul_right ?_ _
  have h2 : ∑' k, ∫⁻ y in patch L k, f y =
      ∫⁻ y, ∑' k, (patch L k).indicator (fun _ => (1 : ℝ≥0∞)) y * f y := by
    rw [lintegral_tsum (f := fun k y => (patch L k).indicator (fun _ => (1 : ℝ≥0∞)) y * f y)
      fun k => ((measurable_const.indicator (hm k)).mul hf).aemeasurable]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator (hm k)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ patch L k
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  rw [h2, ← lintegral_const_mul _ hf]
  refine lintegral_mono fun y => ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (tsum_indicator_patch_le hd hL y) _

/-! ## The load -/

/-- The load `(0, σ Ψ w)`. -/
def testLoad (Ψ : Vec d → ℝ) (σ : ℝ) (w : Vec d) (y : Vec d) : BlockVec d := (0, (σ * Ψ y) • w)

theorem isLoadField_testLoad {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hs : HasCompactSupport Ψ)
    (σ : ℝ) (w : Vec d) (h : ℕ) : IsLoadField h (testLoad Ψ σ w) where
  contDiff := by
    have h1 : ContDiff ℝ h Ψ := hΨ.of_le (by exact_mod_cast le_top)
    have h2 : ContDiff ℝ h fun y => σ * Ψ y := contDiff_const.mul h1
    have h3 : ContDiff ℝ h fun y => (σ * Ψ y) • w := h2.smul contDiff_const
    exact contDiff_const.prodMk h3
  hasCompactSupport := by
    have h1 : testLoad Ψ σ w = (fun q => ((0 : Vec d), (σ * q) • w)) ∘ Ψ := rfl
    rw [h1]
    refine hs.comp_left ?_
    rw [mul_zero, zero_smul]
    rfl

theorem tsupport_testLoad_subset (Ψ : Vec d → ℝ) (σ : ℝ) (w : Vec d) :
    tsupport (testLoad Ψ σ w) ⊆ tsupport Ψ := by
  refine closure_mono fun y hy => ?_
  intro h
  exact hy (by simp [testLoad, h, Prod.zero_eq_mk])

/-- The derivatives of the load are those of `Ψ` in the direction `(0, σ w)`. -/
theorem coordDeriv_testLoad {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (σ : ℝ) (w : Vec d) (L : Mat d)
    {i : ℕ} (j : Fin i → Fin d) (y : Vec d) :
    coordDeriv L j (testLoad Ψ σ w) y = (0, (σ * coordDeriv L j Ψ y) • w) := by
  have h := coordDeriv_clm (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (((0 : Vec d), σ • w) : BlockVec d)) L j hΨ y
  have h1 : ∀ q : ℝ, (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (((0 : Vec d), σ • w) : BlockVec d)) q = (0, (σ * q) • w) := by
    intro q
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Prod.smul_mk, smul_zero,
      smul_smul, mul_comm]
  simp only [h1] at h
  exact h

/-! ## The bound of the cost -/

/-- The patch integrals of the load, weighted by `Z`. -/
theorem tsum_patchIntegral_testLoad_le (hd : 1 ≤ d) {La L : Mat d} {r Mφ Λz σ : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hsm : La = r • L) (hdet' : La.det ≠ 0) (hdet : 0 < L.det)
    {form : BlockVec d → ℝ} {w : Vec d} (hform : ∀ q : ℝ, form (0, q • w) = q ^ 2)
    (hσ : σ = 1 ∨ σ = -1) {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ellipsoid 0 1)
    {h : ℕ} (hM : ∀ i ≤ h, ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ Mφ) (x' : Vec d)
    {Z : (Fin d → ℤ) → ℝ≥0∞} (hΛz : 0 ≤ Λz)
    (hZ : ∀ k, (∃ y ∈ patch La k, y ∈ ellipsoid x' ((1 : ℝ) • L)) → Z k ≤ ENNReal.ofReal Λz) :
    ∑' k, Z k * patchIntegral form La h (testLoad (testFun φ L x') σ w) k ≤
      ENNReal.ofReal (Λz * costConst d h * Mφ ^ 2 / L.det) := by
  have hΨ : ContDiff ℝ ∞ (testFun φ L x') := contDiff_testFun hφ L x'
  have hsupp : tsupport (testFun φ L x') ⊆ ellipsoid x' ((1 : ℝ) • L) :=
    tsupport_testFun_subset hφs hdet.ne' x'
  set I : ℝ≥0∞ := ENNReal.ofReal ((L.det⁻¹ * Mφ) ^ 2 * (L.det * ballVol d)) with hI
  have hint : ∀ i ≤ h, ∀ j : Fin i → Fin d,
      ∑' k, Z k * ∫⁻ y in patch La k,
          ENNReal.ofReal (form (coordDeriv La j (testLoad (testFun φ L x') σ w) y)) ≤
        ENNReal.ofReal Λz * ENNReal.ofReal (overlapConst d) * I := by
    intro i hi' j
    have hform' : ∀ y, form (coordDeriv La j (testLoad (testFun φ L x') σ w) y) =
        (coordDeriv La j (testFun φ L x') y) ^ 2 := by
      intro y
      have h1 : σ ^ 2 = 1 := by rcases hσ with h' | h' <;> rw [h'] <;> norm_num
      rw [coordDeriv_testLoad hΨ, hform, mul_pow, h1, one_mul]
    simp only [hform']
    have hout : ∀ y, coordDeriv La j (testFun φ L x') y ≠ 0 → y ∈ tsupport (testFun φ L x') := by
      intro y hy
      by_contra hn'
      refine hy ?_
      have h1 : (fun q : Vec d => testFun φ L x' (y + La *ᵥ q)) =ᶠ[nhds 0] 0 := by
        have hc : Continuous fun q : Vec d => y + La *ᵥ q :=
          continuous_const.add (Matrix.mulVecLin La).continuous_of_finiteDimensional
        have h2 := notMem_tsupport_iff_eventuallyEq.1 hn'
        have h3 : Filter.Tendsto (fun q : Vec d => y + La *ᵥ q) (nhds 0) (nhds y) := by
          have := hc.tendsto 0
          rwa [mulVec_zero, add_zero] at this
        exact h2.comp_tendsto h3
      unfold coordDeriv
      rw [(h1.iteratedFDeriv ℝ i).eq_of_nhds]
      simp
    have hmeas : Measurable fun y =>
        ENNReal.ofReal ((coordDeriv La j (testFun φ L x') y) ^ 2) := by
      refine ((Continuous.pow ?_ 2).measurable).ennreal_ofReal
      exact continuous_coordDeriv La j hΨ
    refine (tsum_patch_le hd hdet' hmeas (Λ := ENNReal.ofReal Λz) (Z := Z)
      fun k hk => ?_).trans (mul_le_mul_right ?_ _)
    · obtain ⟨y, hy, hne⟩ := hk
      refine hZ k ⟨y, hy, hsupp (hout y fun h0 => hne ?_)⟩
      rw [h0]
      simp
    · have hE : MeasurableSet (ellipsoid x' ((1 : ℝ) • L)) :=
        measurableSet_ellipsoid_smul hdet.ne' one_pos x'
      have h1 : ∀ y, ENNReal.ofReal ((coordDeriv La j (testFun φ L x') y) ^ 2) ≤
          (ellipsoid x' ((1 : ℝ) • L)).indicator
            (fun _ => ENNReal.ofReal ((L.det⁻¹ * Mφ) ^ 2)) y := by
        intro y
        by_cases h0 : coordDeriv La j (testFun φ L x') y = 0
        · rw [h0]
          simp
        rw [Set.indicator_of_mem (hsupp (hout y h0))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := abs_coordDeriv_testFun_le hφ hdet (s := r) (M := Mφ) hr0 hr1 j (hM i hi') x' y
        rw [← hsm] at h2
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rwa [sq_abs] at h3
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_indicator_const hE, volume_ellipsoid_smul_det x' hdet zero_le_one, one_pow,
        one_mul, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have h1 : ∑' k, Z k * patchIntegral form La h (testLoad (testFun φ L x') σ w) k =
      ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d,
        ∑' k, Z k * ∫⁻ y in patch La k,
          ENNReal.ofReal (form (coordDeriv La j (testLoad (testFun φ L x') σ w) y)) := by
    have h2 : ∀ k, Z k * patchIntegral form La h (testLoad (testFun φ L x') σ w) k =
        ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d, Z k * ∫⁻ y in patch La k,
          ENNReal.ofReal (form (coordDeriv La j (testLoad (testFun φ L x') σ w) y)) := by
      intro k
      unfold patchIntegral
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [tsum_congr h2, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact Finset.sum_congr rfl fun i _ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  rw [h1]
  refine (Finset.sum_le_sum fun i hi' => Finset.sum_le_sum fun j _ =>
    hint i (by rw [Finset.mem_range] at hi'; omega) j).trans (le_of_eq ?_)
  have hov := overlapConst_nonneg hd
  have hV := ballVol_nonneg d
  have h2 : ∑ i ∈ Finset.range (h + 1), ∑ _j : Fin i → Fin d,
        (ENNReal.ofReal Λz * ENNReal.ofReal (overlapConst d) * I) =
      ENNReal.ofReal (∑ i ∈ Finset.range (h + 1), (d : ℝ) ^ i) *
        (ENNReal.ofReal Λz * ENNReal.ofReal (overlapConst d) * I) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_pow (Nat.cast_nonneg d),
      ENNReal.ofReal_natCast, Nat.cast_pow]
  rw [h2, hI, ← ENNReal.ofReal_mul hΛz, ← ENNReal.ofReal_mul (mul_nonneg hΛz hov),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => by positivity)]
  congr 1
  unfold costConst
  field_simp

/-- A part of the cost, for a load with no volt component. -/
theorem sum_le_massCost [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
    {m : Contact d n → ℝ} {t : ℝ} (ht : 0 < t) {x : Sample d S} (hm : ∀ y, 0 ≤ m y)
    (hn : ∀ z, IsNetwork (F.field x z)) (hi : ∀ z, IsIrreducible (F.field x z))
    {b : Vec d → BlockVec d} (hb : ∀ q, (b q).1 = 0) {y : Contact d n → ℝ}
    {c : (Fin d → ℤ) → Terminal d n → ℝ} (hc : ∀ z, IsZeroTotal (c z))
    (N : Finset (Fin d → ℤ)) :
    ENNReal.ofReal (∑ z ∈ N, unitPrice F.U (F.field x z) (cellVolt y z)
          (flatCurrent (b (intVec z)).2 + c z) +
        t⁻¹ * ∑ z ∈ N, faceSum z (fun x' => m x' * y x' ^ 2)) ≤
      massCost V F m t 0 x b y c := by
  have h0P : ∀ z, 0 ≤ unitPrice F.U (F.field x z) (cellVolt y z)
      (flatCurrent (b (intVec z)).2 + c z) := fun z =>
    unitPrice_nonneg (hn z) (hi z) _ _ (isZeroTotal_add' (sum_flatCurrent _) (hc z))
  have h0T : ∀ z, 0 ≤ t⁻¹ * faceSum z (fun x' => m x' * y x' ^ 2) := fun z =>
    mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun q _ => mul_nonneg (hm _) (sq_nonneg _))
  have hterm : ∀ z, ENNReal.ofReal (unitPrice F.U (F.field x z) (cellVolt y z)
        (flatCurrent (b (intVec z)).2 + c z) + t⁻¹ * faceSum z (fun x' => m x' * y x' ^ 2)) =
      ENNReal.ofReal (V.weight (x z) ^ (0 : ℝ)) *
        (loadPrice F x b y c z +
          ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2)) := by
    intro z
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add (h0P z) (h0T z)]
    have h1 : cellFlatVolt (n := n) (b (intVec z)).1 = 0 := by
      rw [hb]
      funext q
      simp [cellFlatVolt, vecDot]
    unfold loadPrice
    rw [h1, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun z _ =>
    add_nonneg (h0P z) (h0T z), Finset.sum_congr rfl fun z _ => hterm z]
  exact ENNReal.sum_le_tsum N

theorem sum_cost_le [MeasurableSpace S] (hd : 1 ≤ d) {V : CellEnv d S} {F W : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {t Γ a r Λz Mφ σ : ℝ} {h : ℕ} {Y : LoadFamily d n S}
    {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞} {x : Sample d S} (ht : 0 < t) (hΓ : 1 ≤ Γ)
    (ha : 0 < a) (har : a ≤ r) (hΛz : 0 ≤ Λz) (hσ : σ = 1 ∨ σ = -1)
    (hm : ∀ y, 0 ≤ m x y) (hn : ∀ z, IsNetwork (F.field x z))
    (hi : ∀ z, IsIrreducible (F.field x z))
    (hdet : 0 < (r • W.A).det) (hdet' : (a • W.A).det ≠ 0)
    (hcorr : ∀ k b, IsLoadField h b →
      IsCorrection (patchCells (a • W.A) Γ k) (Y.volt k b x) (Y.current k b x))
    (hzero : ∀ k b, IsLoadField h b → Disjoint (patch (a • W.A) k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0)
    (hbound : ∀ b, IsLoadField h b →
      massCost V F (m x) t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤
        ∑' k, Z k x * patchIntegral W.form (a • W.A) h b k)
    (x' : Vec d)
    (hZ : ∀ k, (∃ y ∈ patch (a • W.A) k, y ∈ ellipsoid x' ((1 : ℝ) • (r • W.A))) →
      Z k x ≤ ENNReal.ofReal Λz)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ellipsoid 0 1)
    (hM : ∀ i ≤ h, ∀ u, ‖iteratedFDeriv ℝ i φ u‖ ≤ Mφ) {w : Vec d}
    (hform : ∀ q : ℝ, W.form (0, q • w) = q ^ 2) (N : Finset (Fin d → ℤ))
    (hN : ∀ z ∈ cellsMeeting (ellipsoid x' ((Γ + 3) • (r • W.A))), z ∈ N) :
    let b := testLoad (testFun φ (r • W.A) x') σ w
    IsCorrection (N : Set (Fin d → ℤ)) (Y.sumVolt b x) (Y.sumCurrent b x) ∧
      ∑ z ∈ N, unitPrice F.U (F.field x z) (cellVolt (Y.sumVolt b x) z)
            (flatCurrent ((σ * testFun φ (r • W.A) x' (intVec z)) • w) + Y.sumCurrent b x z) +
          t⁻¹ * ∑ z ∈ N, faceSum z (fun x'' => m x x'' * Y.sumVolt b x x'' ^ 2) ≤
        Λz * costConst d h * Mφ ^ 2 / (r • W.A).det := by
  classical
  intro b
  have hr : 0 < r := ha.trans_le har
  have hb : IsLoadField h b :=
    isLoadField_testLoad (contDiff_testFun hφ _ x')
      (hasCompactSupport_testFun hφs hdet.ne' x') σ w h
  have hsupp : tsupport (testFun φ (r • W.A) x') ⊆ ellipsoid x' ((1 : ℝ) • (r • W.A)) :=
    tsupport_testFun_subset hφs hdet.ne' x'
  have hbsupp : tsupport b ⊆ ellipsoid x' ((1 : ℝ) • (r • W.A)) :=
    (tsupport_testLoad_subset _ σ w).trans hsupp
  -- the patches that matter
  have hbsupp' : tsupport b ⊆ ellipsoid x' ((r / a) • (a • W.A)) := by
    have h1 : (r / a) • (a • W.A) = (1 : ℝ) • (r • W.A) := by
      rw [one_smul, smul_smul, div_mul_cancel₀ r ha.ne']
    rw [h1]
    exact hbsupp
  have hfin : {k : Fin d → ℤ | ¬ Disjoint (patch (a • W.A) k) (tsupport b)}.Finite :=
    finite_patches hd hdet' x' (div_pos hr ha) hbsupp'
  have hzeroT : ∀ k ∉ hfin.toFinset, Y.volt k b x = 0 ∧ Y.current k b x = 0 := by
    intro k hk
    refine hzero k b hb ?_
    by_contra h'
    exact hk (hfin.mem_toFinset.2 h')
  have hvolt : Y.sumVolt b x = (1 : ℝ) • ∑ k ∈ hfin.toFinset, Y.volt k b x := by
    funext y
    rw [one_smul, Finset.sum_apply]
    exact tsum_eq_sum fun k hk => by rw [(hzeroT k hk).1]; rfl
  have hcur : Y.sumCurrent b x = (1 : ℝ) • ∑ k ∈ hfin.toFinset, Y.current k b x := by
    funext z a'
    rw [one_smul, Finset.sum_apply, Finset.sum_apply]
    exact tsum_eq_sum fun k hk => by rw [(hzeroT k hk).2]; rfl
  have hcorN : IsCorrection (N : Set (Fin d → ℤ)) (Y.sumVolt b x) (Y.sumCurrent b x) := by
    rw [hvolt, hcur]
    refine isCorrection_smul_sum hfin.toFinset 1 fun k hk => (hcorr k b hb).mono ?_
    have h1 := hfin.mem_toFinset.1 hk
    obtain ⟨y, hy, hyb⟩ := Set.not_disjoint_iff.1 h1
    intro z hz
    exact Finset.mem_coe.2 (hN z (patchCells_subset ha har hΓ hdet.ne' hdet' x'
      ⟨y, hy, hbsupp hyb⟩ hz))
  refine ⟨hcorN, ?_⟩
  have hsm : a • W.A = (a / r) • (r • W.A) := by
    rw [smul_smul, div_mul_cancel₀ a hr.ne']
  have htotal := tsum_patchIntegral_testLoad_le hd (La := a • W.A) (L := r • W.A) (r := a / r)
    (div_pos ha hr).le ((div_le_one hr).2 har) hsm hdet' hdet hform hσ hφ hφs hM x'
    (Z := fun k => Z k x) hΛz hZ
  have hcost := (hbound b hb).trans htotal
  have h2 := sum_le_massCost (V := V) (F := F) (b := b) (y := Y.sumVolt b x) ht hm hn hi
    (fun _ => rfl) hcorN.isCurrentField.1 N
  have hC : 0 ≤ Λz * costConst d h * Mφ ^ 2 / (r • W.A).det :=
    div_nonneg (mul_nonneg (mul_nonneg hΛz (costConst_nonneg hd h)) (sq_nonneg _)) hdet.le
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 (h2.trans hcost)

end HDHC.CompactK10
