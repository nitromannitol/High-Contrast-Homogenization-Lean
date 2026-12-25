module

public import HDHC.Proofs.Compact.LocalMinimizer.Space
public import HDHC.Proofs.Compact.PreliminaryMoments.Coordinates
public import HDHC.Defs.Compact.Patches

/-!
# Loads at a lower level: the patches that meet the support of the load

Helpers for `PreliminaryMoments.Stmt`, of use wherever the loads of `LowerLevelLoads` are cutoffs at
a larger radius: the patches of size `L` that meet a set inside the ellipsoid of `P`, with `P⁻¹ L`
bounded, are finitely many, their total volume is bounded by that of the ellipsoid, and the
corrections add to one correction near it. The file also has the scaling of the form `𝒢` in the
load, the bound of the patch integrals of `θ b`, the minimum in terms of a load family, and the
comparison of the cost with `massCost`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.LocalMin

variable {d n : ℕ}

variable {d n : ℕ}

theorem meanForm_smul_load (T Km : Mat d) (t : ℝ) (p q : Vec d) :
    meanForm T Km (t • p) (t • q) = t ^ 2 * meanForm T Km p q := by
  have h : t • q - Km *ᵥ (t • p) = t • (q - Km *ᵥ p) := by rw [mulVec_smul, smul_sub]
  rw [meanForm, meanForm, h]
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem form_smul {S : Type*} (F : Level d n S) (t : ℝ) (b : BlockVec d) :
    F.form (t • b) = t ^ 2 * F.form b := by
  rw [Level.form, Level.form, Prod.smul_fst, Prod.smul_snd, meanForm_smul_load, mul_div_assoc]

/-- The integrals of the derivatives of `θ b` over a set. -/
theorem sum_lintegral_le {S : Type*} (F : Level d n S) {L : Mat d} {h : ℕ}
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ ∞ θ) (b : BlockVec d) (D : Set (Vec d)) {B M : ℝ}
    (hM : 1 ≤ M) (hb : 0 ≤ F.form b) (hbB : F.form b ≤ B)
    (hder : ∀ i ≤ h, ∀ (j : Fin i → Fin d) x, |coordDeriv L j θ x| ≤ M ^ i) :
    ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d,
        ∫⁻ x in D, ENNReal.ofReal (F.form (coordDeriv L j (fun y => θ y • b) x)) ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range (h + 1), (d : ℝ) ^ i) * ((M ^ h) ^ 2 * B)) *
        volume D := by
  have hB : 0 ≤ (M ^ h) ^ 2 * B := mul_nonneg (sq_nonneg _) (hb.trans hbB)
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg d) i) hB, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ∀ j : Fin i → Fin d,
      ∫⁻ x in D, ENNReal.ofReal (F.form (coordDeriv L j (fun y => θ y • b) x)) ≤
        ENNReal.ofReal ((M ^ h) ^ 2 * B) * volume D := by
    intro j
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    rw [coordDeriv_smul_const L hθ, form_smul]
    refine mul_le_mul ?_ hbB hb (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hder i hih j x).trans (pow_le_pow_right₀ hM hih)) 2
  refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg d) i),
    ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast, Nat.cast_pow, mul_assoc]


theorem sqrt_vecNormSq_smul {t : ℝ} (ht : 0 ≤ t) (w : Vec d) :
    √(vecNormSq (t • w)) = t * √(vecNormSq w) := by
  simp only [sqrt_vecNormSq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

theorem sqrt_vecNormSq_lt_one {w : Vec d} (hw : vecNormSq w < 1) : √(vecNormSq w) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact hw

theorem patchMesh_pos (hd : 1 ≤ d) : 0 < patchMesh d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold patchMesh
  positivity

theorem patchMesh_mul (hd : 1 ≤ d) : patchMesh d * (√d / 2) = 1 / 8 := by
  have : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rw [patchMesh]
  field_simp
  norm_num

theorem volume_patch (L : Mat d) (k : Fin d → ℤ) :
    volume (patch L k) =
      ENNReal.ofReal |((2 : ℝ) • L).det| * volume {w : Vec d | vecNormSq w < 1} :=
  volume_ellipsoid _ _

theorem measurableSet_patch {L : Mat d} (hL : L.det ≠ 0) (k : Fin d → ℤ) :
    MeasurableSet (patch L k) := by
  have e1 : patch L k = (fun y => -patchCenter L k + y) ⁻¹'
      (Matrix.toLin' ((2 : ℝ) • L) '' {w | vecNormSq w < 1}) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by simp [Matrix.toLin'_apply, smul_mulVec]⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw, ?_⟩
      rw [Matrix.toLin'_apply] at h
      rw [h, add_neg_cancel_left]
  have hdet2 : ((2 : ℝ) • L).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hL
  have hinj : Function.Injective (Matrix.toLin' ((2 : ℝ) • L)) :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet2.isUnit)
  have ho : MeasurableSet {w : Vec d | vecNormSq w < 1} := by
    refine (isOpen_lt ?_ continuous_const).measurableSet
    change Continuous fun w : Vec d => ∑ i, w i * w i
    fun_prop
  rw [e1]
  exact (ho.image_of_continuousOn_injOn
    (LinearMap.continuous_of_finiteDimensional _).continuousOn
    hinj.injOn).preimage (measurable_const_add _)

/-- The centre of a patch that meets a subset of the ellipsoid of `P`. -/
theorem exists_patchCenter_eq {L P Mm : Mat d} (hLM : P * Mm = L) {m : ℝ} (hm : 0 ≤ m)
    (hMv : ∀ w : Vec d, √(vecNormSq (Mm *ᵥ w)) ≤ m * √(vecNormSq w)) {x₀ : Vec d}
    {D : Set (Vec d)} (hD : D ⊆ ellipsoid x₀ P) {k : Fin d → ℤ} (hk : ¬Disjoint (patch L k) D) :
    ∃ ξ : Vec d, √(vecNormSq ξ) ≤ 1 + 2 * m ∧ patchCenter L k = x₀ + P *ᵥ ξ := by
  obtain ⟨y, hy1, hy2⟩ := Set.not_disjoint_iff.1 hk
  obtain ⟨w₁, hw₁, e1⟩ := hy1
  obtain ⟨w₀, hw₀, e0⟩ := hD hy2
  refine ⟨w₀ + (2 : ℝ) • (Mm *ᵥ (-w₁)), ?_, ?_⟩
  · refine (sqrt_vecNormSq_add_le _ _).trans (add_le_add (sqrt_vecNormSq_lt_one hw₀).le ?_)
    rw [sqrt_vecNormSq_smul zero_le_two]
    refine mul_le_mul_of_nonneg_left ((hMv _).trans ?_) zero_le_two
    refine mul_le_of_le_one_right hm ?_
    have e3 : vecNormSq (-w₁) = vecNormSq w₁ := by
      simp [vecNormSq, vecDot]
    rw [e3]
    exact (sqrt_vecNormSq_lt_one hw₁).le
  · have e2 : patchCenter L k = y - ((2 : ℝ) • L) *ᵥ w₁ := by rw [e1, add_sub_cancel_right]
    have e4 : P *ᵥ ((2 : ℝ) • (Mm *ᵥ (-w₁))) = -(((2 : ℝ) • L) *ᵥ w₁) := by
      rw [mulVec_smul, mulVec_mulVec, hLM, mulVec_neg, smul_neg, smul_mulVec]
    rw [e2, e0, mulVec_add, e4, ← add_assoc, sub_eq_add_neg]

/-- The patches that meet a subset of the ellipsoid of `P`: they are finitely many, their cells
lie near the ellipsoid, and their total volume is bounded. -/
theorem exists_patches (hd : 1 ≤ d) {L P Mm : Mat d} (hLM : P * Mm = L) {m Γ : ℝ} (hm : 1 ≤ m)
    (hΓ : 1 ≤ Γ) (hMv : ∀ w : Vec d, √(vecNormSq (Mm *ᵥ w)) ≤ m * √(vecNormSq w))
    (hL : L.det ≠ 0) (x₀ : Vec d) {D : Set (Vec d)} (hD : D ⊆ ellipsoid x₀ P) :
    ∃ T : Finset (Fin d → ℤ), (∀ k ∉ T, Disjoint (patch L k) D) ∧
      (∀ k ∈ T, patchCells L Γ k ⊆ cellsMeeting (ellipsoid x₀ ((4 * Γ * m) • P))) ∧
      (T.card : ℝ≥0∞) *
          (ENNReal.ofReal |((2 : ℝ) • L).det| * volume {w : Vec d | vecNormSq w < 1}) ≤
        ENNReal.ofReal ((2 / patchMesh d) ^ d * (4 * m) ^ d *
            (volume {w : Vec d | vecNormSq w < 1}).toReal) * volume (ellipsoid x₀ P) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hϱ := patchMesh_pos hd
  have hLw : ∀ w : Vec d, L *ᵥ w = P *ᵥ (Mm *ᵥ w) := fun w => by rw [mulVec_mulVec, hLM]
  set T : Set (Fin d → ℤ) := {k | ¬Disjoint (patch L k) D} with hTdef
  have hcenter : ∀ k ∈ T, ∃ ξ : Vec d, √(vecNormSq ξ) ≤ 1 + 2 * m ∧
      patchCenter L k = x₀ + P *ᵥ ξ := fun k hk => exists_patchCenter_eq hLM hm0 hMv hD hk
  set Tm : Mat d := patchMesh d • L with hTm
  have hdetT : Tm.det ≠ 0 := by
    rw [hTm, det_smul]
    exact mul_ne_zero (pow_ne_zero _ hϱ.ne') hL
  set E' : Set (Vec d) := ellipsoid x₀ ((4 * m) • P) with hE'
  have hcount : ∀ t : Finset (Fin d → ℤ), (∀ k ∈ t, k ∈ T) →
      (t.card : ℝ≥0∞) * ENNReal.ofReal |Tm.det| ≤ volume E' := by
    intro t ht
    refine card_mul_det_le t Tm 0 fun k hk u hu => ?_
    obtain ⟨ξ, hξ, e2⟩ := hcenter k (ht k hk)
    have e3 : (0 : Vec d) + Tm *ᵥ (intVec k + u) =
        x₀ + P *ᵥ (ξ + patchMesh d • (Mm *ᵥ u)) := by
      have e4 : Tm *ᵥ intVec k = patchCenter L k := smul_mulVec _ _ _
      have e5 : Tm *ᵥ u = P *ᵥ (patchMesh d • (Mm *ᵥ u)) := by
        rw [mulVec_smul, ← hLw, hTm, smul_mulVec]
      rw [zero_add, mulVec_add, e4, e5, e2, mulVec_add, add_assoc]
    rw [e3]
    refine add_mulVec_mem_ellipsoid x₀ _ ((sqrt_vecNormSq_add_le _ _).trans_lt ?_)
    rw [sqrt_vecNormSq_smul hϱ.le]
    have h1 : patchMesh d * √(vecNormSq (Mm *ᵥ u)) ≤ m / 8 := by
      refine (mul_le_mul_of_nonneg_left ((hMv u).trans (mul_le_mul_of_nonneg_left
        (sqrt_vecNormSq_le_of_mem_halfCell hu) hm0)) hϱ.le).trans_eq ?_
      rw [mul_left_comm, patchMesh_mul hd, mul_one_div]
    linarith
  have hTfin : T.Finite := by
    by_contra hinf
    have ha : ENNReal.ofReal |Tm.det| ≠ 0 := (ENNReal.ofReal_pos.2 (abs_pos.2 hdetT)).ne'
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt ha (volume_ellipsoid_ne_top x₀ ((4 * m) • P))
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have := hcount t fun k hk => ht hk
    rw [htc] at this
    exact absurd (hN.trans_le this) (lt_irrefl _)
  refine ⟨hTfin.toFinset, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · by_contra h
    exact hk (hTfin.mem_toFinset.2 h)
  · rintro z ⟨y, hy, w, hw, e1⟩
    obtain ⟨ξ, hξ, e2⟩ := hcenter k (hTfin.mem_toFinset.1 hk)
    refine ⟨y, hy, ?_⟩
    have e3 : intVec z + y = x₀ + P *ᵥ (ξ + Γ • (Mm *ᵥ w)) := by
      have e5 : (Γ • L) *ᵥ w = P *ᵥ (Γ • (Mm *ᵥ w)) := by
        rw [mulVec_smul, ← hLw, smul_mulVec]
      rw [e1, e2, e5, mulVec_add, add_assoc]
    rw [e3]
    refine add_mulVec_mem_ellipsoid x₀ _ ((sqrt_vecNormSq_add_le _ _).trans_lt ?_)
    rw [sqrt_vecNormSq_smul (zero_le_one.trans hΓ)]
    have h1 : Γ * √(vecNormSq (Mm *ᵥ w)) < Γ * m :=
      mul_lt_mul_of_pos_left ((hMv w).trans_lt
        (mul_lt_of_lt_one_right (zero_lt_one.trans_le hm) (sqrt_vecNormSq_lt_one hw)))
        (zero_lt_one.trans_le hΓ)
    have h4 : 1 ≤ Γ * m := one_le_mul_of_one_le_of_one_le hΓ hm
    have h5 : m ≤ Γ * m := le_mul_of_one_le_left hm0 hΓ
    linarith
  · set bv : ℝ := (volume {w : Vec d | vecNormSq w < 1}).toReal with hbv
    have hbvt : volume {w : Vec d | vecNormSq w < 1} = ENNReal.ofReal bv :=
      (ENNReal.ofReal_toReal isBounded_unitBall.measure_lt_top.ne).symm
    have h1 : |((2 : ℝ) • L).det| = (2 / patchMesh d) ^ d * |Tm.det| := by
      have h2 : (2 : ℝ) • L = (2 / patchMesh d) • Tm := by
        rw [hTm, smul_smul, div_mul_cancel₀ _ hϱ.ne']
      rw [h2, det_smul, Fintype.card_fin, abs_mul,
        abs_of_nonneg (pow_nonneg (div_nonneg zero_le_two hϱ.le) d)]
    have h3 := hcount hTfin.toFinset fun k hk => hTfin.mem_toFinset.1 hk
    rw [hE', volume_ellipsoid_radius x₀ x₀ P (by linarith : 0 ≤ 4 * m)] at h3
    have h4 : 0 ≤ (2 / patchMesh d) ^ d := pow_nonneg (div_nonneg zero_le_two hϱ.le) d
    have h5 : 0 ≤ (4 * m) ^ d := pow_nonneg (by linarith) d
    rw [hbvt, h1, ENNReal.ofReal_mul h4, ENNReal.ofReal_mul (mul_nonneg h4 h5),
      ENNReal.ofReal_mul h4]
    calc (hTfin.toFinset.card : ℝ≥0∞) *
          (ENNReal.ofReal ((2 / patchMesh d) ^ d) * ENNReal.ofReal |Tm.det| * ENNReal.ofReal bv)
        = ENNReal.ofReal ((2 / patchMesh d) ^ d) * ENNReal.ofReal bv *
            ((hTfin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal |Tm.det|) := by ring
      _ ≤ ENNReal.ofReal ((2 / patchMesh d) ^ d) * ENNReal.ofReal bv *
            (ENNReal.ofReal ((4 * m) ^ d) * volume (ellipsoid x₀ P)) :=
          mul_le_mul_right h3 _
      _ = _ := by ring

/-- The patch integrals of a load `θ b` vanish on the patches that do not meet its support. -/
theorem patchIntegral_eq_zero {S : Type*} (F : Level d n S) {L : Mat d} (hL : L.det ≠ 0) {h : ℕ}
    {b' : Vec d → BlockVec d} {k : Fin d → ℤ} (hk : Disjoint (patch L k) (tsupport b')) :
    patchIntegral F.form L h b' k = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  refine (setLIntegral_congr_fun (measurableSet_patch hL k) fun x hx => ?_).trans lintegral_zero
  have h0 : coordDeriv L j b' x = 0 :=
    coordDeriv_eq_zero_of_notMem_tsupport L j fun h' => Set.disjoint_left.1 hk hx h'
  have h1 : F.form (0 : BlockVec d) = 0 := by
    have := form_smul F 0 (0 : BlockVec d)
    rwa [zero_smul, zero_pow two_ne_zero, zero_mul] at this
  simp only [h0, h1, ENNReal.ofReal_zero]

/-- The minimum is at most the cost of the sum of the corrections of finitely many patches. -/
theorem localMin_le_of_loadFamily {S : Type*} {L : Mat d} {Γ₂ : ℝ} {h : ℕ}
    {Y : LoadFamily d n S}
    (F : Level d n S) {x : Sample d S} {r Γ : ℝ} {x₀ : Vec d} {θ : Vec d → ℝ} {b : BlockVec d}
    (T : Finset (Fin d → ℤ))
    (hcells : ∀ k ∈ T, patchCells L Γ₂ k ⊆ cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A)))
    (hcor : ∀ k b', IsLoadField h b' →
      IsCorrection (patchCells L Γ₂ k) (Y.volt k b' x) (Y.current k b' x))
    (hzero : ∀ k b', IsLoadField h b' → Disjoint (patch L k) (tsupport b') →
      Y.volt k b' x = 0 ∧ Y.current k b' x = 0)
    (hload : IsLoadField h fun y => θ y • b)
    (hT : ∀ k ∉ T, Disjoint (patch L k) (tsupport fun y => θ y • b)) :
    localMin F x r x₀ θ b Γ ≤ (volume (ellipsoid x₀ (r • F.A)))⁻¹ *
      loadCost F x (F.U * r ^ 2)⁻¹ (fun y => θ y • b) (Y.sumVolt (fun y => θ y • b) x)
        (Y.sumCurrent (fun y => θ y • b) x) := by
  set b' : Vec d → BlockVec d := fun y => θ y • b with hb'
  have hfin := finite_cellsMeeting x₀ ((Γ * r) • F.A)
  set Zf := hfin.toFinset with hZf
  have hZ : (Zf : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A)) :=
    hfin.coe_toFinset
  have hmem : ∑ k ∈ T, (Y.volt k b' x, Y.current k b' x) ∈ corrections Zf n := by
    refine Submodule.sum_mem _ fun k hk => ?_
    exact (hcor k b' hload).mono (hZ ▸ hcells k hk)
  have hv : Y.sumVolt b' x = ∑ k ∈ T, Y.volt k b' x := by
    funext y
    rw [Finset.sum_apply, LoadFamily.sumVolt, tsum_eq_sum (s := T) fun k hk => ?_]
    rw [(hzero k b' hload (hT k hk)).1, Pi.zero_apply]
  have hc : Y.sumCurrent b' x = ∑ k ∈ T, Y.current k b' x := by
    funext z a
    rw [Finset.sum_apply, Finset.sum_apply, LoadFamily.sumCurrent,
      tsum_eq_sum (s := T) fun k hk => ?_]
    rw [(hzero k b' hload (hT k hk)).2, Pi.zero_apply, Pi.zero_apply]
  have hcorr : IsCorrection (cellsMeeting (ellipsoid x₀ ((Γ * r) • F.A))) (Y.sumVolt b' x)
      (Y.sumCurrent b' x) := by
    have h : IsCorrection (Zf : Set (Fin d → ℤ))
        (∑ k ∈ T, (Y.volt k b' x, Y.current k b' x)).1
        (∑ k ∈ T, (Y.volt k b' x, Y.current k b' x)).2 := hmem
    rw [Prod.fst_sum, Prod.snd_sum, hZ] at h
    rw [hv, hc]
    exact h
  rw [localMin]
  refine mul_le_mul_right ?_ _
  exact iInf_le_of_le (Y.sumVolt b' x) (iInf_le_of_le (Y.sumCurrent b' x) (iInf_le _ hcorr))

/-- The cost with the area term is at most twice the cost with the mass, at the time `s⁻¹`. -/
theorem loadCost_le_two_massCost {S : Type*} [MeasurableSpace S] (V : CellEnv d S)
    (F : Level d n S) {m : Contact d n → ℝ} (hm : ∀ y, contactArea d n ≤ m y) {t : ℝ}
    (ht : 0 < t) (x : Sample d S) (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) :
    loadCost F x t⁻¹ b y h ≤ 2 * massCost V F m t 0 x b y h := by
  have hm0 : ∀ z, 0 ≤ faceSum z fun y' => m y' * y y' ^ 2 := fun z =>
    Finset.sum_nonneg fun p _ => mul_nonneg ((contactArea_pos d n).le.trans (hm _)) (sq_nonneg _)
  have hti : 0 ≤ t⁻¹ := (inv_pos.2 ht).le
  have h1 : massCost V F m t 0 x b y h = ∑' z, loadPrice F x b y h z +
      ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun y' => m y' * y y' ^ 2) := by
    rw [massCost, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun z => ?_
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul hti]
  rw [h1, loadCost, mul_add]
  refine add_le_add (le_mul_of_one_le_left zero_le one_le_two) ?_
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_mul_right (tsum_areaNormSq_le y m hm) _

end HDHC.LocalMin
