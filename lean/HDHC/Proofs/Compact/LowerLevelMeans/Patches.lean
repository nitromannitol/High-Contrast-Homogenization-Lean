module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.EllipsoidCells

/-!
# The smooth load of a kernel, its patches and its cells

For `LowerLevelMeans` and `LowerLevelFields`: the load `w ↦ V⁻¹ χ(L⁻¹(y - w)) b₁`, its derivatives
in the coordinates of a shorter matrix, the sum of its patch integrals, and the number of cells of
the patches that meet its support.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK12

variable {d : ℕ}

/-- The kernel at the matrix `L` as a function of the point; at the centers of the cells it is
`sampleWeight χ L y`. -/
noncomputable def weightFn (χ : Vec d → ℝ) (L : Mat d) (y w : Vec d) : ℝ :=
  L.det⁻¹ * χ (L⁻¹ *ᵥ (y - w))

theorem weightFn_intVec (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) (z : Fin d → ℤ) :
    weightFn χ L y (intVec z) = sampleWeight χ L y z := rfl

theorem contDiff_weightFn {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : Mat d) (y : Vec d) :
    ContDiff ℝ ∞ (weightFn χ L y) := by
  have h : ContDiff ℝ ∞ fun w : Vec d => L⁻¹ *ᵥ (y - w) := by
    have e : (fun w : Vec d => L⁻¹ *ᵥ (y - w)) =
        fun w => LinearMap.toContinuousLinearMap (Matrix.toLin' L⁻¹) (y - w) := rfl
    rw [e]
    exact (ContinuousLinearMap.contDiff _).comp (contDiff_const.sub contDiff_id)
  exact contDiff_const.mul (hχ.comp h)

theorem continuous_mulVec_sub (M : Mat d) (y : Vec d) : Continuous fun w => M *ᵥ (y - w) :=
  (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' M)).comp
    (continuous_const.sub continuous_id)

theorem tsupport_weightFn_preimage (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) :
    tsupport (weightFn χ L y) ⊆ (fun w => L⁻¹ *ᵥ (y - w)) ⁻¹' tsupport χ := by
  refine closure_minimal (fun w hw => subset_tsupport χ fun h => hw ?_)
    ((isClosed_tsupport χ).preimage (continuous_mulVec_sub _ _))
  rw [weightFn, h, mul_zero]

theorem tsupport_weightFn_subset {χ : Vec d → ℝ} (hχ : tsupport χ ⊆ ellipsoid 0 1) {L : Mat d}
    (hL : L.PosDef) (y : Vec d) : tsupport (weightFn χ L y) ⊆ ellipsoid y L := by
  intro w hw
  obtain ⟨v, hv, he⟩ := hχ (tsupport_weightFn_preimage χ L y hw)
  rw [zero_add, one_mulVec] at he
  refine ⟨-v, by simpa [vecNormSq, vecDot] using hv, ?_⟩
  rw [mulVec_neg, ← he, mulVec_mulVec, mul_nonsing_inv _ hL.det_pos.ne'.isUnit, one_mulVec]
  abel

theorem hasCompactSupport_weightFn {χ : Vec d → ℝ} (hc : HasCompactSupport χ) {L : Mat d}
    (hL : L.PosDef) (y : Vec d) : HasCompactSupport (weightFn χ L y) := by
  have hK : IsCompact ((fun v => y - L *ᵥ v) '' tsupport χ) :=
    hc.isCompact.image (continuous_const.sub
      (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' L)))
  refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) fun w hw => ?_
  refine ⟨_, tsupport_weightFn_preimage χ L y hw, ?_⟩
  simp only [mulVec_mulVec, mul_nonsing_inv _ hL.det_pos.ne'.isUnit, one_mulVec, sub_sub_cancel]

/-- The load of the kernel. -/
noncomputable def loadFn (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) (b₁ : BlockVec d) (w : Vec d) :
    BlockVec d := weightFn χ L y w • b₁

theorem isLoadField_loadFn {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {L : Mat d} (hL : L.PosDef) (y : Vec d) (b₁ : BlockVec d) (h : ℕ) :
    IsLoadField h (loadFn χ L y b₁) where
  contDiff := ((contDiff_weightFn hχ L y).of_le (by exact_mod_cast le_top)).smul contDiff_const
  hasCompactSupport := (hasCompactSupport_weightFn hc hL y).smul_right

theorem tsupport_loadFn_subset (χ : Vec d → ℝ) (L : Mat d) (y : Vec d) (b₁ : BlockVec d) :
    tsupport (loadFn χ L y b₁) ⊆ tsupport (weightFn χ L y) :=
  tsupport_smul_subset_left (weightFn χ L y) fun _ => b₁

theorem coordDeriv_loadFn {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (L L' : Mat d) (y : Vec d)
    (b₁ : BlockVec d) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L' j (loadFn χ L y b₁) x = coordDeriv L' j (weightFn χ L y) x • b₁ := by
  set g : Vec d → ℝ := fun w => weightFn χ L y (x + L' *ᵥ w) with hg
  have hgs : ContDiff ℝ ∞ g := by
    have h : ContDiff ℝ ∞ fun w : Vec d => x + L' *ᵥ w := by
      have e : ContDiff ℝ ∞ fun w : Vec d => L' *ᵥ w :=
        (LinearMap.toContinuousLinearMap (Matrix.toLin' L')).contDiff
      exact contDiff_const.add e
    exact (contDiff_weightFn hχ L y).comp h
  have h := ((1 : ℝ →L[ℝ] ℝ).smulRight b₁).iteratedFDeriv_comp_left
    (hgs.contDiffAt (x := 0)) (i := k) (by exact_mod_cast le_top)
  have e : (fun w => loadFn χ L y b₁ (x + L' *ᵥ w)) = ((1 : ℝ →L[ℝ] ℝ).smulRight b₁) ∘ g := rfl
  rw [coordDeriv, coordDeriv, e, h]
  rfl

theorem coordDeriv_weightFn_eq_zero {χ : Vec d → ℝ} (L L' : Mat d) (y : Vec d) {k : ℕ}
    (j : Fin k → Fin d) {x : Vec d} (hx : x ∉ tsupport (weightFn χ L y)) :
    coordDeriv L' j (weightFn χ L y) x = 0 := by
  have h0 : weightFn χ L y =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hc : Continuous fun w : Vec d => x + L' *ᵥ w :=
    continuous_const.add (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' L'))
  have h1 : (fun w => weightFn χ L y (x + L' *ᵥ w)) =ᶠ[nhds 0] 0 := by
    have : Filter.Tendsto (fun w : Vec d => x + L' *ᵥ w) (nhds 0) (nhds x) := by
      have h2 := hc.tendsto 0
      simpa using h2
    exact this.eventually h0
  rw [coordDeriv, (h1.iteratedFDeriv ℝ k).eq_of_nhds]
  change iteratedFDeriv ℝ k (fun _ : Vec d => (0 : ℝ)) 0 _ = 0
  rw [iteratedFDeriv_fun_zero]
  rfl

/-- The derivatives of the kernel in the coordinates of a shorter multiple of the same matrix are at
most `V⁻¹`. -/
theorem abs_coordDeriv_weightFn_le {m : ℕ} {χ : Vec d → ℝ} (hχ : IsKernel m χ) {A : Mat d}
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r) (hdet : 0 < (r • A).det) (y : Vec d)
    {k : ℕ} (hk : k ≤ m) (j : Fin k → Fin d) (x : Vec d) :
    |coordDeriv (s • A) j (weightFn χ (r • A) y) x| ≤ ((r • A).det)⁻¹ := by
  set a : Vec d := (r • A)⁻¹ *ᵥ (y - x) with ha
  set g : Vec d → ℝ := fun v => χ (a + v) with hg
  have hgs : ContDiff ℝ ∞ g := hχ.contDiff.comp (contDiff_const.add contDiff_id)
  set c : ℝ := -(s / r) with hc
  have hc1 : |c| ≤ 1 := by
    rw [hc, abs_neg, abs_of_nonneg (div_nonneg hs hr.le), div_le_one hr]
    exact hsr
  have hAdet : IsUnit (r • A).det := hdet.ne'.isUnit
  have hsA : (r • A)⁻¹ * (s • A) = (s / r) • 1 := by
    have e : s • A = (s / r) • (r • A) := by
      rw [smul_smul, div_mul_cancel₀ _ hr.ne']
    rw [e, Matrix.mul_smul, nonsing_inv_mul _ hAdet]
  have e : (fun w => weightFn χ (r • A) y (x + (s • A) *ᵥ w)) =
      ((r • A).det)⁻¹ • (g ∘ (c • ContinuousLinearMap.id ℝ (Vec d))) := by
    funext w
    have h1 : (r • A)⁻¹ *ᵥ (y - (x + (s • A) *ᵥ w)) = a + c • w := by
      rw [← sub_sub, mulVec_sub, ← ha, mulVec_mulVec, hsA, smul_mulVec, one_mulVec, hc,
        neg_smul, sub_eq_add_neg]
    change ((r • A).det)⁻¹ * χ ((r • A)⁻¹ *ᵥ (y - (x + (s • A) *ᵥ w))) =
      ((r • A).det)⁻¹ * χ (a + c • w)
    rw [h1]
  have h2 : ContDiff ℝ ∞ (g ∘ (c • ContinuousLinearMap.id ℝ (Vec d))) :=
    hgs.comp (ContinuousLinearMap.contDiff _)
  have h3 := (c • ContinuousLinearMap.id ℝ (Vec d)).iteratedFDeriv_comp_right hgs 0
    (i := k) (by exact_mod_cast le_top)
  have h4 : coordDeriv (s • A) j (weightFn χ (r • A) y) x =
      ((r • A).det)⁻¹ * (c ^ k * coordDeriv 1 j χ a) := by
    rw [coordDeriv, e, iteratedFDeriv_const_smul_apply
      (h2.contDiffAt.of_le (by exact_mod_cast le_top))]
    rw [h3, _root_.smul_apply, smul_eq_mul, map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h5 : (fun i => (c • ContinuousLinearMap.id ℝ (Vec d)) (Pi.single (j i) 1)) =
        fun i => c • (Pi.single (j i) (1 : ℝ) : Vec d) := rfl
    have h6 : coordDeriv 1 j χ a = iteratedFDeriv ℝ k g 0 fun i => Pi.single (j i) 1 := by
      rw [coordDeriv]
      simp only [one_mulVec]
      rfl
    rw [h5, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, h6]
  rw [h4, abs_mul, abs_mul, abs_inv, abs_of_pos hdet, abs_pow]
  refine mul_le_of_le_one_right (inv_nonneg.2 hdet.le) ?_
  refine (mul_le_mul (pow_le_one₀ (abs_nonneg _) hc1) ?_ (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 1)
  exact hχ.deriv_le k hk j a

/-! ## The patches -/

theorem abs_le_of_vecNormSq_lt_one {w : Vec d} (h : vecNormSq w < 1) (i : Fin d) : |w i| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 (le_trans ?_ h.le)
  exact Finset.single_le_sum (f := fun j => w j * w j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The index of a patch that contains `x` is close to `L⁻¹ x / ϱ`. -/
theorem abs_sub_le_of_mem_patch (hd : 1 ≤ d) {L : Mat d} (hL : L.PosDef) {k : Fin d → ℤ}
    {x : Vec d} (h : x ∈ patch L k) (i : Fin d) :
    |(k i : ℝ) - (L⁻¹ *ᵥ x) i / patchMesh d| ≤ 8 * d := by
  obtain ⟨w, hw, rfl⟩ := h
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : √(d : ℝ) ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hm : 0 < patchMesh d := inv_pos.2 (by linarith)
  have hdet : IsUnit L.det := hL.det_pos.ne'.isUnit
  have e : L⁻¹ *ᵥ (patchCenter L k + ((2 : ℝ) • L) *ᵥ w) =
      patchMesh d • intVec k + (2 : ℝ) • w := by
    rw [patchCenter, mulVec_add, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec,
      smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have e2 : (k i : ℝ) - (patchMesh d * (k i : ℝ) + 2 * w i) / patchMesh d =
      -(2 * w i / patchMesh d) := by
    rw [add_div, mul_div_cancel_left₀ _ hm.ne']
    ring
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
  rw [e2, abs_neg, abs_div, abs_of_pos hm, abs_mul, abs_two, div_le_iff₀ hm, patchMesh]
  have h1 := abs_le_of_vecNormSq_lt_one hw i
  have h2 : 2 ≤ 8 * d * (4 * √(d : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- The indices of the patches near a point. -/
noncomputable def patchBox (u : Vec d) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i => ⌈u i - 8 * d⌉) fun i => ⌊u i + 8 * d⌋

theorem card_patchBox_le (u : Vec d) : (patchBox u).card ≤ (16 * d + 1) ^ d := by
  rw [patchBox, Pi.card_Icc]
  refine (Finset.prod_le_prod fun i _ => (?_ : _ ≤ 16 * d + 1)).trans_eq (by simp)
  rw [Int.card_Icc, Int.toNat_le]
  have h1 := Int.le_ceil (u i - 8 * d)
  have h2 := Int.floor_le (u i + 8 * d)
  have h3 : ((⌊u i + 8 * d⌋ + 1 - ⌈u i - 8 * d⌉ : ℤ) : ℝ) ≤ ((16 * d + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h3

theorem mem_patchBox_of_mem_patch (hd : 1 ≤ d) {L : Mat d} (hL : L.PosDef) {k : Fin d → ℤ}
    {x : Vec d} (h : x ∈ patch L k) : k ∈ patchBox (fun i => (L⁻¹ *ᵥ x) i / patchMesh d) := by
  have := fun i => abs_le.1 (abs_sub_le_of_mem_patch hd hL h i)
  refine Finset.mem_Icc.2 ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
  · linarith [(this i).1]
  · linarith [(this i).2]

/-- Only finitely many patches meet a bounded set. -/
theorem finite_patches_meeting (hd : 1 ≤ d) {LW L : Mat d} (hLW : LW.PosDef) (y : Vec d)
    {T : Set (Vec d)} (hT : T ⊆ ellipsoid y L) :
    {k : Fin d → ℤ | (patch LW k ∩ T).Nonempty}.Finite := by
  set R : Fin d → ℝ := fun i => ∑ j, |(LW⁻¹ * L) i j| with hR
  set u : Vec d := LW⁻¹ *ᵥ y with hu
  have hm : 0 < patchMesh d := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hsq0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
    exact inv_pos.2 (by linarith)
  refine (Set.finite_Icc (fun i => ⌈(u i - R i) / patchMesh d - 8 * d⌉)
    (fun i => ⌊(u i + R i) / patchMesh d + 8 * d⌋)).subset fun k ⟨x, hx, hxT⟩ => ?_
  obtain ⟨v, hv, he⟩ := hT hxT
  have h1 : ∀ i, |(LW⁻¹ *ᵥ x) i - u i| ≤ R i := by
    intro i
    have e : (LW⁻¹ *ᵥ x) i - u i = ∑ j, (LW⁻¹ * L) i j * v j := by
      rw [he, mulVec_add, mulVec_mulVec, ← hu, Pi.add_apply, add_sub_cancel_left]
      rfl
    rw [e]
    refine (Finset.abs_sum_le_sum_abs (fun j => (LW⁻¹ * L) i j * v j) Finset.univ).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le_of_vecNormSq_lt_one hv j)
  have h2 := fun i => abs_le.1 (abs_sub_le_of_mem_patch hd hLW hx i)
  refine ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
  · have h3 : (u i - R i) / patchMesh d ≤ (LW⁻¹ *ᵥ x) i / patchMesh d :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.1 (h1 i)).1]) hm.le
    linarith [(h2 i).1]
  · have h3 : (LW⁻¹ *ᵥ x) i / patchMesh d ≤ (u i + R i) / patchMesh d :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.1 (h1 i)).2]) hm.le
    linarith [(h2 i).2]

theorem measurableSet_patch {L : Mat d} (hL : L.PosDef) (k : Fin d → ℤ) :
    MeasurableSet (patch L k) := by
  have h2 : IsUnit ((2 : ℝ) • L).det := by
    rw [det_smul]
    exact (mul_ne_zero (pow_ne_zero _ two_ne_zero) hL.det_pos.ne').isUnit
  have e : patch L k =
      (fun x => ((2 : ℝ) • L)⁻¹ *ᵥ (x - patchCenter L k)) ⁻¹' eucBall d := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      change vecNormSq (((2 : ℝ) • L)⁻¹ *ᵥ (patchCenter L k + ((2 : ℝ) • L) *ᵥ w -
        patchCenter L k)) < 1
      rwa [add_sub_cancel_left, mulVec_mulVec, nonsing_inv_mul _ h2, one_mulVec]
    · intro hx
      refine ⟨_, hx, ?_⟩
      rw [mulVec_mulVec, mul_nonsing_inv _ h2, one_mulVec, add_sub_cancel]
  rw [e]
  exact (isOpen_eucBall.preimage ((LinearMap.continuous_of_finiteDimensional
    (Matrix.toLin' ((2 : ℝ) • L)⁻¹)).comp (continuous_id.sub continuous_const))).measurableSet

/-- The patches have bounded overlap. -/
theorem sum_setLIntegral_patch_le (hd : 1 ≤ d) {L : Mat d} (hL : L.PosDef)
    (K : Finset (Fin d → ℤ)) {f : Vec d → ℝ≥0∞} (hf : Measurable f) :
    ∑ k ∈ K, ∫⁻ x in patch L k, f x ≤ ((16 * d + 1) ^ d : ℕ) * ∫⁻ x, f x := by
  classical
  have h1 : ∀ k ∈ K, ∫⁻ x in patch L k, f x = ∫⁻ x, (patch L k).indicator f x :=
    fun k _ => (lintegral_indicator (measurableSet_patch hL k) f).symm
  rw [Finset.sum_congr rfl h1, ← lintegral_finsetSum K
    fun k _ => hf.indicator (measurableSet_patch hL k), ← lintegral_const_mul _ hf]
  refine lintegral_mono fun x => ?_
  have h2 : ∑ k ∈ K, (patch L k).indicator f x =
      ((K.filter fun k => x ∈ patch L k).card : ℝ≥0∞) * f x := by
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h2]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  refine (Finset.card_le_card fun k hk => ?_).trans
    (card_patchBox_le (fun i => (L⁻¹ *ᵥ x) i / patchMesh d))
  exact mem_patchBox_of_mem_patch hd hL (Finset.mem_filter.1 hk).2

/-- The sum of the patch integrals of a load whose derivatives have a bounded form and vanish off
`T`. -/
theorem sum_patchIntegral_le (hd : 1 ≤ d) {LW : Mat d} (hLW : LW.PosDef)
    (K : Finset (Fin d → ℤ)) (form : BlockVec d → ℝ) (h : ℕ) (b : Vec d → BlockVec d)
    {T : Set (Vec d)} (hT : MeasurableSet T) (B : ℝ)
    (hB : ∀ i ≤ h, ∀ (j : Fin i → Fin d) x, form (coordDeriv LW j b x) ≤ B)
    (h0 : ∀ i ≤ h, ∀ (j : Fin i → Fin d), ∀ x ∉ T, form (coordDeriv LW j b x) ≤ 0) :
    ∑ k ∈ K, patchIntegral form LW h b k ≤
      (∑ i ∈ Finset.range (h + 1), (d : ℝ≥0∞) ^ i) * ((16 * d + 1) ^ d : ℕ) *
        (ENNReal.ofReal B * volume T) := by
  have hstep : ∀ i ≤ h, ∀ j : Fin i → Fin d,
      ∑ k ∈ K, ∫⁻ x in patch LW k, ENNReal.ofReal (form (coordDeriv LW j b x)) ≤
        ((16 * d + 1) ^ d : ℕ) * (ENNReal.ofReal B * volume T) := by
    intro i hi j
    have hle : ∀ x, ENNReal.ofReal (form (coordDeriv LW j b x)) ≤
        T.indicator (fun _ => ENNReal.ofReal B) x := by
      intro x
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (hB i hi j x)
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_of_nonpos (h0 i hi j x hx)]
    refine (Finset.sum_le_sum fun k _ => lintegral_mono fun x => hle x).trans ?_
    refine (sum_setLIntegral_patch_le hd hLW K (measurable_const.indicator hT)).trans_eq ?_
    rw [lintegral_indicator_const hT]
  unfold patchIntegral
  rw [Finset.sum_comm, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => hstep i hi' j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]

/-! ## The cells of the patches -/

theorem vecNormSq_lt_of_norm_lt {w : Vec d} {a : ℝ} (ha : 0 < a) (h : ‖WithLp.toLp 2 w‖ < a) :
    vecNormSq (a⁻¹ • w) < 1 := by
  rw [← norm_toLp_sq, sq_lt_one_iff₀ (norm_nonneg _)]
  have e : WithLp.toLp 2 (a⁻¹ • w) = a⁻¹ • WithLp.toLp 2 w := rfl
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_lt_iff₀ ha, mul_one]
  exact h

theorem norm_toLp_lt_one {w : Vec d} (h : vecNormSq w < 1) : ‖WithLp.toLp 2 w‖ < 1 := by
  rwa [← sq_lt_one_iff₀ (norm_nonneg _), norm_toLp_sq]

/-- A cell of a patch that meets `y + L B` has its center in `y + (Γ + 3 + d) L B`. -/
theorem intVec_mem_of_mem_patchCells {L LW : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1)
    {θ Γ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hLW : LW = θ • L) (hΓ : 0 ≤ Γ) {y : Vec d}
    {k : Fin d → ℤ} {T : Set (Vec d)} (hT : T ⊆ ellipsoid y L) (hk : (patch LW k ∩ T).Nonempty)
    {z : Fin d → ℤ} (hz : z ∈ patchCells LW Γ k) : intVec z ∈ ellipsoid y ((Γ + 3 + d) • L) := by
  obtain ⟨x, ⟨w₁, hw₁, hx⟩, hxT⟩ := hk
  obtain ⟨a, ha, hxa⟩ := hT hxT
  obtain ⟨q, hq, w₂, hw₂, he⟩ := hz
  have h3 : (0 : ℝ) < Γ + 3 := by linarith
  have hp : intVec z + q ∈ ellipsoid y ((Γ + 3) • L) := by
    set v : Vec d := a + θ • (Γ • w₂ - (2 : ℝ) • w₁) with hv
    have h1 : intVec z + q = y + L *ᵥ v := by
      have e1 : patchCenter LW k = y + L *ᵥ a - ((2 : ℝ) • LW) *ᵥ w₁ := by
        rw [← hxa, hx, add_sub_cancel_right]
      rw [he, e1, hv, hLW]
      simp only [smul_mulVec, mulVec_add, mulVec_smul, mulVec_sub]
      module
    have h2 : ‖WithLp.toLp 2 v‖ < Γ + 3 := by
      have e : WithLp.toLp 2 v = WithLp.toLp 2 a +
          θ • (Γ • WithLp.toLp 2 w₂ - (2 : ℝ) • WithLp.toLp 2 w₁) := rfl
      have n1 := norm_toLp_lt_one hw₁
      have n2 := norm_toLp_lt_one hw₂
      have na := norm_toLp_lt_one ha
      have m1 : ‖Γ • WithLp.toLp 2 w₂ - (2 : ℝ) • WithLp.toLp 2 w₁‖ ≤ Γ + 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hΓ, Real.norm_two]
        nlinarith [mul_le_mul_of_nonneg_left n2.le hΓ]
      have m2 : ‖θ • (Γ • WithLp.toLp 2 w₂ - (2 : ℝ) • WithLp.toLp 2 w₁)‖ ≤ Γ + 2 := by
        rw [norm_smul, Real.norm_of_nonneg hθ]
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ1).trans m1
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      linarith
    refine ⟨(Γ + 3)⁻¹ • v, vecNormSq_lt_of_norm_lt h3 h2, ?_⟩
    rw [h1, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]
  refine mem_ellipsoid_add hL hr h3 (Nat.cast_nonneg d) hp ?_
  refine (vecNormSq_le_of_abs_le (s := 1) fun i => ?_).trans ?_
  · have := hq i
    simp only [Pi.sub_apply, Pi.add_apply, sub_add_cancel_left, abs_neg]
    linarith
  · rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith

theorem finite_cells_of_mem (L : Mat d) (y : Vec d) (a : ℝ) :
    {z : Fin d → ℤ | intVec z ∈ ellipsoid y (a • L)}.Finite := by
  set R : Fin d → ℝ := fun i => ∑ j, |(a • L) i j| with hR
  refine (Set.finite_Icc (fun i => ⌈y i - R i⌉) (fun i => ⌊y i + R i⌋)).subset
    fun z ⟨w, hw, he⟩ => ?_
  have h1 : ∀ i, |(z i : ℝ) - y i| ≤ R i := by
    intro i
    have e : (z i : ℝ) - y i = ∑ j, (a • L) i j * w j := by
      have := congrFun he i
      simp only [intVec, Pi.add_apply] at this
      rw [this, add_sub_cancel_left]
      rfl
    rw [e]
    refine (Finset.abs_sum_le_sum_abs (fun j => (a • L) i j * w j) Finset.univ).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le_of_vecNormSq_lt_one hw j)
  refine ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
  · linarith [(abs_le.1 (h1 i)).1]
  · linarith [(abs_le.1 (h1 i)).2]

/-- The number of cells with center in `y + a L B` is at most `(a + d)^d det L |B|`. -/
theorem card_cells_le {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1) {a : ℝ} (ha : 0 < a)
    (y : Vec d) (Z : Finset (Fin d → ℤ)) (hZ : ∀ z ∈ Z, intVec z ∈ ellipsoid y (a • L)) :
    (Z.card : ℝ≥0∞) ≤
      ENNReal.ofReal ((a + d) ^ d) * (ENNReal.ofReal L.det * volume (eucBall d)) := by
  have h := tsum_cells_le (x₀ := y) hL hr ha (Z : Set (Fin d → ℤ))
    fun z hz => hZ z (Finset.mem_coe.1 hz)
  rw [volume_ellipsoid, abs_of_pos hL.det_pos] at h
  refine le_trans (le_of_eq ?_) h
  have e := Finset.tsum_subtype Z fun _ => (1 : ℝ≥0∞)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at e
  exact e.symm

end HDHC.CompactK12
