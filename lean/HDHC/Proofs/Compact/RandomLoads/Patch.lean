module

public import HDHC.Proofs.Compact.RandomLoads.Measurable
public import HDHC.Proofs.Compact.RandomLoads.Bounds
public import HDHC.Proofs.Compact.GoodPatches
public import HDHC.Proofs.Compact.LocalMinimizer

/-!
# The patches of a random load

Helper of `RandomLoads.Stmt`: the finitely many patches that a load with support in `D` sees, the
truncated correction as a measurable field, the cost of the superposition, the flat price of a
dropped patch and the mean of one patch.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK5

open CompactK2

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- A level of a chain is not above the upper level. -/
theorem chain_le {V : CellEnv d S} {κ c : ℝ} :
    ∀ (N : ℕ) (F W : Level d n S), IsChainBelow V κ c N F W → W.U ≤ F.U
  | 0, F, W, h => by
    have h' : W = F := h
    rw [h']
  | N + 1, F, W, h => by
    obtain ⟨F', -, hr, h'⟩ := h
    exact (chain_le N F' W h').trans hr.le

omit [MeasurableSpace S] in
theorem measurable_form (F : Level d n S) : Measurable F.form := by
  refine Continuous.measurable ?_
  unfold Level.form meanForm
  fun_prop

/-- Finitely many patches meet a compact set. -/
theorem exists_finset_patches_compact (hd : 1 ≤ d) {L : Mat d} (hL : HasRadiusGE L 1)
    {D : Set (Vec d)} (hD : IsCompact D) :
    ∃ T : Finset (Fin d → ℤ), ∀ k, (patch L k ∩ D).Nonempty → k ∈ T := by
  have hcont : Continuous fun w : Vec d => eLen w :=
    (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).norm
  obtain ⟨R, hR⟩ := hD.exists_bound_of_continuousOn hcont.continuousOn
  have hR0 : 0 < max R 0 + 1 := by positivity
  have hDR : D ⊆ ellipsoid 0 ((max R 0 + 1) • 1) := by
    intro y hy
    rw [mem_ellipsoid_smul_iff (by simp) hR0, inv_one, one_mulVec, sub_zero]
    exact (Real.le_norm_self _).trans_lt
      (((hR y hy).trans (le_max_left _ _)).trans_lt (lt_add_one _))
  obtain ⟨T, hT, -⟩ := exists_finset_patches_near hd hL hR0 0
  exact ⟨T, fun k ⟨w, hw, hwD⟩ => hT k ⟨w, hw, hDR hwD⟩⟩

/-- The cells with centre in one patch. -/
theorem exists_finset_patch_centres {L : Mat d} (hL : HasRadiusGE L 1) {K T E₁ σ : ℝ}
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hE : 0 ≤ E₁) (hσ : 0 ≤ σ)
    (hnorm : opNorm L ≤ (2 * K) ^ E₁ * T ^ σ) (k : Fin d → ℤ) :
    ∃ Tp : Finset (Fin d → ℤ), (∀ z, z ∈ Tp ↔ intVec z ∈ patch L k) ∧
      (Tp.card : ℝ) ≤ (2 * K) ^ ((5 + √d + E₁) * d) * T ^ (σ * d) := by
  classical
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  obtain ⟨U, hU, hUc⟩ := exists_finset_patchCells hL (two_pos : (0 : ℝ) < 2) k
  have hmem : ∀ z, intVec z ∈ patch L k → z ∈ U := fun z hz =>
    hU z ⟨0, fun i => by simp, by rwa [add_zero]⟩
  refine ⟨U.filter fun z => intVec z ∈ patch L k, fun z => ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact and_iff_right_of_imp (hmem z)
  refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (hUc.trans ?_)
  refine mul_pow_le_rpow hK hT (c := 5 + √d) (by positivity)
    (by have := opNorm_nonneg' L; positivity) ?_ d
  set Lm : ℝ := (2 * K) ^ E₁ * T ^ σ with hLm
  have hLm1 : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow h2K hE) (Real.one_le_rpow hT hσ)
  have h1 : opNorm L * (2 + √d / 2) ≤ Lm * (2 + √d / 2) :=
    mul_le_mul_of_nonneg_right hnorm (by positivity)
  nlinarith only [h1, hLm1]

/-- A cell lies in the region of at most a power of `2K` patches. -/
theorem exists_overlap (hd : 1 ≤ d) {L : Mat d} (hL : HasRadiusGE L 1) {K G : ℝ} (hK : 1 ≤ K)
    (hG : 0 ≤ G) (z : Fin d → ℤ) :
    ∃ I : Finset (Fin d → ℤ), (∀ k, z ∈ patchCells L ((2 * K) ^ G) k → k ∈ I) ∧
      (I.card : ℝ) ≤ (2 * K) ^ (((2 + √d) / patchMesh d + 1 + G) * d) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hϱ : 0 < patchMesh d := patchMesh_pos hd
  set Γ : ℝ := (2 * K) ^ G with hΓ
  have hΓ1 : 1 ≤ Γ := Real.one_le_rpow h2K hG
  obtain ⟨I, hI, hIc⟩ := exists_finset_patches_of_cell hd hL (by linarith : 0 < Γ) z
  refine ⟨I, hI, hIc.trans ?_⟩
  have h1 : 2 * (Γ + √d / 2) / patchMesh d + 1 ≤
      ((2 + √d) / patchMesh d + 1) * ((2 * K) ^ G * (1 : ℝ) ^ (0 : ℝ)) := by
    rw [Real.rpow_zero, mul_one, ← hΓ, add_mul, one_mul, div_mul_eq_mul_div]
    refine add_le_add (div_le_div_of_nonneg_right ?_ hϱ.le) hΓ1
    have := mul_le_mul_of_nonneg_left hΓ1 (Real.sqrt_nonneg d)
    linarith
  have h2 := mul_pow_le_rpow hK le_rfl (c := (2 + √d) / patchMesh d + 1) (by positivity)
    (by positivity) h1 d
  rwa [Real.one_rpow, mul_one] at h2

/-- The truncated correction of a random load, `Σ_k 1_{not bad_k} 𝖸_k(b)`, as a measurable
field. -/
theorem exists_random_correction {Q : Measure (Sample d S)} {net : S → CellMap d n} {L : Mat d}
    {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S} (hY : IsLoadFamily Q net L Γ h Y)
    {D : Set (Vec d)} (hD : IsCompact D) {b : Sample d S → Vec d → BlockVec d}
    (hbl : ∀ x, IsLoadField h (b x)) (hbD : ∀ x, tsupport (b x) ⊆ D)
    (hbm : ∀ y, Measurable fun x => b x y) {bad : (Fin d → ℤ) → Set (Sample d S)}
    (hbad : ∀ k, MeasurableSet (bad k)) (T : Finset (Fin d → ℤ)) :
    ∃ (y : Sample d S → Contact d n → ℝ) (j : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ y', Measurable fun x => y x y') ∧ (∀ z e, Measurable fun x => j x z e) ∧
      ∀ᵐ x ∂Q, ∃ (yk : (Fin d → ℤ) → Contact d n → ℝ)
          (jk : (Fin d → ℤ) → (Fin d → ℤ) → Terminal d n → ℝ),
        y x = ∑ k ∈ T, yk k ∧ j x = ∑ k ∈ T, jk k ∧
        (∀ k, IsCorrection (patchCells L Γ k) (yk k) (jk k)) ∧
        (∀ k, Disjoint (patch L k) (tsupport (b x)) → yk k = 0 ∧ jk k = 0) ∧
        (∀ k, x ∈ bad k → yk k = 0 ∧ jk k = 0) ∧
        ∀ k, x ∉ bad k → yk k = Y.volt k (b x) x ∧ jk k = Y.current k (b x) x := by
  classical
  set yk : (Fin d → ℤ) → Sample d S → Contact d n → ℝ :=
    fun k x => if x ∈ bad k then 0 else Y.volt k (b x) x with hyk
  set jk : (Fin d → ℤ) → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun k x => if x ∈ bad k then 0 else Y.current k (b x) x with hjk
  have hlin : ∀ k, ∀ᵐ x ∂Q, ∃ c₁ : ℝ, ∀ β β' (M' : ℝ), IsLoadField h β → IsLoadField h β' →
      (∀ i ≤ h, ∀ y, ‖iteratedFDeriv ℝ i β y - iteratedFDeriv ℝ i β' y‖ ≤ M') →
      (∀ y', |Y.volt k β x y' - Y.volt k β' x y'| ≤ c₁ * M') ∧
        ∀ z e, |Y.current k β x z e - Y.current k β' x z e| ≤ c₁ * M' := by
    intro k
    filter_upwards [hY.bound k, hY.linear] with x ⟨c₁, hc₁⟩ hl
    refine ⟨c₁, fun β β' M' hβ hβ' hM' => ?_⟩
    have hsub : IsLoadField h (β + (-1 : ℝ) • β') :=
      ⟨hβ.contDiff.add (hβ'.contDiff.const_smul (-1 : ℝ)),
        hβ.hasCompactSupport.add (hβ'.hasCompactSupport.smul_left (f := fun _ => (-1 : ℝ)))⟩
    have h1 := hc₁ _ M' hsub fun i hi y => by
      have hci : (i : WithTop ℕ∞) ≤ (h : WithTop ℕ∞) := by exact_mod_cast hi
      have h2 : ContDiffAt ℝ i β y := (hβ.contDiff.of_le hci).contDiffAt
      have h3 : ContDiffAt ℝ i β' y := (hβ'.contDiff.of_le hci).contDiffAt
      have e1 : β + (-1 : ℝ) • β' = β - β' := by rw [neg_one_smul, ← sub_eq_add_neg]
      rw [e1, iteratedFDeriv_sub_apply h2 h3]
      exact hM' i hi y
    obtain ⟨hlv, hlj⟩ := hl k β β' (-1) hβ hβ'
    rw [hlv, hlj] at h1
    refine ⟨fun y' => ?_, fun z e => ?_⟩
    · simpa [← sub_eq_add_neg] using h1.1 y'
    · simpa [← sub_eq_add_neg] using h1.2 z e
  have hym : ∀ k y', AEMeasurable (fun x => yk k x y') Q := by
    intro k y'
    have h1 : AEMeasurable (fun x => Y.volt k (b x) x y') Q := by
      refine aemeasurable_random_load hD hbl hbD hbm (fun β x => Y.volt k β x y')
        (fun β hβ => hY.measurable_volt k β hβ y') ?_
      filter_upwards [hlin k] with x ⟨c₁, hc₁⟩
      exact ⟨c₁, fun β β' M' hβ hβ' hM' => (hc₁ β β' M' hβ hβ' hM').1 y'⟩
    refine (h1.indicator (hbad k).compl).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ bad k <;> simp [hyk, hx]
  have hjm : ∀ k z e, AEMeasurable (fun x => jk k x z e) Q := by
    intro k z e
    have h1 : AEMeasurable (fun x => Y.current k (b x) x z e) Q := by
      refine aemeasurable_random_load hD hbl hbD hbm (fun β x => Y.current k β x z e)
        (fun β hβ => hY.measurable_current k β hβ z e) ?_
      filter_upwards [hlin k] with x ⟨c₁, hc₁⟩
      exact ⟨c₁, fun β β' M' hβ hβ' hM' => (hc₁ β β' M' hβ hβ' hM').2 z e⟩
    refine (h1.indicator (hbad k).compl).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ bad k <;> simp [hjk, hx]
  have hys : ∀ y', AEMeasurable (fun x => ∑ k ∈ T, yk k x y') Q := fun y' =>
    Finset.aemeasurable_fun_sum _ fun k _ => hym k y'
  have hjs : ∀ z e, AEMeasurable (fun x => ∑ k ∈ T, jk k x z e) Q := fun z e =>
    Finset.aemeasurable_fun_sum _ fun k _ => hjm k z e
  refine ⟨fun x y' => (hys y').mk _ x, fun x z e => (hjs z e).mk _ x,
    fun y' => (hys y').measurable_mk, fun z e => (hjs z e).measurable_mk, ?_⟩
  have h1 : ∀ᵐ x ∂Q, ∀ y', ∑ k ∈ T, yk k x y' = (hys y').mk _ x :=
    ae_all_iff.2 fun y' => (hys y').ae_eq_mk
  have h2 : ∀ᵐ x ∂Q, ∀ z e, ∑ k ∈ T, jk k x z e = (hjs z e).mk _ x :=
    ae_all_iff.2 fun z => ae_all_iff.2 fun e => (hjs z e).ae_eq_mk
  filter_upwards [h1, h2, hY.isCorrection, hY.eq_zero] with x hy hj hc h0
  have hbad1 : ∀ k, x ∈ bad k → yk k x = 0 ∧ jk k x = 0 := fun k hk =>
    ⟨ite_eq_left hk, ite_eq_left hk⟩
  have hgood : ∀ k, x ∉ bad k → yk k x = Y.volt k (b x) x ∧ jk k x = Y.current k (b x) x :=
    fun k hk => ⟨ite_eq_right hk, ite_eq_right hk⟩
  refine ⟨fun k => yk k x, fun k => jk k x, ?_, ?_, fun k => ?_, fun k hk => ?_, hbad1, hgood⟩
  · funext y'
    rw [Finset.sum_apply, hy y']
  · funext z e
    rw [Finset.sum_apply, Finset.sum_apply, hj z e]
  · dsimp only
    by_cases hx : x ∈ bad k
    · rw [(hbad1 k hx).1, (hbad1 k hx).2]
      exact IsCorrection.zero _
    · rw [(hgood k hx).1, (hgood k hx).2]
      exact hc k _ (hbl x)
  · dsimp only
    by_cases hx : x ∈ bad k
    · exact hbad1 k hx
    · rw [(hgood k hx).1, (hgood k hx).2]
      exact h0 k _ (hbl x) hk

/-- A sum of corrections of which each vanishes unless its patch sees the load. -/
theorem isCorrection_sum_patches {L : Mat d} {Γ : ℝ} (T : Finset (Fin d → ℤ)) (A : Set (Vec d))
    (yk : (Fin d → ℤ) → Contact d n → ℝ) (jk : (Fin d → ℤ) → (Fin d → ℤ) → Terminal d n → ℝ)
    (hc : ∀ k, IsCorrection (patchCells L Γ k) (yk k) (jk k))
    (h0 : ∀ k, Disjoint (patch L k) A → yk k = 0 ∧ jk k = 0) :
    IsCorrection (⋃ k ∈ {k | ¬ Disjoint (patch L k) A}, patchCells L Γ k)
      (∑ k ∈ T, yk k) (∑ k ∈ T, jk k) := by
  have h3 : ∀ k ∈ T, IsCorrection (⋃ k ∈ {k | ¬ Disjoint (patch L k) A}, patchCells L Γ k)
      (yk k) (jk k) := by
    intro k _
    by_cases hk : Disjoint (patch L k) A
    · rw [(h0 k hk).1, (h0 k hk).2]
      exact IsCorrection.zero _
    · exact (hc k).mono (Set.subset_biUnion_of_mem (u := fun k => patchCells L Γ k) hk)
  have h4 := isCorrection_smul_sum T 1 h3
  simp only [one_smul] at h4
  exact h4

/-- A point where the bump of a patch does not vanish lies in the patch, and its cell in the region
of the patch. -/
theorem mem_of_bump_ne_zero {Q : Measure (Sample d S)} {net : S → CellMap d n} {L : Mat d}
    {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S} (hY : IsLoadFamily Q net L Γ h Y)
    (hdet : L.det ≠ 0) (hΓ : 1 ≤ Γ) (k z : Fin d → ℤ) (hne : Y.bump k (intVec z) ≠ 0) :
    intVec z ∈ patch L k ∧ z ∈ patchCells L Γ k := by
  have h1 : intVec z ∈ ellipsoid (patchCenter L k) L := by
    by_contra hz
    exact hne (image_eq_zero_of_notMem_tsupport (f := Y.bump k)
      fun h' => hz (hY.support_bump k h'))
  have h8 := (mem_ellipsoid_smul_iff hdet one_pos (patchCenter L k) (intVec z)).1
    (by rwa [one_smul])
  refine ⟨(mem_ellipsoid_smul_iff hdet two_pos _ _).2 (h8.trans one_lt_two),
    ⟨0, fun i => by simp, ?_⟩⟩
  rw [add_zero]
  exact (mem_ellipsoid_smul_iff hdet (zero_lt_one.trans_le hΓ) _ _).2 (h8.trans_le hΓ)

/-- The cost of the superposition of the corrections of the patches. -/
theorem massCost_patches_le {Q : Measure (Sample d S)} {net : S → CellMap d n} {L : Mat d}
    {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S} (hY : IsLoadFamily Q net L Γ h Y)
    (hdet : L.det ≠ 0) (hΓ : 1 ≤ Γ) (V : CellEnv d S) (F : Level d n S) (x : Sample d S)
    (hx : ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z))
    {m : Contact d n → ℝ} (hm : ∀ y, 0 ≤ m y) {t a : ℝ} (ht : 0 ≤ t)
    (T : Finset (Fin d → ℤ)) (b : Vec d → BlockVec d)
    (hT : ∀ k, (patch L k ∩ tsupport b).Nonempty → k ∈ T)
    (yk : (Fin d → ℤ) → Contact d n → ℝ) (jk : (Fin d → ℤ) → (Fin d → ℤ) → Terminal d n → ℝ)
    (hc : ∀ k, IsCorrection (patchCells L Γ k) (yk k) (jk k))
    {ν : ℝ} (hν : 0 ≤ ν) (I : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hI : ∀ z k, z ∈ patchCells L Γ k → k ∈ I z) (hIν : ∀ z, ((I z).card : ℝ) ≤ ν) :
    massCost V F m t a x b (∑ k ∈ T, yk k) (∑ k ∈ T, jk k) ≤
      ENNReal.ofReal ν *
        ∑ k ∈ T, massCost V F m t a x (fun w => Y.bump k w • b w) (yk k) (jk k) := by
  have hdecomp : ∀ z : Fin d → ℤ,
      b (intVec z) = ∑ k ∈ T, Y.bump k (intVec z) • b (intVec z) := by
    intro z
    by_cases hz : b (intVec z) = 0
    · simp [hz]
    have hzb : intVec z ∈ tsupport b := subset_tsupport _ (Function.mem_support.2 hz)
    have h8 : ∑' k, Y.bump k (intVec z) = ∑ k ∈ T, Y.bump k (intVec z) := by
      refine tsum_eq_sum fun k hk => ?_
      by_contra hne
      exact hk (hT k ⟨_, (mem_of_bump_ne_zero hY hdet hΓ k z hne).1, hzb⟩)
    rw [← Finset.sum_smul, ← h8, hY.sum_bump, one_smul]
  have hsum := massCost_sum_le V F x hx hm (a := a) ht T b (fun k w => Y.bump k w • b w)
    hdecomp yk jk (fun k z => (hc k).isCurrentField.1 z) I (fun k _ z hk => by
      have hz : z ∉ patchCells L Γ k := fun hz => hk (hI z k hz)
      refine ⟨?_, (hc k).volt_eq_zero z hz, (hc k).current_eq_zero z hz⟩
      have h0 : Y.bump k (intVec z) = 0 := by
        by_contra hne
        exact hz (mem_of_bump_ne_zero hY hdet hΓ k z hne).2
      simp only [h0, zero_smul]) (M := ⌊ν⌋₊) (fun z => Nat.le_floor (hIν z))
  refine hsum.trans (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.floor_le hν)

/-- The cost of the flat data of a load cut off by a bump of one patch, with no correction. -/
theorem massCost_flat_le {V : CellEnv d S} {F W : Level d n S} {x : Sample d S}
    (hw : ∀ z, 1 ≤ V.weight (x z)) {Cf af a t c₀ : ℝ} (hCf : 0 ≤ Cf) (hc₀ : 0 ≤ c₀)
    (hflat : ∀ z, 1 ≤ V.weight (x z) → ∀ p q : Vec d,
      unitPrice F.U (F.field x z) (cellFlatVolt p) (flatCurrent q) ≤
        Cf * V.weight (x z) ^ af * (vecNormSq p + vecNormSq q))
    (m : Contact d n → ℝ) (b : Vec d → BlockVec d) (θ : Vec d → ℝ) (hθ0 : ∀ y, 0 ≤ θ y)
    (hθ1 : ∀ y, θ y ≤ 1) (Tp : Finset (Fin d → ℤ)) (hθ : ∀ z ∉ Tp, θ (intVec z) = 0)
    (hform : ∀ v, 0 ≤ W.form v ∧ Cf * (vecNormSq v.1 + vecNormSq v.2) ≤ c₀ * W.form v) :
    massCost V F m t a x (fun y => θ y • b y) 0 0 ≤
      ENNReal.ofReal c₀ * ((∑ z ∈ Tp, ENNReal.ofReal (V.weight (x z) ^ (a + af))) *
        ∑ z ∈ Tp, ENNReal.ofReal (W.form (b (intVec z)))) := by
  set H : (Fin d → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (V.weight (x z) ^ (a + af)) with hH
  set N : (Fin d → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (W.form (b (intVec z))) with hN
  have hface : ∀ z : Fin d → ℤ, ENNReal.ofReal
      (t⁻¹ * faceSum z fun y' => m y' * (0 : Contact d n → ℝ) y' ^ 2) = 0 := by
    intro z
    simp [faceSum]
  have hcell : ∀ z, loadPrice F x (fun y => θ y • b y) 0 0 z =
      ENNReal.ofReal (unitPrice F.U (F.field x z) (cellFlatVolt (θ (intVec z) • b (intVec z)).1)
        (flatCurrent (θ (intVec z) • b (intVec z)).2)) := by
    intro z
    have h0 : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
    rw [loadPrice, h0, add_zero, Pi.zero_apply, add_zero]
  have hzero : ∀ z ∉ Tp, ENNReal.ofReal (V.weight (x z) ^ a) *
      loadPrice F x (fun y => θ y • b y) 0 0 z = 0 := by
    intro z hz
    have h1 : (cellFlatVolt (θ (intVec z) • b (intVec z)).1 : Terminal d n → ℝ) = 0 := by
      funext e
      simp [cellFlatVolt, vecDot, hθ z hz]
    have h2 : (flatCurrent (θ (intVec z) • b (intVec z)).2 : Terminal d n → ℝ) = 0 := by
      funext e
      simp [flatCurrent, vecDot, hθ z hz]
    have h3 : unitPrice F.U (F.field x z) 0 0 ≤ 0 := by
      rw [unitPrice, smul_zero, LocalMin.price_zero_zero]
    rw [hcell, h1, h2, ENNReal.ofReal_of_nonpos h3, mul_zero]
  unfold massCost
  simp only [hface, add_zero]
  rw [tsum_eq_sum (s := Tp) hzero]
  have hterm : ∀ z ∈ Tp, ENNReal.ofReal (V.weight (x z) ^ a) *
      loadPrice F x (fun y => θ y • b y) 0 0 z ≤ ENNReal.ofReal c₀ * (H z * N z) := by
    intro z _
    have hH0 : 0 < V.weight (x z) := zero_lt_one.trans_le (hw z)
    rw [hcell, hH, hN]
    simp only
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hH0.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hH0.le _), ← ENNReal.ofReal_mul hc₀]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsm : ∀ p : Vec d, vecNormSq (θ (intVec z) • p) ≤ vecNormSq p := by
      intro p
      have h1 : vecNormSq (θ (intVec z) • p) = θ (intVec z) ^ 2 * vecNormSq p := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      exact mul_le_of_le_one_left (vecNormSq_nonneg _) (pow_le_one₀ (hθ0 _) (hθ1 _))
    have h1 := hflat z (hw z) (θ (intVec z) • b (intVec z)).1 (θ (intVec z) • b (intVec z)).2
    have h2 : Cf * (vecNormSq (θ (intVec z) • b (intVec z)).1 +
        vecNormSq (θ (intVec z) • b (intVec z)).2) ≤ c₀ * W.form (b (intVec z)) :=
      (mul_le_mul_of_nonneg_left (add_le_add (hsm _) (hsm _)) hCf).trans (hform _).2
    have h3 : unitPrice F.U (F.field x z) (cellFlatVolt (θ (intVec z) • b (intVec z)).1)
        (flatCurrent (θ (intVec z) • b (intVec z)).2) ≤
        V.weight (x z) ^ af * (c₀ * W.form (b (intVec z))) := by
      refine h1.trans ?_
      rw [mul_comm Cf, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hH0.le _)
    refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hH0.le _)).trans_eq ?_
    rw [Real.rpow_add hH0]
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_mul]
  refine mul_le_mul_right (Finset.sum_le_sum fun z hz => ?_) _
  exact mul_le_mul_right (Finset.single_le_sum (f := N) (fun _ _ => zero_le) hz) _

/-- The mean of one patch: the part on the good event, and the flat price on the event of
probability `T^{-w}`. -/
theorem lintegral_patch_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p p' : ℝ}
    (hpq : p.HolderConjugate p') {G N H : Ω → ℝ≥0∞} (hGm : Measurable G) (hNm : Measurable N)
    (hHm : Measurable H) {bad : Set Ω} (hbm : MeasurableSet bad) {g : ℝ≥0∞}
    {K T M σ δ C₁ Cf κ E₁ : ℝ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hE : 0 ≤ E₁) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hG : ∫⁻ x, G x ∂μ ≤ g) (hN : lqNorm p N μ ≤ ENNReal.ofReal ((2 * K * T) ^ M) * g)
    (hbad : μ bad ≤ ENNReal.ofReal (T ^ (-(2 * p' * (M + 1 + σ)))))
    (hH : lqNorm (2 * p') H μ ≤ ENNReal.ofReal ((2 * K) ^ E₁ * T ^ σ)) :
    ∫⁻ x, (lossFactor K T C₁ (δ / 2) * G x +
        ENNReal.ofReal (Cf * (2 * K) ^ κ * T) * bad.indicator (fun x => H x * N x) x) ∂μ ≤
      ENNReal.ofReal ((2 * K) ^ (C₁ + Cf + (κ + M + E₁) + 1) * T ^ δ) * g := by
  have hp'0 : 0 < p' := hpq.symm.pos
  have hT0 : (0 : ℝ) < T := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hbadn : μ bad ^ (1 / (2 * p')) ≤ ENNReal.ofReal (T ^ (-(M + 1 + σ))) := by
    refine (ENNReal.rpow_le_rpow hbad (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hT0.le]
    congr 2
    field_simp
  have hrare := (setLIntegral_mul_le (μ := μ) hpq hNm hHm hbm).trans
    (mul_le_mul' hN (mul_le_mul' hbadn hH))
  have hpow : T * (T ^ M * (T ^ (-(M + 1 + σ)) * T ^ σ)) = 1 := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    nth_rewrite 1 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    refine (congrArg (T ^ ·) ?_).trans (Real.rpow_zero T)
    ring
  have hcoef : Cf * (2 * K) ^ κ * T * ((2 * K * T) ^ M *
      (T ^ (-(M + 1 + σ)) * ((2 * K) ^ E₁ * T ^ σ))) = Cf * (2 * K) ^ (κ + M + E₁) := by
    rw [Real.mul_rpow h2K0.le hT0.le, Real.rpow_add h2K0, Real.rpow_add h2K0]
    linear_combination Cf * (2 * K) ^ κ * (2 * K) ^ M * (2 * K) ^ E₁ * hpow
  have hflat : ENNReal.ofReal (Cf * (2 * K) ^ κ * T) *
      ∫⁻ x, bad.indicator (fun x => H x * N x) x ∂μ ≤
      ENNReal.ofReal (Cf * (2 * K) ^ (κ + M + E₁)) * g := by
    refine (mul_le_mul_right hrare _).trans_eq ?_
    rw [← hcoef, ENNReal.ofReal_mul (p := Cf * (2 * K) ^ κ * T) (by positivity),
      ENNReal.ofReal_mul (p := (2 * K * T) ^ M) (by positivity),
      ENNReal.ofReal_mul (p := T ^ (-(M + 1 + σ))) (by positivity)]
    ring
  have hfinal : (2 * K) ^ C₁ * T ^ (δ / 2) + Cf * (2 * K) ^ (κ + M + E₁) ≤
      (2 * K) ^ (C₁ + Cf + (κ + M + E₁) + 1) * T ^ δ := by
    set B : ℝ := κ + M + E₁ with hB
    have hB0 : 0 ≤ B := by positivity
    set P : ℝ := (2 * K) ^ (C₁ + Cf + B) with hP
    have h1 : (2 * K) ^ C₁ * T ^ (δ / 2) ≤ P * T ^ δ :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (by positivity) (by positivity)
    have h2 : Cf * (2 * K) ^ B ≤ P * T ^ δ := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hT hδ.le))
      refine (mul_le_mul_of_nonneg_right (le_two_mul_rpow hK hCf) (by positivity)).trans ?_
      rw [← Real.rpow_add h2K0]
      exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    have h3 : 2 * P ≤ (2 * K) ^ (C₁ + Cf + B + 1) := by
      rw [Real.rpow_add h2K0 (C₁ + Cf + B), Real.rpow_one, ← hP, mul_comm P]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ T ^ δ)
    linarith
  rw [lintegral_add_left (hGm.const_mul _), lintegral_const_mul _ hGm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hG _) hflat).trans ?_
  rw [← add_mul, lossFactor, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hfinal) _

end HDHC.CompactK5
