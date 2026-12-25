module

public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.LoadCosts
public import HDHC.Proofs.Compact.LqIntegral
public import HDHC.Proofs.Compact.PatchGeometry
public import HDHC.Proofs.Compact.RadiusCovering.Norms
public import HDHC.Statements.Compact.RandomLoads

/-!
# Random loads with bounds at every point

If the derivatives of a random load have bounded mean prices and a polynomial moment at every point,
`RandomLoads` gives a correction whose mean cost is at most the volume, up to the loss.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ}

theorem continuous_form {S : Type*} (F : Level d n S) : Continuous F.form := by
  unfold Level.form meanForm
  simp only [dotProduct, mulVec, Pi.sub_apply]
  fun_prop

theorem form_zero {S : Type*} (F : Level d n S) : F.form 0 = 0 := by
  simp [Level.form, meanForm]

theorem coordDeriv_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) {x : Vec d}
    (hx : x ∉ tsupport f) : coordDeriv L j f x = 0 := by
  have h : iteratedFDeriv ℝ k f x = 0 := by
    by_contra h0
    exact hx (support_iteratedFDeriv_subset k h0)
  rw [coordDeriv_eq_apply L j hf, h]
  rfl

theorem measurable_form_coordDeriv {S Ω : Type*} [MeasurableSpace Ω] (F : Level d n S)
    (L : Mat d) {b : Ω → Vec d → BlockVec d} (hb : ∀ x, ContDiff ℝ ∞ (b x))
    (hm : ∀ y, Measurable fun x => b x y) {k : ℕ} (j : Fin k → Fin d) :
    Measurable fun p : Vec d × Ω => ENNReal.ofReal (F.form (coordDeriv L j (b p.2) p.1)) := by
  have h : Measurable fun p : Vec d × Ω => coordDeriv L j (b p.2) p.1 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun y x => coordDeriv L j (b x) y)
      (fun x => (contDiff_coordDeriv L j (hb x)).continuous)
      fun y => (measurable_coordDeriv L hb hm j y).stronglyMeasurable).measurable
  exact ((continuous_form F).measurable.comp h).ennreal_ofReal

/-- The number of the multi-indices of order at most `h`, as lists. -/
def listCount (d h : ℕ) : ℕ := ∑ i ∈ Finset.range (h + 1), Fintype.card (Fin i → Fin d)

theorem one_le_listCount (d h : ℕ) : 1 ≤ listCount d h := by
  have h1 : Fintype.card (Fin 0 → Fin d) ≤ listCount d h :=
    Finset.single_le_sum (f := fun i => Fintype.card (Fin i → Fin d)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  simpa using h1

theorem sum_sum_le_listCount {d h : ℕ} {f : ∀ i : ℕ, (Fin i → Fin d) → ℝ≥0∞} {B : ℝ≥0∞}
    (hf : ∀ i ≤ h, ∀ J, f i J ≤ B) :
    ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, f i J ≤ listCount d h * B := by
  rw [listCount, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (Finset.sum_le_card_nsmul _ _ B fun J _ =>
    hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) J).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ]

theorem lintegral_sum_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d h : ℕ}
    {f : ∀ i : ℕ, (Fin i → Fin d) → Ω → ℝ≥0∞} (hf : ∀ i J, Measurable (f i J)) {B : ℝ≥0∞}
    (hB : ∀ i ≤ h, ∀ J, ∫⁻ x, f i J x ∂P ≤ B) :
    ∫⁻ x, ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, f i J x ∂P ≤ listCount d h * B := by
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun J _ => hf i J]
  refine (Finset.sum_le_sum fun i _ =>
    (lintegral_finsetSum _ fun J _ => hf i J).le).trans (sum_sum_le_listCount hB)

theorem lqNorm_sum_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d h : ℕ} {q : ℝ}
    (hq : 1 ≤ q) {f : ∀ i : ℕ, (Fin i → Fin d) → Ω → ℝ≥0∞} (hf : ∀ i J, Measurable (f i J))
    {B : ℝ≥0∞} (hB : ∀ i ≤ h, ∀ J, lqNorm q (f i J) P ≤ B) :
    lqNorm q (fun x => ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, f i J x) P ≤
      listCount d h * B := by
  refine (lqNorm_sum_le hq _ fun i _ =>
    (Finset.measurable_fun_sum _ fun J _ => hf i J).aemeasurable).trans ?_
  exact (Finset.sum_le_sum fun i _ =>
    lqNorm_sum_le hq _ fun J _ => (hf i J).aemeasurable).trans (sum_sum_le_listCount hB)

theorem lintegral_lists_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {d h : ℕ}
    {μ : Measure (Vec d)} [SFinite μ] {X : ∀ i : ℕ, (Fin i → Fin d) → Vec d → Ω → ℝ≥0∞}
    (hX : ∀ i J, Measurable fun p : Vec d × Ω => X i J p.1 p.2) {B : ℝ≥0∞}
    (hB : ∀ i ≤ h, ∀ J y, ∫⁻ x, X i J y x ∂P ≤ B) :
    ∫⁻ x, ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, ∫⁻ y, X i J y x ∂μ ∂P ≤
      listCount d h * (μ Set.univ * B) := by
  refine lintegral_sum_sum_le (f := fun i J x => ∫⁻ y, X i J y x ∂μ)
    (fun i J => (hX i J).lintegral_prod_left') fun i hi J => ?_
  have hj : Measurable (Function.uncurry fun (x : Ω) (y : Vec d) => X i J y x) :=
    (hX i J).comp measurable_swap
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine (lintegral_mono fun y => hB i hi J y).trans ?_
  rw [lintegral_const, mul_comm]

theorem lqNorm_lists_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {d h : ℕ}
    {μ : Measure (Vec d)} [IsFiniteMeasure μ] {q : ℝ} (hq : 1 < q)
    {X : ∀ i : ℕ, (Fin i → Fin d) → Vec d → Ω → ℝ≥0∞}
    (hX : ∀ i J, Measurable fun p : Vec d × Ω => X i J p.1 p.2) {B : ℝ≥0∞}
    (hB : ∀ i ≤ h, ∀ J y, lqNorm q (X i J y) P ≤ B) :
    lqNorm q (fun x => ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, ∫⁻ y, X i J y x ∂μ) P ≤
      listCount d h * (μ Set.univ * B) :=
  lqNorm_sum_sum_le hq.le (f := fun i J x => ∫⁻ y, X i J y x ∂μ)
    (fun i J => (hX i J).lintegral_prod_left') fun i hi J =>
      lqNorm_lintegral_le hq (hX i J) (.of_forall fun y => hB i hi J y)

theorem measurable_lists {Ω : Type*} [MeasurableSpace Ω] {d h : ℕ}
    {μ : Measure (Vec d)} [SFinite μ] {X : ∀ i : ℕ, (Fin i → Fin d) → Vec d → Ω → ℝ≥0∞}
    (hX : ∀ i J, Measurable fun p : Vec d × Ω => X i J p.1 p.2) :
    Measurable fun x => ∑ i ∈ Finset.range (h + 1), ∑ J : Fin i → Fin d, ∫⁻ y, X i J y x ∂μ :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun J _ =>
    (hX i J).lintegral_prod_left'

/-- A sum over a set of lattice points with finitely many elements. -/
theorem lqNorm_tsum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {d : ℕ}
    {T : Set (Fin d → ℤ)} {N : ℝ≥0∞} (hN : N ≠ ⊤) (hT : ∑' _z : T, (1 : ℝ≥0∞) ≤ N) {q : ℝ}
    (hq : 1 < q) {X : T → Ω → ℝ≥0∞} (hX : ∀ z, Measurable (X z)) {B : ℝ≥0∞}
    (hB : ∀ z, lqNorm q (X z) P ≤ B) : lqNorm q (fun x => ∑' z, X z x) P ≤ N * B := by
  have hTc : (Measure.count : Measure T) Set.univ = ∑' _z : T, (1 : ℝ≥0∞) := by
    rw [← lintegral_one, lintegral_count]
  have : IsFiniteMeasure (Measure.count : Measure T) := ⟨by rw [hTc]; exact hT.trans_lt hN.lt_top⟩
  have h1 := lqNorm_lintegral_le (Q := P) (μ := (Measure.count : Measure T)) hq (X := X)
    (measurable_from_prod_countable_right hX) (B := B) (.of_forall hB)
  simp only [lintegral_count] at h1
  rw [hTc] at h1
  exact h1.trans (by gcongr)

section
variable {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {W : Level d n S}
  {b : Sample d S → Vec d → BlockVec d}

/-- The mean of the patch integral. -/
theorem lintegral_patchIntegral_le [SFinite V.law] (L : Mat d) (h : ℕ)
    (hb : ∀ x, ContDiff ℝ ∞ (b x)) (hm : ∀ y, Measurable fun x => b x y) {B : ℝ≥0∞}
    (hB : ∀ y, ∀ i ≤ h, ∀ J : Fin i → Fin d,
      ∫⁻ x, ENNReal.ofReal (W.form (coordDeriv L J (b x) y)) ∂V.law ≤ B) (k : Fin d → ℤ) :
    ∫⁻ x, patchIntegral W.form L h (b x) k ∂V.law ≤ listCount d h * (volume (patch L k) * B) := by
  have h1 := lintegral_lists_le (P := V.law) (h := h) (μ := volume.restrict (patch L k))
    (X := fun i J y x => ENNReal.ofReal (W.form (coordDeriv L J (b x) y)))
    (fun i J => measurable_form_coordDeriv W L hb hm J) (B := B) fun i hi J y => hB y i hi J
  rw [Measure.restrict_apply_univ] at h1
  exact h1

/-- The higher moment of the patch integral and of the sum over the cells of a patch. -/
theorem lqNorm_patchIntegral_le [SFinite V.law] {L : Mat d} (hL : L.PosDef)
    (hr : HasRadiusGE L 1) (h : ℕ) (hb : ∀ x, ContDiff ℝ ∞ (b x))
    (hm : ∀ y, Measurable fun x => b x y) {q : ℝ} (hq : 1 < q) {B : ℝ≥0∞}
    (hB : ∀ y, ∀ i ≤ h, ∀ J : Fin i → Fin d,
      lqNorm q (fun x => ENNReal.ofReal (W.form (coordDeriv L J (b x) y))) V.law ≤ B)
    (k : Fin d → ℤ) :
    lqNorm q (fun x => patchIntegral W.form L h (b x) k +
        ∑' z : {z : Fin d → ℤ | intVec z ∈ patch L k},
          ENNReal.ofReal (W.form (b x (intVec z)))) V.law ≤
      (listCount d h + ENNReal.ofReal ((2 + d) ^ d)) * (volume (patch L k) * B) := by
  have hvt : volume (patch L k) ≠ ⊤ := volume_ellipsoid_ne_top _ _
  have hvL : volume (ellipsoid (patchCenter L k) L) ≤ volume (patch L k) := by
    rw [patch, HDHC.volume_ellipsoid_smul _ _ zero_le_two]
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal]
    exact one_le_pow₀ one_le_two
  have : IsFiniteMeasure (volume.restrict (patch L k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvt.lt_top⟩
  let T : Set (Fin d → ℤ) := {z | intVec z ∈ patch L k}
  have hT : ∑' _z : T, (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 + d) ^ d) * volume (patch L k) :=
    (tsum_cells_le hL hr two_pos T fun z hz => hz).trans (by gcongr)
  let X : ∀ i : ℕ, (Fin i → Fin d) → Vec d → Sample d S → ℝ≥0∞ := fun i J y x =>
    ENNReal.ofReal (W.form (coordDeriv L J (b x) y))
  have hX : ∀ i J, Measurable fun p : Vec d × Sample d S => X i J p.1 p.2 := fun i J =>
    measurable_form_coordDeriv W L hb hm J
  have hXz : ∀ z : T, Measurable fun x => ENNReal.ofReal (W.form (b x (intVec z))) := fun z =>
    ((continuous_form W).measurable.comp (hm _)).ennreal_ofReal
  have hcell : lqNorm q (fun x => ∑' z : T, ENNReal.ofReal (W.form (b x (intVec z)))) V.law ≤
      ENNReal.ofReal ((2 + d) ^ d) * volume (patch L k) * B :=
    lqNorm_tsum_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt) hT hq hXz fun z => by
      have h1 := hB (intVec z) 0 (Nat.zero_le _) Fin.elim0
      simp only [coordDeriv_zero] at h1
      exact h1
  have hpatch : lqNorm q (fun x => patchIntegral W.form L h (b x) k) V.law ≤
      listCount d h * (volume (patch L k) * B) := by
    have h1 := lqNorm_lists_le (P := V.law) (h := h) (μ := volume.restrict (patch L k)) hq hX
      (B := B) fun i hi J y => hB y i hi J
    rw [Measure.restrict_apply_univ] at h1
    exact h1
  have hmp : Measurable fun x => patchIntegral W.form L h (b x) k :=
    measurable_lists (μ := volume.restrict (patch L k)) hX
  have hmc : Measurable fun x => ∑' z : T, ENNReal.ofReal (W.form (b x (intVec z))) :=
    Measurable.tsum hXz
  rw [add_mul, ← mul_assoc (ENNReal.ofReal _)]
  exact (ENNReal.lintegral_Lp_add_le hmp.aemeasurable hmc.aemeasurable hq.le).trans
    (add_le_add hpatch hcell)

end

theorem one_le_lossFactor {K T C δ : ℝ} (hK : 1 < K) (hT : 1 ≤ T) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    1 ≤ lossFactor K T C δ := by
  rw [lossFactor, ENNReal.one_le_ofReal]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hC) (Real.one_le_rpow hT hδ)

theorem lossFactor_mul_lossFactor {K T C C' δ δ' : ℝ} (hK : 1 < K) (hT : 0 < T) :
    lossFactor K T C δ * lossFactor K T C' δ' = lossFactor K T (C + C') (δ + δ') := by
  have h : 0 ≤ (2 * K) ^ C := Real.rpow_nonneg (by linarith) _
  rw [lossFactor, lossFactor, lossFactor, ← ENNReal.ofReal_mul
    (mul_nonneg h (Real.rpow_nonneg hT.le δ)), Real.rpow_add (by linarith), Real.rpow_add hT]
  congr 1
  ring

/-- **Random loads with bounds at every point.** The exponent `G` depends on the class, on `E` and
on the hypothesis `𝒞(β, m₀)` only. -/
theorem pointwiseLoads_of (hRL : RandomLoads.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ)
    (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hβ : IsShape β e) (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ e c ≤ E) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (N : ℕ) (A ζ M C₁ δ : ℝ), 0 ≤ A →
      0 < ζ → 0 ≤ M → 0 ≤ C₁ → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ R : ℝ)
      (x₀ : Vec d), IsMassLevel 𝔟 s K c V F m κ₀ → IsLevel V c W →
      IsChainBelow V 𝔟.compare c N F W → 0 < R → W.radius β e E K ≤ (2 * K) ^ A * R →
      (R • F.A).det ≠ 0 →
      (∀ v, eLen ((R • F.A)⁻¹ *ᵥ (W.L β e E K *ᵥ v)) ≤ (2 * K) ^ A * eLen v) →
      ∀ (b : Sample d S → Vec d → BlockVec d) (D : Set (Vec d)),
        (∀ y, Measurable fun x => b x y) → IsCompact D → (∀ x, ContDiff ℝ ∞ (b x)) →
        (∀ x, tsupport (b x) ⊆ D) → D ⊆ ellipsoid x₀ (R • F.A) →
        (∀ y, ∀ i ≤ m₀ + d + 1, ∀ J : Fin i → Fin d,
          ∫⁻ x, ENNReal.ofReal (W.form (coordDeriv (W.L β e E K) J (b x) y)) ∂V.law ≤
            lossFactor K F.U C₁ (δ / 2)) →
        (∀ y, ∀ i ≤ m₀ + d + 1, ∀ J : Fin i → Fin d,
          lqNorm (1 + ζ) (fun x => ENNReal.ofReal
            (W.form (coordDeriv (W.L β e E K) J (b x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ M)) →
        ∃ (y : Sample d S → Contact d n → ℝ) (j : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
          (∀ᵐ x ∂V.law, IsCorrection
            (cellsMeeting (ellipsoid x₀ (((2 * K) ^ (3 + A + G) * R) • F.A))) (y x) (j x)) ∧
          AEMeasurable (fun x => loadCost F x (F.U * R ^ 2)⁻¹ (b x) (y x) (j x)) V.law ∧
          ∫⁻ x, loadCost F x (F.U * R ^ 2)⁻¹ (b x) (y x) (j x) ∂V.law ≤
            lossFactor K F.U C δ * volume (ellipsoid x₀ (R • F.A)) := by
  obtain ⟨G, hG, hRL⟩ := hRL d 𝔟 E₀ β e m₀ hd hκ hE₀ hβ hm₀ hCB c E hc hE
  obtain ⟨Cv, hCv, hvol⟩ := exists_tsum_volume_patch_le d (by omega)
  refine ⟨G, hG, fun s N A ζ M C₁ δ hA hζ hM hC₁ hδ => ?_⟩
  set h := m₀ + d + 1 with hh
  set NJ : ℝ := (listCount d h : ℝ) with hNJ
  have hNJ1 : 1 ≤ NJ := by rw [hNJ]; exact_mod_cast one_le_listCount d h
  set κ : ℝ := 1 + (2 + d) ^ d with hκd
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_right (by positivity)
  obtain ⟨CR, hCR, hRL⟩ := hRL s N (2 * A) 1 ζ (κ + M) (δ / 2) (by positivity) le_rfl hζ
    (by positivity) (by positivity)
  set κ' : ℝ := 2 * NJ * Cv with hκ'
  have hκ'1 : 1 ≤ κ' := by nlinarith
  refine ⟨CR + C₁ + A * d + κ', by positivity, ?_⟩
  intro n S _ _ V K hn hK F W m κ₀ R x₀ hml hW hch hR hrad hdet hop b D hbm hDc hbs hbD hD hB1 hB2
  have hU := hml.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K2 : 2 ≤ 2 * K := by linarith
  have hKU : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right (by linarith) hU
  have hAK : 1 ≤ (2 * K) ^ A := Real.one_le_rpow h2K hA
  have := hml.cellEnv.isProbabilityMeasure
  set L := W.L β e E K with hL
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv W hW
  have hSβ : 1 ≤ W.U ^ β := Real.one_le_rpow hW.one_le (by linarith [hβ.half_lt])
  have hS0 : 0 < W.radius β e E K := by linarith
  have hLr : HasRadiusGE L 1 := by
    refine hS2.of_le zero_le_one ?_
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hLp : L.PosDef := (Level.posDef_A hW).smul hS0
  set T := patchesMeeting L D with hT
  set ℓ := lossFactor K F.U C₁ (δ / 2) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_lossFactor hK hU hC₁ (by linarith)
  let g : (Fin d → ℤ) → ℝ≥0∞ := T.indicator fun k =>
    ENNReal.ofReal NJ * (volume (patch L k) * ℓ)
  have hNJe : (listCount d h : ℝ≥0∞) = ENNReal.ofReal NJ := (ENNReal.ofReal_natCast _).symm
  -- off `T` everything vanishes
  have hoff : ∀ k ∉ T, ∀ x, patchIntegral W.form L h (b x) k = 0 ∧
      ∑' z : {z : Fin d → ℤ | intVec z ∈ patch L k},
        ENNReal.ofReal (W.form (b x (intVec z))) = 0 := by
    intro k hk x
    have hk' : Disjoint (patch L k) D := by
      by_contra h0
      exact hk h0
    have hnot : ∀ y ∈ patch L k, y ∉ tsupport (b x) := fun y hy h1 =>
      Set.disjoint_left.1 hk' hy (hbD x h1)
    constructor
    · unfold patchIntegral
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun J _ => ?_
      refine le_antisymm ?_ bot_le
      have hmp : MeasurableSet (patch L k) := by
        have : IsOpen (patch L k) := by
          have e1 : patch L k = {y | eLen (L⁻¹ *ᵥ (y - patchCenter L k)) < 2} := by
            ext y
            exact mem_ellipsoid_smul_iff hLp.det_pos.ne' two_pos _ y
          rw [e1]
          refine isOpen_lt ?_ continuous_const
          unfold eLen
          exact ((PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const
            (continuous_id.sub continuous_const))).norm
        exact this.measurableSet
      refine (setLIntegral_mono' hmp (g := fun _ => 0) fun y hy => ?_).trans (by simp)
      rw [coordDeriv_eq_zero_of_notMem L J (hbs x) (hnot y hy), form_zero, ENNReal.ofReal_zero]
    · refine ENNReal.tsum_eq_zero.2 fun z => ?_
      rw [image_eq_zero_of_notMem_tsupport (hnot _ z.2), form_zero, ENNReal.ofReal_zero]
  have hmass : (2 * K) ^ (-(2 * A)) * (F.U * W.radius β e E K ^ 2) ≤ F.U * R ^ 2 := by
    have h1 : W.radius β e E K ^ 2 ≤ (2 * K) ^ (2 * A) * R ^ 2 := by
      refine (pow_le_pow_left₀ hS0.le hrad 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm A]
      norm_num
    rw [Real.rpow_neg (by linarith), inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have ht : 0 < F.U * R ^ 2 := by positivity
  obtain ⟨y, j, hy, hj, hcor, hcost⟩ := hRL n S V K hn hK F W m κ₀ (F.U * R ^ 2) F.U hml hW hch
    hmass ht le_rfl b D g hbm hDc
    (fun x => ⟨(hbs x).of_le (by exact_mod_cast le_top),
      hDc.of_isClosed_subset (isClosed_tsupport _) (hbD x)⟩) hbD
    (fun k => by
      by_cases hk : k ∈ T
      · rw [show g k = ENNReal.ofReal NJ * (volume (patch L k) * ℓ) from Set.indicator_of_mem hk _,
          ← hNJe]
        exact lintegral_patchIntegral_le L h hbs hbm hB1 k
      · exact (lintegral_congr fun x => (hoff k hk x).1).trans_le (by simp))
    (fun k => by
      by_cases hk : k ∈ T
      · refine (lqNorm_patchIntegral_le hLp hLr h hbs hbm (by linarith) hB2 k).trans ?_
        rw [show g k = ENNReal.ofReal NJ * (volume (patch L k) * ℓ) from Set.indicator_of_mem hk _]
        have hκ2 : κ ≤ (2 * K * F.U) ^ κ :=
          (HDHC.le_two_mul_rpow hK hκ1).trans (Real.rpow_le_rpow (by linarith) hKU (by linarith))
        have h1 : (listCount d h : ℝ≥0∞) + ENNReal.ofReal ((2 + d) ^ d) ≤
            ENNReal.ofReal κ * ENNReal.ofReal NJ := by
          rw [hNJe, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (0 : ℝ) ≤ (2 + d) ^ d := by positivity
          nlinarith
        have h2 : ENNReal.ofReal κ * ENNReal.ofReal ((2 * K * F.U) ^ M) ≤
            ENNReal.ofReal ((2 * K * F.U) ^ (κ + M)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
        calc _ ≤ ENNReal.ofReal κ * ENNReal.ofReal NJ *
              (volume (patch L k) * ENNReal.ofReal ((2 * K * F.U) ^ M)) := by gcongr
          _ = ENNReal.ofReal κ * ENNReal.ofReal ((2 * K * F.U) ^ M) *
              (ENNReal.ofReal NJ * (volume (patch L k) * 1)) := by ring
          _ ≤ _ := by gcongr
      · have : (fun x => patchIntegral W.form L h (b x) k +
            ∑' z : {z : Fin d → ℤ | intVec z ∈ patch L k},
              ENNReal.ofReal (W.form (b x (intVec z)))) = fun _ => 0 := by
          funext x
          rw [(hoff k hk x).1, (hoff k hk x).2, add_zero]
        rw [this, lqNorm]
        simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 + ζ), show 0 < 1 + ζ by linarith])
  have hcor' : ∀ᵐ x ∂V.law, IsCorrection
      (cellsMeeting (ellipsoid x₀ (((2 * K) ^ (3 + A + G) * R) • F.A))) (y x) (j x) := by
    filter_upwards [hcor] with x hx
    refine hx.mono (Set.iUnion₂_subset fun k hk => ?_)
    have hk' : k ∈ patchesMeeting L D := fun h0 => hk (h0.mono_right (hbD x))
    have hGK : 1 ≤ (2 * K) ^ G := Real.one_le_rpow h2K hG
    refine (patchCells_subset hdet (by linarith) hop hD (by linarith) hk').trans ?_
    rintro z ⟨w, hw, hz⟩
    refine ⟨w, hw, ?_⟩
    rw [smul_smul] at hz
    refine ellipsoid_smul_subset x₀ F.A (by positivity) ?_ hz
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
    have h8 : 8 ≤ (2 * K) ^ (3 : ℝ) := by
      calc (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h2K2 (by norm_num)
    have h9 : 1 + 2 * (2 * K) ^ A + (2 * K) ^ A * (2 * K) ^ G ≤
        8 * ((2 * K) ^ A * (2 * K) ^ G) := by
      nlinarith [one_le_mul_of_one_le_of_one_le hAK hGK]
    refine h9.trans ?_
    rw [mul_assoc]
    gcongr
  refine ⟨y, j, hcor', aemeasurable_loadCost hml.level _ hbm hy hj ?_, ?_⟩
  · filter_upwards [hcor'] with x hx
    exact hx.isCurrentField.1
  have hmc : ∀ᵐ x ∂V.law, loadCost F x (F.U * R ^ 2)⁻¹ (b x) (y x) (j x) ≤
      2 * massCost V F (m x) (F.U * R ^ 2) 1 x (b x) (y x) (j x) := by
    filter_upwards [hml.cellEnv.one_le_weight, hml.environment.isSpeedMass] with x hx hs
    exact loadCost_le_massCost hs.area_le ht zero_le_one hx _ _ _
  have hg : ∑' k, g k ≤ ENNReal.ofReal NJ * ℓ *
      (ENNReal.ofReal (Cv * ((2 * K) ^ A) ^ d) * volume (ellipsoid x₀ (R • F.A))) := by
    rw [← tsum_subtype T fun k => ENNReal.ofReal NJ * (volume (patch L k) * ℓ)]
    calc _ = ENNReal.ofReal NJ * ℓ * ∑' k : T, volume (patch L k) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k => by ring
      _ ≤ _ := by
          gcongr
          exact hvol L (R • F.A) _ x₀ D hLp.det_pos.ne' hdet hAK hop hD
  calc ∫⁻ x, loadCost F x (F.U * R ^ 2)⁻¹ (b x) (y x) (j x) ∂V.law
      ≤ 2 * ∫⁻ x, massCost V F (m x) (F.U * R ^ 2) 1 x (b x) (y x) (j x) ∂V.law := by
        rw [← lintegral_const_mul' _ _ (by norm_num)]
        exact lintegral_mono_ae hmc
    _ ≤ 2 * (lossFactor K F.U CR (δ / 2) * (ENNReal.ofReal NJ * ℓ *
        (ENNReal.ofReal (Cv * ((2 * K) ^ A) ^ d) * volume (ellipsoid x₀ (R • F.A))))) := by
        gcongr
        exact hcost.trans (by gcongr)
    _ = ENNReal.ofReal κ' * (lossFactor K F.U CR (δ / 2) * ℓ *
        ENNReal.ofReal ((2 * K) ^ (A * d))) * volume (ellipsoid x₀ (R • F.A)) := by
        rw [← Real.rpow_natCast ((2 * K) ^ A), ← Real.rpow_mul (by linarith), hκ',
          ENNReal.ofReal_mul (by linarith : 0 ≤ Cv),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * NJ),
          ENNReal.ofReal_mul zero_le_two]
        norm_num
        ring
    _ ≤ _ := by
        gcongr
        rw [lossFactor_mul_lossFactor hK hU0, lossFactor_mul_rpow hK hU0.le, add_halves]
        exact const_mul_lossFactor_le hK hU0.le hκ'1

end TrialLoad

end HDHC
