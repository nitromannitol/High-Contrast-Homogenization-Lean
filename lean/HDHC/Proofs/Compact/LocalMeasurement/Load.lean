module

public import HDHC.Defs.Compact.Patches
public import HDHC.Proofs.Compact.LocalMeasurement.Cut
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Compact.RadiusCovering.Cost

/-!
# The corrections of a load and their cost

Helper of `LocalMeasurement.Stmt` (node C17a). The family `𝖸` of C3a applied to the load
`(β ∇η, β K ∇η)`: the support of the correction, its cost on a finite set of cells, and the patch
integrals of the load in terms of the derivatives of `β`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.K11

variable {d n : ℕ} {S : Type*}

/-! ## The load -/

/-- The load `(β ∇η, β K ∇η)`. -/
noncomputable def cutLoad (K : Mat d) (η β : Vec d → ℝ) (y : Vec d) : BlockVec d :=
  (β y • vecGrad η y, K *ᵥ (β y • vecGrad η y))

theorem contDiff_smul_vecGrad {η β : Vec d → ℝ} (hη : ContDiff ℝ ∞ η) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun y => β y • vecGrad η y :=
  hβ.smul (contDiff_vecGrad hη)

theorem contDiff_cutLoad (K : Mat d) {η β : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (cutLoad K η β) :=
  (contDiff_smul_vecGrad hη hβ).prodMk ((mclm K).contDiff.comp (contDiff_smul_vecGrad hη hβ))

theorem cutLoad_eq_zero (K : Mat d) {η β : Vec d → ℝ} {y : Vec d} (hy : y ∉ tsupport η) :
    cutLoad K η β y = 0 := by
  have h0 : fderiv ℝ η y = 0 := by
    have h1 : η =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    rw [h1.fderiv_eq]
    simp
  have h2 : vecGrad η y = 0 := by
    funext j
    simp [vecGrad, h0]
  simp [cutLoad, h2, Prod.ext_iff]

theorem tsupport_cutLoad_subset (K : Mat d) (η β : Vec d → ℝ) :
    tsupport (cutLoad K η β) ⊆ tsupport η :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (cutLoad_eq_zero K h)) (isClosed_tsupport _)

theorem isLoadField_cutLoad (h : ℕ) (K : Mat d) {η β : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hβ : ContDiff ℝ ∞ β) : IsLoadField h (cutLoad K η β) where
  contDiff := (contDiff_cutLoad K hη hβ).of_le (by exact_mod_cast le_top)
  hasCompactSupport := HasCompactSupport.of_support_subset_isCompact hηc
    ((subset_tsupport _).trans (tsupport_cutLoad_subset K η β))

/-! ## Derivatives in linear coordinates -/

theorem coordDeriv_eq_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec d → F} (hf : ContDiff ℝ ∞ f) (L : Mat d) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L j f x = iteratedFDeriv ℝ k f x fun i => L *ᵥ Pi.single (j i) 1 := by
  have h1 : ContDiff ℝ ∞ fun z => f (x + z) := hf.comp (contDiff_const.add contDiff_id)
  have h2 := (mclm L).iteratedFDeriv_comp_right (f := fun z => f (x + z)) h1 0 (i := k)
    (by exact_mod_cast le_top)
  unfold coordDeriv
  change iteratedFDeriv ℝ k ((fun z => f (x + z)) ∘ mclm L) 0 _ = _
  rw [h2, map_zero, iteratedFDeriv_comp_add_left, add_zero]
  rfl

theorem continuous_coordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec d → F} (hf : ContDiff ℝ ∞ f) (L : Mat d) {k : ℕ} (j : Fin k → Fin d) :
    Continuous fun x => coordDeriv L j f x := by
  simp only [coordDeriv_eq_iteratedFDeriv hf]
  exact (ContinuousEval.continuous_eval.comp₂
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)) continuous_const)

theorem coordDeriv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Vec d → F}
    {x : Vec d} (hx : x ∉ tsupport f) (L : Mat d) {k : ℕ} (j : Fin k → Fin d) :
    coordDeriv L j f x = 0 := by
  have h := norm_coordDeriv_le_jet L j f x
  rw [jet_eq_zero hx] at h
  exact norm_le_zero_iff.1 h

/-- `Σ_{|α| ≤ h} |∂_L^α β|²`. -/
noncomputable def derivSq (L : Mat d) (h : ℕ) (β : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d, coordDeriv L j β x ^ 2

theorem derivSq_nonneg (L : Mat d) (h : ℕ) (β : Vec d → ℝ) (x : Vec d) : 0 ≤ derivSq L h β x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_derivSq (L : Mat d) (h : ℕ) {β : Vec d → ℝ} (hβ : ContDiff ℝ ∞ β) :
    Continuous (derivSq L h β) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun j _ =>
    (continuous_coordDeriv hβ L j).pow 2

/-- The number of multi-indices of order at most `h`. -/
def numIdx (d h : ℕ) : ℕ := ∑ i ∈ Finset.range (h + 1), d ^ i

theorem sum_idx_const (h : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range (h + 1), ∑ _j : Fin i → Fin d, c = numIdx d h * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    numIdx, Nat.cast_sum, Finset.sum_mul]

/-- The derivatives of `β` times a component of `A ∇η`. -/
theorem sq_coordDeriv_mul_le {A L : Mat d} {η β : Vec d → ℝ} {C g ρ : ℝ} {h : ℕ}
    (hη : IsCut A η C g h) (hA : Aᵀ = A) (hβ : ContDiff ℝ ∞ β) (hC : 0 ≤ C) (hg : 0 < g)
    (hρ : 0 ≤ ρ) (hρg : ρ + 1 ≤ g) (hL : ∀ w, elen (A⁻¹ *ᵥ (L *ᵥ w)) ≤ ρ * ‖w‖)
    (i : Fin d) {k : ℕ} (hk : k ≤ h) (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L j (fun y => β y * (A *ᵥ vecGrad η y) i) x ^ 2 ≤
      (C * 2 ^ h / g) ^ 2 * (numIdx d h * derivSq L h β x) := by
  set gi : Vec d → ℝ := fun y => fderiv ℝ η y (A *ᵥ Pi.single i 1) with hgi
  have hgs : ContDiff ℝ ∞ gi :=
    (hη.smooth.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const
  have h1 : (fun y => β y * (A *ᵥ vecGrad η y) i) = fun y => β y * gi y := by
    funext y
    rw [mulVec_vecGrad_apply hA]
  rw [h1]
  have hsingle : elen (Pi.single i 1 : Vec d) ≤ 1 := by
    have h2 : elen (Pi.single i 1 : Vec d) ^ 2 = 1 := by
      rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, single_dotProduct, Pi.single_eq_same,
        one_mul]
    exact le_of_eq ((pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1
      (by rw [h2, one_pow]))
  have hjg : ∀ m ≤ h, jet L m gi x ≤ C / g := by
    intro m hm
    refine (hη.jet_dir L ρ hρ hL _ hsingle x m hm).trans ?_
    rw [pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hg _) hg) hg]
    have h3 := pow_le_pow_left₀ (add_nonneg hρ zero_le_one) hρg m
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hg.le)
    linear_combination h4
  set s : ℝ := ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d, |coordDeriv L j β x| with hs
  have hjβ : ∀ l ∈ Finset.range (k + 1), jet L l β x ≤ s := by
    intro l hl
    have hlh : l ∈ Finset.range (h + 1) :=
      Finset.range_mono (Nat.add_le_add_right hk 1) hl
    refine (jet_le_sum_coordDeriv L l β x).trans ?_
    simp only [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => ∑ j : Fin i → Fin d, |coordDeriv L j β x|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hlh
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : |coordDeriv L j (fun y => β y * gi y) x| ≤ C * 2 ^ h / g * s := by
    have h6 := norm_coordDeriv_le_jet L j (fun y => β y * gi y) x
    rw [Real.norm_eq_abs] at h6
    refine h6.trans ((jet_mul_le hβ hgs L k x).trans ?_)
    have h7 : ∀ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * jet L l β x * jet L (k - l) gi x ≤
        (k.choose l : ℝ) * (s * (C / g)) := by
      intro l hl
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hjβ l hl) (hjg _ (by omega))
        (jet_nonneg _ _ _ _) hs0) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum h7).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    have h8 : (2 : ℝ) ^ k ≤ 2 ^ h := pow_le_pow_right₀ one_le_two hk
    have h9 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hs0 (div_nonneg hC hg.le))
    refine h9.trans_eq ?_
    ring
  have h10 : s ^ 2 ≤ numIdx d h * derivSq L h β x := by
    set J : Finset ((i : ℕ) × (Fin i → Fin d)) :=
      (Finset.range (h + 1)).sigma fun _ => Finset.univ with hJ
    have e1 : s = ∑ p ∈ J, |coordDeriv L p.2 β x| := by
      rw [hJ, Finset.sum_sigma]
    have e2 : derivSq L h β x = ∑ p ∈ J, |coordDeriv L p.2 β x| ^ 2 := by
      simp only [sq_abs]
      rw [hJ, Finset.sum_sigma]
      rfl
    have e3 : (J.card : ℝ) = numIdx d h := by
      rw [hJ, Finset.card_sigma]
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, numIdx]
    rw [e1, e2, ← e3]
    exact sq_sum_le_card_mul_sum_sq
  have h11 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rw [sq_abs, mul_pow] at h11
  exact h11.trans (mul_le_mul_of_nonneg_left h10 (sq_nonneg _))

/-- The form of the load `(β ∇η, β K ∇η)` and of its derivatives. -/
theorem form_coordDeriv_cutLoad_le {A L K : Mat d} {η β : Vec d → ℝ} {C g ρ κ0 : ℝ} {h : ℕ}
    (hη : IsCut A η C g h) (hA : Aᵀ = A) (hβ : ContDiff ℝ ∞ β) (hC : 0 ≤ C) (hg : 0 < g)
    (hρ : 0 ≤ ρ) (hρg : ρ + 1 ≤ g) (hL : ∀ w, elen (A⁻¹ *ᵥ (L *ᵥ w)) ≤ ρ * ‖w‖)
    {form : BlockVec d → ℝ} (hκ : 0 ≤ κ0)
    (hform : ∀ w : Vec d, form (w, K *ᵥ w) ≤ κ0 * vecNormSq (A *ᵥ w))
    {k : ℕ} (hk : k ≤ h) (j : Fin k → Fin d) (x : Vec d) :
    form (coordDeriv L j (cutLoad K η β) x) ≤
      κ0 * (d * ((C * 2 ^ h / g) ^ 2 * (numIdx d h * derivSq L h β x))) := by
  have hu := contDiff_smul_vecGrad hη.smooth hβ
  have h1 : coordDeriv L j (cutLoad K η β) x =
      (coordDeriv L j (fun y => β y • vecGrad η y) x,
        K *ᵥ coordDeriv L j (fun y => β y • vecGrad η y) x) := by
    have h2 : coordDeriv L j (cutLoad K η β) x =
        (coordDeriv L j (fun y => β y • vecGrad η y) x,
          coordDeriv L j (fun y => K *ᵥ (β y • vecGrad η y)) x) :=
      coordDeriv_prodMk (f := fun y => β y • vecGrad η y)
        (g := fun y => K *ᵥ (β y • vecGrad η y)) hu ((mclm K).contDiff.comp hu) L j x
    rw [h2, coordDeriv_mulVec hu]
  rw [h1]
  refine (hform _).trans (mul_le_mul_of_nonneg_left ?_ hκ)
  rw [← coordDeriv_mulVec hu]
  have h3 : (fun y => A *ᵥ (β y • vecGrad η y)) = fun y => β y • (A *ᵥ vecGrad η y) := by
    funext y
    rw [mulVec_smul]
  rw [h3]
  have h4 : ContDiff ℝ ∞ fun y => β y • (A *ᵥ vecGrad η y) :=
    hβ.smul (contDiff_mulVec_vecGrad hη.smooth A)
  unfold vecNormSq vecDot
  refine (Finset.sum_le_card_nsmul _ _ ((C * 2 ^ h / g) ^ 2 * (numIdx d h * derivSq L h β x))
    fun i _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [coordDeriv_apply h4, ← sq]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact sq_coordDeriv_mul_le hη hA hβ hC hg hρ hρg hL i hk j x

/-! ## The patches -/

/-- The number of patches that hold one point is at most `(16 d + 1)^d`. -/
theorem tsum_indicator_patch_le (hd : 1 ≤ d) {L : Mat d} (hL : IsUnit L.det)
    (g : Vec d → ℝ≥0∞) (x : Vec d) :
    ∑' k, (patch L k).indicator g x ≤ ((16 * d + 1) ^ d : ℕ) * g x := by
  have hϱ : 0 < patchMesh d := by
    unfold patchMesh
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hinv : (patchMesh d)⁻¹ = 4 * √d := by
    unfold patchMesh
    rw [inv_inv]
  have hsq : √(d : ℝ) ≤ d := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
    exact le_self_pow₀ (by exact_mod_cast hd) two_ne_zero
  set c : Vec d := (patchMesh d)⁻¹ • (L⁻¹ *ᵥ x) with hc
  set J : Finset (Fin d → ℤ) :=
    Finset.Icc (fun i => ⌈c i - 8 * d⌉) (fun i => ⌈c i - 8 * d⌉ + 16 * d) with hJ
  have hsupp : ∀ k ∉ J, (patch L k).indicator g x = 0 := by
    intro k hk
    refine Set.indicator_of_notMem (fun hx => hk ?_) g
    obtain ⟨w, hw, hxw⟩ := hx
    have h1 : (patchMesh d)⁻¹ • (L⁻¹ *ᵥ x) = intVec k + (8 * √d) • w := by
      rw [hxw, patchCenter, mulVec_add, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hL,
        one_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec,
        smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hϱ.ne', one_smul, hinv]
      congr 2
      ring
    have h2 : ∀ i, |c i - k i| ≤ 8 * d := by
      intro i
      have h3 : c i - k i = 8 * √d * w i := by
        rw [hc, h1]
        simp [intVec]
      have h4 : |w i| ≤ 1 := by
        have h5 : elen w ^ 2 < 1 := by rwa [elen_sq]
        have h6 : elen w ≤ 1 := by nlinarith [elen_nonneg w]
        exact (abs_apply_le_elen w i).trans h6
      rw [h3, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * √d)]
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
      linarith
    rw [hJ, Finset.mem_Icc]
    constructor
    · intro i
      refine Int.ceil_le.2 ?_
      have := (abs_le.1 (h2 i)).2
      linarith
    · intro i
      have h3 := (abs_le.1 (h2 i)).1
      have h4 := Int.le_ceil (c i - 8 * d)
      have h5 : (k i : ℝ) ≤ (⌈c i - 8 * d⌉ : ℝ) + 16 * d := by linarith
      exact_mod_cast h5
  rw [tsum_eq_sum hsupp]
  have hcard : J.card = (16 * d + 1) ^ d := by
    rw [hJ, Pi.card_Icc]
    have h : ∀ i : Fin d, (Finset.Icc ⌈c i - 8 * d⌉ (⌈c i - 8 * d⌉ + 16 * d)).card =
        16 * d + 1 := fun i => by
      rw [Int.card_Icc]
      omega
    rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  refine (Finset.sum_le_card_nsmul _ _ (g x) fun k _ => ?_).trans_eq (by
    rw [hcard, nsmul_eq_mul])
  exact Set.indicator_le_self _ _ _

theorem isOpen_patch {L : Mat d} (hL : IsUnit L.det) (k : Fin d → ℤ) : IsOpen (patch L k) := by
  have h2 : IsUnit ((2 : ℝ) • L).det := by
    rw [det_smul]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ two_ne_zero)).mul hL
  have h : patch L k = (fun x => ((2 : ℝ) • L)⁻¹ *ᵥ (x - patchCenter L k)) ⁻¹'
      {w | vecNormSq w < 1} := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_preimage, add_sub_cancel_left, mulVec_mulVec, nonsing_inv_mul _ h2, one_mulVec]
      exact hw
    · intro hx
      refine ⟨_, hx, ?_⟩
      rw [mulVec_mulVec, mul_nonsing_inv _ h2, one_mulVec, add_sub_cancel]
  rw [h]
  refine IsOpen.preimage ((mclm _).continuous.comp (continuous_id.sub continuous_const)) ?_
  refine isOpen_lt ?_ continuous_const
  unfold vecNormSq vecDot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

/-- The patch integrals against variables that are at most `Λ` where they are used. -/
theorem tsum_patchIntegral_le (hd : 1 ≤ d) {L : Mat d} (hL : IsUnit L.det)
    {form : BlockVec d → ℝ} (hcont : Continuous form) (hform0 : form 0 = 0) {h : ℕ}
    {b : Vec d → BlockVec d} (hb : ContDiff ℝ ∞ b) {Z : (Fin d → ℤ) → ℝ≥0∞} {Λ : ℝ≥0∞}
    (hZ : ∀ k, (patch L k ∩ tsupport b).Nonempty → Z k ≤ Λ) {Q : Vec d → ℝ≥0∞}
    (hQ : ∀ x, ∀ i ∈ Finset.range (h + 1), ∀ j : Fin i → Fin d,
      ENNReal.ofReal (form (coordDeriv L j b x)) ≤ (tsupport b).indicator Q x) :
    ∑' k, Z k * patchIntegral form L h b k ≤
      Λ * (((16 * d + 1) ^ d : ℕ) * (numIdx d h * ∫⁻ x in tsupport b, Q x)) := by
  set g : Vec d → ℝ≥0∞ := fun x => ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d,
    ENNReal.ofReal (form (coordDeriv L j b x)) with hg
  have hmeas : ∀ i (j : Fin i → Fin d),
      Measurable fun x => ENNReal.ofReal (form (coordDeriv L j b x)) := fun i j =>
    ENNReal.measurable_ofReal.comp (hcont.comp (continuous_coordDeriv hb L j)).measurable
  have hgm : Measurable g :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hmeas i j
  have hPI : ∀ k, patchIntegral form L h b k = ∫⁻ x in patch L k, g x := by
    intro k
    unfold patchIntegral
    rw [hg, lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hmeas i j]
    exact Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hmeas i j).symm
  have hg0 : ∀ x ∉ tsupport b, g x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [coordDeriv_eq_zero hx, hform0, ENNReal.ofReal_zero]
  have hterm : ∀ k, Z k * patchIntegral form L h b k ≤ Λ * ∫⁻ x in patch L k, g x := by
    intro k
    rw [hPI]
    by_cases hk : (patch L k ∩ tsupport b).Nonempty
    · exact mul_le_mul' (hZ k hk) le_rfl
    · have h1 : ∫⁻ x in patch L k, g x = 0 := by
        refine setLIntegral_eq_zero (isOpen_patch hL k).measurableSet fun x hx => ?_
        exact hg0 x fun h' => hk ⟨x, hx, h'⟩
      rw [h1, mul_zero, mul_zero]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  have h2 : ∑' k, ∫⁻ x in patch L k, g x = ∫⁻ x, ∑' k, (patch L k).indicator g x := by
    rw [lintegral_tsum fun k => (hgm.indicator (isOpen_patch hL k).measurableSet).aemeasurable]
    exact tsum_congr fun k => (lintegral_indicator (isOpen_patch hL k).measurableSet g).symm
  rw [h2]
  refine (lintegral_mono fun x => tsum_indicator_patch_le hd hL g x).trans ?_
  rw [lintegral_const_mul _ hgm]
  refine mul_le_mul' le_rfl ?_
  have h3 : ∀ x, g x ≤ (tsupport b).indicator (fun x => (numIdx d h : ℝ≥0∞) * Q x) x := by
    intro x
    by_cases hx : x ∈ tsupport b
    · rw [Set.indicator_of_mem hx]
      refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ =>
        (hQ x i hi j).trans_eq (Set.indicator_of_mem hx Q)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, numIdx, Nat.cast_sum, Finset.sum_mul]
    · rw [hg0 x hx]
      exact zero_le
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_indicator (isClosed_tsupport _).measurableSet,
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]

/-! ## The corrections -/

/-- The sum of the corrections of a load is a correction supported near the load. -/
theorem isCorrection_sum {L : Mat d} {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S} {x : Sample d S}
    (hcorr : ∀ k b, IsLoadField h b →
      IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x))
    (hzero : ∀ k b, IsLoadField h b → Disjoint (patch L k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0)
    {b : Vec d → BlockVec d} (hb : IsLoadField h b) {Nc : Set (Fin d → ℤ)}
    (hfin : {k | (patch L k ∩ tsupport b).Nonempty}.Finite)
    (hNc : ∀ k, (patch L k ∩ tsupport b).Nonempty → patchCells L Γ k ⊆ Nc) :
    IsCorrection Nc (Y.sumVolt b x) (Y.sumCurrent b x) := by
  classical
  set J := hfin.toFinset with hJ
  have hout : ∀ k ∉ J, Y.volt k b x = 0 ∧ Y.current k b x = 0 := by
    intro k hk
    refine hzero k b hb (Set.disjoint_iff_inter_eq_empty.2 ?_)
    rw [← Set.not_nonempty_iff_eq_empty]
    exact fun h' => hk (hfin.mem_toFinset.2 h')
  have hv : Y.sumVolt b x = (1 : ℝ) • ∑ k ∈ J, Y.volt k b x := by
    funext y
    rw [one_smul, Finset.sum_apply]
    exact tsum_eq_sum fun k hk => by rw [(hout k hk).1, Pi.zero_apply]
  have hc : Y.sumCurrent b x = (1 : ℝ) • ∑ k ∈ J, Y.current k b x := by
    funext z a
    rw [one_smul, Finset.sum_apply, Finset.sum_apply]
    exact tsum_eq_sum fun k hk => by rw [(hout k hk).2, Pi.zero_apply, Pi.zero_apply]
  rw [hv, hc]
  refine CompactK2.isCorrection_smul_sum J 1 fun k hk => ?_
  have h1 := hcorr k b hb
  have h2 := hNc k (hfin.mem_toFinset.1 hk)
  exact ⟨h1.isCurrentField, fun z hz => h1.current_eq_zero z fun h' => hz (h2 h'),
    fun z hz => h1.volt_eq_zero z fun h' => hz (h2 h')⟩

end HDHC.K11
