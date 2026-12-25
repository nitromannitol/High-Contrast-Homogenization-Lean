module

public import HDHC.Proofs.Compact.LocalMeasurement.Core
public import HDHC.Proofs.Compact.LocalMeasurement.Load
public import HDHC.Proofs.Compact.LocalMeasurement.Smooth

/-!
# One sample: the loads, their corrections and the combination

Helper of `LocalMeasurement.Stmt`. The cost of the correction of one smoothed load, the cost of the
part of the flat datum that is not smooth, and the sum of all of them in the estimate for one
sample.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC.K11

variable {d n : ℕ} {S : Type*}

/-! ## Boxes in the eigenvectors -/

/-- The box with the half-sides `r i + l g a i`. -/
def region (O : Mat d) (y₁ : Vec d) (r a : Fin d → ℝ) (g l : ℝ) : Set (Vec d) :=
  {y | ∀ i, |(Oᵀ *ᵥ (y - y₁)) i| ≤ r i + l * (g * a i)}

/-- The open box `𝒰` on which C14 and C15 are used. -/
def openRegion (O : Mat d) (y₁ : Vec d) (r a : Fin d → ℝ) (g : ℝ) : Set (Vec d) :=
  {y | ∀ i, |(Oᵀ *ᵥ (y - y₁)) i| < r i + 11 / 12 * (g * a i)}

theorem isOpen_openRegion (O : Mat d) (y₁ : Vec d) (r a : Fin d → ℝ) (g : ℝ) :
    IsOpen (openRegion O y₁ r a g) := by
  have h : openRegion O y₁ r a g = ⋂ i, {y | |(Oᵀ *ᵥ (y - y₁)) i| < r i + 11 / 12 * (g * a i)} := by
    ext y
    simp [openRegion]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((continuous_apply i).comp ((mclm Oᵀ).continuous.comp
    (continuous_id.sub continuous_const))).abs

theorem abs_coord_add_le {O : Mat d} {y₁ p q : Vec d} {i : Fin d} {c : ℝ}
    (h : |(Oᵀ *ᵥ (p - q)) i| ≤ c) :
    |(Oᵀ *ᵥ (p - y₁)) i| ≤ |(Oᵀ *ᵥ (q - y₁)) i| + c := by
  have h1 : (Oᵀ *ᵥ (p - y₁)) i = (Oᵀ *ᵥ (q - y₁)) i + (Oᵀ *ᵥ (p - q)) i := by
    rw [← Pi.add_apply, ← mulVec_add]
    congr 2
    abel
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add le_rfl h)

/-- What is used of the eigenvectors and the width. -/
structure IsFrame (A O : Mat d) (a r : Fin d → ℝ) (g : ℝ) : Prop where
  eigen : IsEigenbasis A O a
  pos : ∀ i, 0 < a i
  unit : IsUnit A.det
  half : ∀ i, 0 ≤ r i
  gpos : 0 < g
  wide : ∀ i, 60 * d ≤ g * a i

namespace IsFrame

variable {A O : Mat d} {a r : Fin d → ℝ} {g : ℝ}

/-- A step measured by `A⁻¹`. -/
theorem abs_coord_step (h : IsFrame A O a r g) {p q : Vec d} {μ : ℝ}
    (hpq : elen (A⁻¹ *ᵥ (p - q)) ≤ μ * g) (i : Fin d) :
    |(Oᵀ *ᵥ (p - q)) i| ≤ μ * (g * a i) := by
  refine (abs_orthogonal_mulVec_le h.eigen (fun i => (h.pos i).le) h.unit (p - q) i).trans ?_
  refine (mul_le_mul_of_nonneg_left hpq (h.pos i).le).trans_eq ?_
  ring

/-- A step of bounded Euclidean length. -/
theorem abs_coord_step_euc (h : IsFrame A O a r g) {p q : Vec d} (hpq : elen (p - q) ≤ 5 * d)
    (i : Fin d) : |(Oᵀ *ᵥ (p - q)) i| ≤ 1 / 12 * (g * a i) := by
  have h1 : Oᵀᵀ * Oᵀ = 1 := by
    rw [transpose_transpose]; exact mul_eq_one_comm.1 h.eigen.1
  refine (abs_apply_le_elen _ i).trans ?_
  rw [elen_orthogonal_mulVec h1]
  have := h.wide i
  linarith

end IsFrame

/-! ## Finitely many cells -/

theorem finite_cellsMeeting {D : Set (Vec d)} {y₁ : Vec d} {R : ℝ}
    (h : ∀ y ∈ D, ‖y - y₁‖ ≤ R) : (cellsMeeting D).Finite := by
  set c : ℝ := ‖y₁‖ + R + 1 with hc
  refine (Set.finite_Icc (fun _ : Fin d => -⌈c⌉) (fun _ => ⌈c⌉)).subset fun z hz => ?_
  obtain ⟨y, hy, hyD⟩ := hz
  have hz' : ∀ i, |(z i : ℝ)| ≤ c := by
    intro i
    have h1 := h _ hyD
    have h2 : ‖(intVec z + y) i‖ ≤ ‖y₁‖ + R := by
      refine (norm_le_pi_norm _ i).trans ?_
      have := norm_le_norm_add_norm_sub' (intVec z + y) y₁
      linarith
    have h3 := abs_le.1 (hy i)
    rw [Pi.add_apply, Real.norm_eq_abs] at h2
    have h4 := abs_le.1 h2
    simp only [intVec] at h4
    rw [abs_le]
    constructor <;> linarith
  have hce := Int.le_ceil c
  constructor
  · intro i
    have h1 := (abs_le.1 (hz' i)).1
    have h2 : ((-⌈c⌉ : ℤ) : ℝ) ≤ (z i : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · intro i
    exact_mod_cast (abs_le.1 (hz' i)).2.trans hce

theorem norm_sub_le_of_frameBox {O : Mat d} (hO : Oᵀ * O = 1) {y₁ y : Vec d} {r : Fin d → ℝ}
    (h : y ∈ frameBox O y₁ r) : ‖y - y₁‖ ≤ √d * ∑ i, |r i| := by
  have h1 : Oᵀᵀ * Oᵀ = 1 := by
    rw [transpose_transpose]; exact mul_eq_one_comm.1 hO
  refine (norm_le_elen _).trans ?_
  rw [← elen_orthogonal_mulVec h1]
  refine elen_le_of_abs_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun i => ?_
  exact ((h i).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-! ## Patches that meet a bounded set -/

theorem abs_sub_le_of_mem_patch (hd : 1 ≤ d) {L : Mat d} (hL : IsUnit L.det) {k : Fin d → ℤ}
    {x : Vec d} (hx : x ∈ patch L k) (i : Fin d) :
    |(patchMesh d)⁻¹ * (L⁻¹ *ᵥ x) i - k i| ≤ 8 * d := by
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
  obtain ⟨w, hw, hxw⟩ := hx
  have h1 : (patchMesh d)⁻¹ • (L⁻¹ *ᵥ x) = intVec k + (8 * √d) • w := by
    rw [hxw, patchCenter, mulVec_add, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hL,
      one_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec,
      smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hϱ.ne', one_smul, hinv]
    congr 2
    ring
  have h3 : (patchMesh d)⁻¹ * (L⁻¹ *ᵥ x) i - k i = 8 * √d * w i := by
    have h4 := congrFun h1 i
    rw [Pi.smul_apply, smul_eq_mul] at h4
    rw [h4]
    simp [intVec]
  have h4 : |w i| ≤ 1 := by
    have h5 : elen w ^ 2 < 1 := by rwa [elen_sq]
    have h6 : elen w ≤ 1 := by nlinarith [elen_nonneg w]
    exact (abs_apply_le_elen w i).trans h6
  rw [h3, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * √d)]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  linarith

theorem finite_patches (hd : 1 ≤ d) {L : Mat d} (hL : IsUnit L.det) {D : Set (Vec d)}
    (hD : IsCompact D) : {k | (patch L k ∩ D).Nonempty}.Finite := by
  have hc : Continuous fun x : Vec d => (patchMesh d)⁻¹ • (L⁻¹ *ᵥ x) :=
    Continuous.const_smul (show Continuous fun x : Vec d => L⁻¹ *ᵥ x from
      (mclm L⁻¹).continuous) (patchMesh d)⁻¹
  obtain ⟨R, hR⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
  set c : ℝ := R + 8 * d with hcc
  refine (Set.finite_Icc (fun _ : Fin d => -⌈c⌉) (fun _ => ⌈c⌉)).subset fun k hk => ?_
  obtain ⟨x, hxp, hxD⟩ := hk
  have hk' : ∀ i, |(k i : ℝ)| ≤ c := by
    intro i
    have h1 := abs_sub_le_of_mem_patch hd hL hxp i
    have h2 := (norm_le_pi_norm _ i).trans (hR x hxD)
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at h2
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith
  have hce := Int.le_ceil c
  constructor
  · intro i
    have h1 := (abs_le.1 (hk' i)).1
    have h2 : ((-⌈c⌉ : ℤ) : ℝ) ≤ (k i : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · intro i
    exact_mod_cast (abs_le.1 (hk' i)).2.trans hce

/-- The cells of the region of a patch that meets `D` are near `D`. -/
theorem elen_sub_le_of_patchCells {L A : Mat d} {Γ ρ : ℝ} (hΓ : 0 ≤ Γ)
    (hρ : 0 ≤ ρ) (hLA : ∀ w, elen (A⁻¹ *ᵥ (L *ᵥ w)) ≤ ρ * ‖w‖) {k : Fin d → ℤ}
    {q : Vec d} (hq : q ∈ patch L k) {z : Fin d → ℤ} (hz : z ∈ patchCells L Γ k) :
    ∃ y ∈ closedCell d, elen (A⁻¹ *ᵥ (intVec z + y - q)) ≤ ρ * (Γ + 2) := by
  obtain ⟨y, hy, w, hw, hzw⟩ := hz
  obtain ⟨u, hu, hqu⟩ := hq
  refine ⟨y, hy, ?_⟩
  have h1 : intVec z + y - q = L *ᵥ (Γ • w - (2 : ℝ) • u) := by
    rw [hzw, hqu, mulVec_sub, mulVec_smul, mulVec_smul, smul_mulVec, smul_mulVec]
    abel
  have h2 : ∀ v : Vec d, vecNormSq v < 1 → elen v ≤ 1 := by
    intro v hv
    have h3 : elen v ^ 2 < 1 := by rwa [elen_sq]
    nlinarith [elen_nonneg v]
  rw [h1]
  refine (hLA _).trans (mul_le_mul_of_nonneg_left ?_ hρ)
  refine (norm_le_elen _).trans ((elen_sub_le _ _).trans ?_)
  rw [elen_smul, elen_smul, abs_of_nonneg hΓ, abs_two]
  have h4 := mul_le_mul_of_nonneg_left (h2 w hw) hΓ
  have h5 := h2 u hu
  linarith

/-! ## One smoothed load -/

theorem continuous_form [MeasurableSpace S] (F : Level d n S) : Continuous F.form := by
  have h1 : ∀ (M : Mat d) (f g : BlockVec d → Vec d), Continuous f → Continuous g →
      Continuous fun b => f b ⬝ᵥ M *ᵥ g b := by
    intro M f g hf hg
    unfold dotProduct mulVec dotProduct
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hg))
  have h2 : Continuous fun b : BlockVec d => b.2 - F.Km *ᵥ b.1 :=
    continuous_snd.sub ((mclm F.Km).continuous.comp continuous_fst)
  unfold Level.form meanForm
  exact ((h1 _ _ _ continuous_fst continuous_fst).add (h1 _ _ _ h2 h2)).div_const _

theorem form_zero [MeasurableSpace S] (F : Level d n S) : F.form 0 = 0 := by
  simp [Level.form, meanForm]

/-- The correction of the load `(β ∇η, β K ∇η)` and its cost on the cells of `Nc`. -/
theorem exists_load_correction [MeasurableSpace S] (hd : 1 ≤ d) {V : CellEnv d S}
    {F Gj : Level d n S} {m : Contact d n → ℝ} {t : ℝ} (ht : 0 < t) {x : Sample d S}
    (hm : ∀ y, 0 ≤ m y) (hn : ∀ z, IsNetwork (F.field x z))
    (hi : ∀ z, IsIrreducible (F.field x z))
    {L : Mat d} (hL : IsUnit L.det) {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S}
    (hcorr : ∀ k b, IsLoadField h b →
      IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x))
    (hzero : ∀ k b, IsLoadField h b → Disjoint (patch L k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0)
    {Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞}
    (hload : ∀ b, IsLoadField h b →
      massCost V F m t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤
        ∑' k, Z k x * patchIntegral Gj.form L h b k)
    {η β : Vec d → ℝ} {C g ρ κ0 Λz Qj : ℝ} (hη : IsCut F.A η C g h) (hA : F.Aᵀ = F.A)
    (hηc : HasCompactSupport η) (hβ : ContDiff ℝ ∞ β) (hC : 0 ≤ C) (hg : 0 < g) (hρ : 0 ≤ ρ)
    (hρg : ρ + 1 ≤ g) (hLA : ∀ w, elen (F.A⁻¹ *ᵥ (L *ᵥ w)) ≤ ρ * ‖w‖) (hκ : 0 ≤ κ0)
    (hform : ∀ w : Vec d, Gj.form (w, F.Km *ᵥ w) ≤ κ0 * vecNormSq (F.A *ᵥ w))
    (hΛ : 0 ≤ Λz) (hQj : 0 ≤ Qj)
    (hZ : ∀ k, (patch L k ∩ tsupport η).Nonempty → Z k x ≤ ENNReal.ofReal Λz)
    {𝒰 : Set (Vec d)} (hsupp : tsupport η ⊆ 𝒰)
    (hQ : ∫⁻ y in 𝒰, ENNReal.ofReal (derivSq L h β y) ≤ ENNReal.ofReal Qj)
    (Nc : Finset (Fin d → ℤ))
    (hNc : ∀ k, (patch L k ∩ tsupport η).Nonempty → patchCells L Γ k ⊆ Nc) :
    ∃ (y : Contact d n → ℝ) (hc : (Fin d → ℤ) → Terminal d n → ℝ),
      IsCorrection (Nc : Set (Fin d → ℤ)) y hc ∧
      ∑ z ∈ Nc, (unitPrice F.U (F.field x z)
          (cellFlatVolt (cutLoad F.Km η β (intVec z)).1 + cellVolt y z)
          (flatCurrent (cutLoad F.Km η β (intVec z)).2 + hc z) +
        t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2) ≤
        Λz * ((16 * d + 1) ^ d : ℕ) * (numIdx d h) ^ 2 *
          (κ0 * d * (C * 2 ^ h / g) ^ 2) * Qj := by
  set b : Vec d → BlockVec d := cutLoad F.Km η β with hb
  have hbs : ContDiff ℝ ∞ b := contDiff_cutLoad _ hη.smooth hβ
  have hbl : IsLoadField h b := isLoadField_cutLoad h _ hη.smooth hηc hβ
  have hbt : tsupport b ⊆ tsupport η := tsupport_cutLoad_subset _ _ _
  have hmeet : ∀ k, (patch L k ∩ tsupport b).Nonempty → (patch L k ∩ tsupport η).Nonempty :=
    fun k hk => hk.mono (Set.inter_subset_inter_right _ hbt)
  have hfin : {k | (patch L k ∩ tsupport b).Nonempty}.Finite :=
    finite_patches hd hL hbl.hasCompactSupport.isCompact
  have hcor : IsCorrection (Nc : Set (Fin d → ℤ)) (Y.sumVolt b x) (Y.sumCurrent b x) :=
    isCorrection_sum hcorr hzero hbl hfin fun k hk => hNc k (hmeet k hk)
  refine ⟨Y.sumVolt b x, Y.sumCurrent b x, hcor, ?_⟩
  set y := Y.sumVolt b x with hy
  set hc := Y.sumCurrent b x with hhc
  set K1 : ℝ := κ0 * d * (C * 2 ^ h / g) ^ 2 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set Qf : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (K1 * numIdx d h) *
    ENNReal.ofReal (derivSq L h β y) with hQf
  have hQb : ∀ y, ∀ i ∈ Finset.range (h + 1), ∀ j : Fin i → Fin d,
      ENNReal.ofReal (Gj.form (coordDeriv L j b y)) ≤ (tsupport b).indicator Qf y := by
    intro y i hi' j
    by_cases hy' : y ∈ tsupport b
    · rw [Set.indicator_of_mem hy', hQf]
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (form_coordDeriv_cutLoad_le hη hA hβ hC hg hρ hρg hLA hκ hform
        (by rw [Finset.mem_range] at hi'; omega) j y).trans_eq ?_
      rw [hK1]
      ring
    · rw [coordDeriv_eq_zero hy', form_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hsum := tsum_patchIntegral_le (h := h) hd hL (continuous_form Gj) (form_zero Gj) hbs
    (Z := fun k => Z k x) (Λ := ENNReal.ofReal Λz) (fun k hk => hZ k (hmeet k hk)) hQb
  have hint : ∫⁻ y in tsupport b, Qf y ≤ ENNReal.ofReal (K1 * numIdx d h * Qj) := by
    rw [hQf, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (show 0 ≤ K1 * numIdx d h by positivity)]
    exact mul_le_mul' le_rfl ((lintegral_mono_set (hbt.trans hsupp)).trans hQ)
  have hcost := (hload b hbl).trans (hsum.trans (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hint))))
  -- the terms of the cells of `Nc`
  have hzt : ∀ z, IsZeroTotal (flatCurrent (b (intVec z)).2 + hc z) := fun z => by
    have h1 := isZeroTotal_flatCurrent (n := n) (b (intVec z)).2
    have h2 := hcor.isCurrentField.1 z
    unfold IsZeroTotal at h1 h2 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  have hprice : ∀ z, 0 ≤ unitPrice F.U (F.field x z)
      (cellFlatVolt (b (intVec z)).1 + cellVolt y z)
      (flatCurrent (b (intVec z)).2 + hc z) := fun z =>
    PriceN2.price_nonneg (hn z) (hi z) _ (PriceN2.isZeroTotal_smul (hzt z) _)
  have hface : ∀ z, 0 ≤ t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2 := fun z =>
    mul_nonneg (inv_nonneg.2 ht.le) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hm _) (sq_nonneg _))
  have hlow : ENNReal.ofReal (∑ z ∈ Nc, (unitPrice F.U (F.field x z)
      (cellFlatVolt (b (intVec z)).1 + cellVolt y z)
      (flatCurrent (b (intVec z)).2 + hc z) + t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2)) ≤
      massCost V F m t 0 x b y hc := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => add_nonneg (hprice z) (hface z)]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum Nc)
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add (hprice z) (hface z)]
    rfl
  have h3 := hlow.trans hcost
  have h4 : ENNReal.ofReal Λz * (((16 * d + 1) ^ d : ℕ) * ((numIdx d h : ℝ≥0∞) *
      ENNReal.ofReal (K1 * numIdx d h * Qj))) =
      ENNReal.ofReal (Λz * ((16 * d + 1) ^ d : ℕ) * (numIdx d h) ^ 2 * K1 * Qj) := by
    rw [← ENNReal.ofReal_natCast ((16 * d + 1) ^ d), ← ENNReal.ofReal_natCast (numIdx d h),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hΛ]
    congr 1
    ring
  rw [h4, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-! ## The part of the flat datum that is not smooth -/

theorem price_flat_le {U cU : ℝ} {A : CellMap d n}
    (hcU : 0 ≤ cU)
    (hUP : ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
      unitPrice U A ℓ h ≤ cU * (b ^ 2 + currentNormSq h))
    (ρ : ℝ) {p q : Vec d} {β1 β2 : ℝ} (hp : elen p ≤ β1) (hq : elen q ≤ β2) :
    unitPrice U A (cellFlatVolt (ρ • p)) (flatCurrent (ρ • q)) ≤
      cU * (β1 ^ 2 + 2 * d * β2 ^ 2) * ρ ^ 2 := by
  have h1 := hUP (cellFlatVolt (ρ • p)) (flatCurrent (ρ • q)) _ (elen_nonneg _)
    (hasLipBound_cellFlatVolt _) (isZeroTotal_flatCurrent _)
  refine h1.trans ?_
  have h2 : elen (ρ • p) ^ 2 ≤ ρ ^ 2 * β1 ^ 2 := by
    rw [elen_smul, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (elen_nonneg _) hp 2) (sq_nonneg _)
  have h3 : currentNormSq (flatCurrent (n := n) (ρ • q)) ≤ 2 * d * (ρ ^ 2 * β2 ^ 2) := by
    refine (currentNormSq_flatCurrent_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [elen_smul, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (elen_nonneg _) hq 2) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hcU).trans_eq ?_
  ring

/-! ## The sum of the corrections -/

/-- The data of the smooth parts and of the rest, added. -/
theorem exists_total_correction {ι : Type*} (J : Finset ι) {B Fx : (Fin d → ℤ) → CellMap d n}
    {U t σ : ℝ} (ht : 0 < t) {m : Contact d n → ℝ} (hm : ∀ y, 0 ≤ m y)
    (hn : ∀ z, IsNetwork (Fx z)) (hi : ∀ z, IsIrreducible (Fx z))
    (hσ : ∀ z (v w : Terminal d n → ℝ), IsZeroTotal w →
      unitPrice U (B z) v (σ • w) = unitPrice U (Fx z) v w)
    (Nc : Finset (Fin d → ℤ)) (y : ι → Contact d n → ℝ)
    (h : ι → (Fin d → ℤ) → Terminal d n → ℝ)
    (hcor : ∀ j ∈ J, IsCorrection (Nc : Set (Fin d → ℤ)) (y j) (h j))
    (p q : ι → (Fin d → ℤ) → Vec d) (p0 q0 : (Fin d → ℤ) → Vec d)
    (cost : ι → ℝ) (flat : ℝ)
    (hcost : ∀ j ∈ J, ∑ z ∈ Nc, (unitPrice U (Fx z)
        (cellFlatVolt (p j z) + cellVolt (y j) z) (flatCurrent (q j z) + h j z) +
      t⁻¹ * faceSum z fun y' => m y' * y j y' ^ 2) ≤ cost j)
    (hflat : ∑ z ∈ Nc, unitPrice U (Fx z) (cellFlatVolt (p0 z)) (flatCurrent (q0 z)) ≤ flat) :
    ∃ (Y : Contact d n → ℝ) (Hc : (Fin d → ℤ) → Terminal d n → ℝ),
      IsCurrentField Hc ∧ (∀ z ∉ Nc, Hc z = 0) ∧ Fits Nc Y ∧
      ∑ z ∈ Nc, (unitPrice U (B z) (cellFlatVolt (p0 z + ∑ j ∈ J, p j z) + cellVolt Y z)
          (σ • flatCurrent (q0 z + ∑ j ∈ J, q j z) + σ • Hc z) +
        t⁻¹ * ∑ a, m (glue z a) * Y (glue z a) ^ 2) ≤
        (J.card + 1) * flat + 2 * (J.card + 1) * ∑ j ∈ J, cost j := by
  set Y : Contact d n → ℝ := (1 : ℝ) • ∑ j ∈ J, y j with hY
  set Hc : (Fin d → ℤ) → Terminal d n → ℝ := (1 : ℝ) • ∑ j ∈ J, h j with hHc
  have hC : IsCorrection (Nc : Set (Fin d → ℤ)) Y Hc := CompactK2.isCorrection_smul_sum J 1 hcor
  have hfit : Fits Nc Y := by
    intro z a hza
    by_contra hz
    exact hza (congrFun (hC.volt_eq_zero z (by simpa using hz)) a)
  refine ⟨Y, Hc, hC.isCurrentField, fun z hz => hC.current_eq_zero z (by simpa using hz), hfit, ?_⟩
  have hcsum : ∀ (s : Finset ι) (f : ι → Vec d),
      cellFlatVolt (n := n) (∑ j ∈ s, f j) = ∑ j ∈ s, cellFlatVolt (f j) := by
    intro s f
    funext a
    rw [Finset.sum_apply]
    simp only [cellFlatVolt, vecDot_eq_dotProduct, sum_dotProduct]
  have hfsum : ∀ (s : Finset ι) (f : ι → Vec d),
      flatCurrent (n := n) (∑ j ∈ s, f j) = ∑ j ∈ s, flatCurrent (f j) := by
    intro s f
    funext a
    rw [Finset.sum_apply]
    simp only [flatCurrent, vecDot_eq_dotProduct, sum_dotProduct, Finset.mul_sum]
  -- one term for the rest and one for each smooth part
  classical
  set f : (Fin d → ℤ) → Option ι → Terminal d n → ℝ := fun z o =>
    o.elim (cellFlatVolt (p0 z)) fun j => cellFlatVolt (p j z) + cellVolt (y j) z with hf
  set w : (Fin d → ℤ) → Option ι → Terminal d n → ℝ := fun z o =>
    o.elim (flatCurrent (q0 z)) fun j =>
      if j ∈ J then flatCurrent (q j z) + h j z else 0 with hw
  have hwzt : ∀ z o, IsZeroTotal (w z o) := by
    intro z o
    cases o with
    | none => exact isZeroTotal_flatCurrent _
    | some j =>
      simp only [hw, Option.elim]
      split_ifs with hj
      · have h1 := isZeroTotal_flatCurrent (n := n) (q j z)
        have h2 := (hcor j hj).isCurrentField.1 z
        unfold IsZeroTotal at h1 h2 ⊢
        simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
      · simp [IsZeroTotal]
  have hwnone : ∀ z, w z none = flatCurrent (q0 z) := fun z => rfl
  have hwsome : ∀ z, ∀ j ∈ J, w z (some j) = flatCurrent (q j z) + h j z := fun z j hj => by
    simp only [hw, Option.elim, ite_eq_left hj]
  have hfe : ∀ z, cellFlatVolt (p0 z + ∑ j ∈ J, p j z) + cellVolt Y z =
      ∑ o ∈ J.insertNone, f z o := by
    intro z
    rw [Finset.sum_insertNone]
    have h1 : cellFlatVolt (n := n) (p0 z + ∑ j ∈ J, p j z) =
        cellFlatVolt (p0 z) + ∑ j ∈ J, cellFlatVolt (p j z) := by
      rw [← hcsum]
      funext a
      simp only [cellFlatVolt, vecDot_eq_dotProduct, add_dotProduct, Pi.add_apply]
    have h2 : cellVolt Y z = ∑ j ∈ J, cellVolt (y j) z := by
      funext a
      rw [Finset.sum_apply, hY, one_smul]
      simp only [cellVolt, Finset.sum_apply]
    simp only [hf, Option.elim]
    rw [h1, h2, Finset.sum_add_distrib, add_assoc]
  have hwe : ∀ z, flatCurrent (q0 z + ∑ j ∈ J, q j z) + Hc z = ∑ o ∈ J.insertNone, w z o := by
    intro z
    rw [Finset.sum_insertNone, hwnone, Finset.sum_congr rfl (hwsome z)]
    have h1 : flatCurrent (n := n) (q0 z + ∑ j ∈ J, q j z) =
        flatCurrent (q0 z) + ∑ j ∈ J, flatCurrent (q j z) := by
      rw [← hfsum]
      funext a
      simp only [flatCurrent, vecDot_eq_dotProduct, add_dotProduct, Pi.add_apply, mul_add]
    have h2 : Hc z = ∑ j ∈ J, h j z := by
      rw [hHc, one_smul, Finset.sum_apply]
    rw [h1, h2, Finset.sum_add_distrib, add_assoc]
  have hcard : ((J.insertNone).card : ℝ) = J.card + 1 := by
    rw [Finset.card_insertNone]
    push_cast
    ring
  have hprice : ∀ z, unitPrice U (B z) (cellFlatVolt (p0 z + ∑ j ∈ J, p j z) + cellVolt Y z)
      (σ • flatCurrent (q0 z + ∑ j ∈ J, q j z) + σ • Hc z) ≤
      (J.card + 1) * (unitPrice U (Fx z) (cellFlatVolt (p0 z)) (flatCurrent (q0 z)) +
        ∑ j ∈ J, unitPrice U (Fx z) (cellFlatVolt (p j z) + cellVolt (y j) z)
          (flatCurrent (q j z) + h j z)) := by
    intro z
    have hzt : IsZeroTotal (∑ o ∈ J.insertNone, w z o) :=
      CompactK2.isZeroTotal_sum _ fun o _ => hwzt z o
    rw [← smul_add, hwe, hσ z _ _ hzt, hfe]
    unfold unitPrice
    rw [Finset.smul_sum]
    refine (CompactK2.price_sum_le (hn z) (hi z) J.insertNone (f z)
      (fun o => (√U)⁻¹ • w z o) fun o => PriceN2.isZeroTotal_smul (hwzt z o) _).trans_eq ?_
    rw [hcard, Finset.sum_insertNone, hwnone]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [hwsome z j hj]; rfl
  -- the mass
  have hmass : ∑ z ∈ Nc, ∑ a, m (glue z a) * Y (glue z a) ^ 2 ≤
      2 * J.card * ∑ j ∈ J, ∑ z ∈ Nc, faceSum z fun y' => m y' * y j y' ^ 2 := by
    have hfit2 : Fits Nc fun u : Contact d n => m u * Y u ^ 2 := by
      intro z a hza
      exact hfit z a fun h0 => hza (by simp only [h0]; ring)
    rw [sum_glue_eq_two_mul (f := fun u => m u * Y u ^ 2) hfit2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h1 : ∑ u ∈ contactsOf n Nc, m u * Y u ^ 2 ≤
        J.card * ∑ j ∈ J, ∑ u ∈ contactsOf n Nc with u.1 ∈ Nc, m u * y j u ^ 2 := by
      have h2 : ∑ u ∈ contactsOf n Nc, m u * Y u ^ 2 =
          ∑ u ∈ contactsOf n Nc with u.1 ∈ Nc, m u * Y u ^ 2 := by
        refine (Finset.sum_filter_of_ne fun u _ hu => ?_).symm
        have h3 : glue u.1 (⟨u.2.1, true, u.2.2⟩ : Terminal d n) = u := rfl
        exact hfit2 u.1 ⟨u.2.1, true, u.2.2⟩ (by rw [h3]; exact hu)
      rw [h2, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      have h3 : Y u ^ 2 ≤ J.card * ∑ j ∈ J, y j u ^ 2 := by
        rw [hY, one_smul, Finset.sum_apply]
        exact sq_sum_le_card_mul_sum_sq
      refine (mul_le_mul_of_nonneg_left h3 (hm u)).trans_eq ?_
      rw [← mul_assoc, mul_comm (m u), mul_assoc, Finset.mul_sum]
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
      (Nat.cast_nonneg _))
    unfold faceSum
    rw [← Finset.sum_product Nc Finset.univ (fun u : Contact d n => m u * y j u ^ 2)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      fun u _ _ => mul_nonneg (hm _) (sq_nonneg _)
    exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hu).2, Finset.mem_univ _⟩
  set Pz : ℝ := ∑ j ∈ J, ∑ z ∈ Nc, unitPrice U (Fx z)
    (cellFlatVolt (p j z) + cellVolt (y j) z) (flatCurrent (q j z) + h j z) with hPz
  set Mz : ℝ := ∑ j ∈ J, ∑ z ∈ Nc, faceSum z fun y' => m y' * y j y' ^ 2 with hMz
  have hPM : Pz + t⁻¹ * Mz ≤ ∑ j ∈ J, cost j := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hcost)
    rw [hPz, hMz, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hPz0 : 0 ≤ Pz := Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun z _ => by
    have h1 := hwzt z (some j)
    rw [hwsome z j hj] at h1
    exact PriceN2.price_nonneg (hn z) (hi z) _ (PriceN2.isZeroTotal_smul h1 _)
  have hMz0 : 0 ≤ t⁻¹ * Mz := mul_nonneg (inv_nonneg.2 ht.le) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _))
  have h1 : ∑ z ∈ Nc, unitPrice U (B z) (cellFlatVolt (p0 z + ∑ j ∈ J, p j z) + cellVolt Y z)
      (σ • flatCurrent (q0 z + ∑ j ∈ J, q j z) + σ • Hc z) ≤ (J.card + 1) * (flat + Pz) := by
    refine (Finset.sum_le_sum fun z _ => hprice z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := Nc)]
    exact mul_le_mul_of_nonneg_left (add_le_add hflat le_rfl) (by positivity)
  have h2 : t⁻¹ * ∑ z ∈ Nc, ∑ a, m (glue z a) * Y (glue z a) ^ 2 ≤
      2 * J.card * (t⁻¹ * Mz) := by
    refine (mul_le_mul_of_nonneg_left hmass (inv_nonneg.2 ht.le)).trans_eq ?_
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add h1 h2).trans ?_
  have hJ0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hPM (show (0 : ℝ) ≤ 2 * (J.card + 1) by positivity)
  have h4 := mul_nonneg (show (0 : ℝ) ≤ J.card + 1 by positivity) hPz0
  have h5 : (0 : ℝ) ≤ 2 * (t⁻¹ * Mz) := mul_nonneg zero_le_two hMz0
  linear_combination h3 + h4 + h5

end HDHC.K11
