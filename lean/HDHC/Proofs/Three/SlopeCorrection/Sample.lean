module

public import HDHC.Proofs.Three.SlopeCorrection.Integrals
public import HDHC.Proofs.Three.SlopeCorrection.Cutoff
public import HDHC.Proofs.Three.SlopeCorrection.Split
public import HDHC.Statements.Walk.UnitPriceBounds
public import HDHC.Defs.Three.Change
import HDHC.Proofs.Compact.RadiusCovering.Cost
import HDHC.Proofs.Compact.TrialPrice
import HDHC.Proofs.Compact.SmoothedGradient.Kernel
import HDHC.Proofs.Walk.StationaryCancellation.Flat
import HDHC.Proofs.Walk.WalkProjection.Moments
import HDHC.Defs.Compact.SanityCarrier

/-!
# The corrections of the slope for one good sample

Helpers for `SlopeCorrection.Stmt`: from the bounds of the smoothed gradient and of the oscillation
of `v`, and from the corrections of the families of the levels of the chain, the correction of the
slope with its price and its mass.
-/

public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC.H11

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The constant of the price of the correction. -/
@[expose] noncomputable def cZero (d h : ℕ) (Cχ κf cu : ℝ) : ℝ :=
  (((16 * d + 1) ^ d : ℕ) : ℝ) * K11.numIdx d h * κf * d * cI d h Cχ + 3 * cu * d * Cχ ^ 2

theorem cZero_nonneg (d h : ℕ) {Cχ κf cu : ℝ} (hκ : 0 ≤ κf) (hcu : 0 ≤ cu) :
    0 ≤ cZero d h Cχ κf cu := by
  unfold cZero
  have := cI_nonneg d h Cχ
  positivity

omit [MeasurableSpace S] in
theorem cellStep_intVec (v : Contact d n → ℝ) (z : Fin d → ℤ) :
    cellStep v (intVec z) = areaMean (cellVolt v z) := by
  have h : cellIndex (intVec z) = z := by
    funext i
    rw [cellIndex, Int.floor_eq_iff]
    simp only [intVec]
    constructor <;> linarith
  rw [cellStep, h]

/-- The data of one sample with which the corrections are made. -/
structure Good (V : CellEnv d S) (F : Level d n S) (c c' β e E E' K Λ κf : ℝ) (N h : ℕ)
    (Gs : ℕ → Level d n S) (m : Contact d n → ℝ) (t : ℝ) (χ : Vec d → ℝ) (v : Contact d n → ℝ)
    (w : ℕ → Vec d → ℝ) (𝒰 : Set (Vec d)) (B : ℝ≥0∞) (x : Sample d S) (Λz : ℝ≥0∞)
    (D' : Set (Fin d → ℤ)) : Prop where
  grad : ∀ i ≤ N, ∀ l ≤ h, ∀ j : Fin l → Fin d,
    ∫⁻ y in 𝒰, ENNReal.ofReal (vecNormSq (coordDeriv (lin β e E E' K Gs i) j
      (fun y => (Gs i).A *ᵥ vecGrad (w i) y) y)) ≤ ENNReal.ofReal F.U * B
  osc : ∀ i ≤ N, ∫⁻ y in 𝒰, ENNReal.ofReal ((cellStep v y - w i y) ^ 2) ≤
    ENNReal.ofReal (rho β e E E' K Gs i ^ 2 * F.U) * B
  osc_lattice : ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
      ENNReal.ofReal ((cellStep v (intVec z.1) - w N (intVec z.1)) ^ 2) ≤
    ENNReal.ofReal (rho β e E E' K Gs N ^ 2 * F.U) * B
  family : ∀ i ≤ N, ∃ (Γ : ℝ) (Y : LoadFamily d n S) (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞),
    (∀ k b, IsLoadField h b → IsCorrection (patchCells (lin β e E E' K Gs i) Γ k)
      (Y.volt k b x) (Y.current k b x)) ∧
    (∀ k b, IsLoadField h b → Disjoint (patch (lin β e E E' K Gs i) k) (tsupport b) →
      Y.volt k b x = 0 ∧ Y.current k b x = 0) ∧
    (∀ b, IsLoadField h b → massCost V F m t 0 x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤
      ∑' k, Z k x * patchIntegral (Gs i).form (lin β e E E' K Gs i) h b k) ∧
    (∀ k, (patch (lin β e E E' K Gs i) k ∩ 𝒰).Nonempty → Z k x ≤ Λz) ∧
    ∀ k, (patch (lin β e E E' K Gs i) k ∩ 𝒰).Nonempty →
      patchCells (lin β e E E' K Gs i) Γ k ⊆ D'

/-- The weights of the cells near the support are moderate. -/
structure GoodWeight (V : CellEnv d S) (F : Level d n S) (c1 cu : ℝ) (L : Mat d)
    (𝒰 : Set (Vec d)) (x : Sample d S) (Λz : ℝ≥0∞) : Prop where
  regular : ∀ z, IsRegularCellMap F.U c1 (V.weight (x z)) (F.field x z)
  one_le : ∀ z, 1 ≤ V.weight (x z)
  bumps : ∃ (Γ : ℝ) (bump : (Fin d → ℤ) → Vec d → ℝ), 1 ≤ Γ ∧ (∀ y, ∑' k, bump k y = 1) ∧
    (∀ k, tsupport (bump k) ⊆ ellipsoid (patchCenter L k) L) ∧
    ∀ k, (patch L k ∩ 𝒰).Nonempty → ∀ z ∈ patchCells L Γ k,
      ENNReal.ofReal (V.weight (x z)) ^ cu ≤ Λz

/-- The price of the term `(w_N - c_C)∇χ`, which gets no correction. -/
theorem last_price_le {V : CellEnv d S} {F : Level d n S} {c1 cu : ℝ} (hcu : 1 ≤ cu)
    (hprice : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c1 H A →
      ∀ (ℓ j : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal j →
        unitPrice U A ℓ j ≤ cu * H ^ cu * (b ^ 2 + currentNormSq j))
    (hFU : 1 ≤ F.U) {L : Mat d} {𝒰 : Set (Vec d)} {x : Sample d S} {Λz : ℝ≥0∞}
    (hwt : GoodWeight V F c1 cu L 𝒰 x Λz) {χ : Vec d → ℝ} (hχ𝒰 : tsupport χ ⊆ 𝒰) {Λ ρ0 Cχ : ℝ}
    (hAdet : F.A.det ≠ 0)
    (hinv : ∀ u : Vec d, eLen (F.A⁻¹ *ᵥ u) ≤ Λ * eLen u)
    (hskew : ∀ a : Vec d, eLen (F.Km *ᵥ a) ≤ Λ * eLen (F.A *ᵥ a))
    (hV : ∀ y, ‖F.A *ᵥ vecGrad χ y‖ ≤ ρ0⁻¹ * Cχ) (q : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ)
    (aL : Vec d) (haL : aL = q z • vecGrad χ (intVec z)) :
    ENNReal.ofReal (unitPrice F.U (F.field x z) (cellFlatVolt aL) (flatCurrent (F.Km *ᵥ aL))) ≤
      {z : Fin d → ℤ | intVec z ∈ 𝒰}.indicator (fun z => Λz *
        ENNReal.ofReal (cu * (3 * Λ ^ 2 * (d * (ρ0⁻¹ * Cχ) ^ 2))) *
          ENNReal.ofReal (q z ^ 2)) z := by
  have hcu0 : 0 ≤ cu := le_trans zero_le_one hcu
  have hH := hwt.one_le z
  have h1 := hprice n F.U (V.weight (x z)) hFU hH (F.field x z) (hwt.regular z)
    (cellFlatVolt aL) (flatCurrent (F.Km *ᵥ aL)) √(vecNormSq aL)
    (Real.sqrt_nonneg _) (hasLipBound_cellFlatVolt _) (W8.isZeroTotal_flatCurrent _)
  rw [Real.sq_sqrt (vecNormSq_nonneg _), WalkW10.currentNormSq_flatCurrent] at h1
  have hHc : 0 ≤ cu * V.weight (x z) ^ cu :=
    mul_nonneg hcu0 (Real.rpow_nonneg (le_trans zero_le_one hH) _)
  by_cases h0 : aL = 0
  · rw [h0] at h1 ⊢
    have e : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
    rw [mulVec_zero, e, mul_zero, add_zero, mul_zero] at h1
    rw [mulVec_zero, ENNReal.ofReal_of_nonpos h1]
    exact zero_le
  have hgr : vecGrad χ (intVec z) ≠ 0 := fun h' => h0 (by rw [haL, h', smul_zero])
  have hsupp : intVec z ∈ tsupport χ := by
    by_contra h'
    exact hgr (vecGrad_eq_zero_of_notMem h')
  have hz𝒰 : intVec z ∈ 𝒰 := hχ𝒰 hsupp
  rw [Set.indicator_of_mem (show z ∈ {z : Fin d → ℤ | intVec z ∈ 𝒰} from hz𝒰)]
  -- the weight
  have hweight : ENNReal.ofReal (V.weight (x z)) ^ cu ≤ Λz := by
    obtain ⟨Γ, bump, hΓ, hsum, hsub, hw'⟩ := hwt.bumps
    obtain ⟨k, hk⟩ : ∃ k, bump k (intVec z) ≠ 0 := by
      by_contra hn
      push Not at hn
      have h1 := hsum (intVec z)
      simp only [hn, tsum_zero] at h1
      exact zero_ne_one h1
    have hmem : intVec z ∈ ellipsoid (patchCenter L k) L := hsub k (subset_tsupport _ hk)
    have hbig : ∀ s : ℝ, 1 ≤ s → intVec z ∈ ellipsoid (patchCenter L k) (s • L) := by
      intro s hs
      refine ellipsoid_smul_subset _ L zero_le_one hs ?_
      rwa [one_smul]
    refine hw' k ⟨intVec z, hbig 2 one_le_two, hz𝒰⟩ z ?_
    refine ⟨0, fun i => ?_, ?_⟩
    · rw [Pi.zero_apply, abs_zero]
      norm_num
    · rw [add_zero]
      exact hbig Γ hΓ
  -- the size of the term
  set V0 : Vec d := F.A *ᵥ vecGrad χ (intVec z) with hV0
  have hAa : F.A *ᵥ aL = q z • V0 := by
    rw [haL]
    exact mulVec_smul _ _ _
  have hV0z : vecNormSq V0 ≤ d * (ρ0⁻¹ * Cχ) ^ 2 := by
    refine (vecNormSq_le_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) (hV _) 2
  have hAn : vecNormSq (F.A *ᵥ aL) ≤ q z ^ 2 * (d * (ρ0⁻¹ * Cχ) ^ 2) := by
    have e : vecNormSq (F.A *ᵥ aL) = q z ^ 2 * vecNormSq V0 := by
      rw [hAa, vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq, eLen_smul', mul_pow, sq_abs]
    rw [e]
    exact mul_le_mul_of_nonneg_left hV0z (sq_nonneg _)
  have hsqle : ∀ b : Vec d, eLen b ≤ Λ * eLen (F.A *ᵥ aL) →
      vecNormSq b ≤ Λ ^ 2 * vecNormSq (F.A *ᵥ aL) := by
    intro b hb
    rw [vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq, ← mul_pow]
    exact pow_le_pow_left₀ (eLen_nonneg _) hb 2
  have ha1 : vecNormSq aL ≤ Λ ^ 2 * vecNormSq (F.A *ᵥ aL) := by
    refine hsqle _ ?_
    have h2 := hinv (F.A *ᵥ aL)
    rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hAdet), one_mulVec] at h2
  have ha2 : vecNormSq (F.Km *ᵥ aL) ≤ Λ ^ 2 * vecNormSq (F.A *ᵥ aL) := hsqle _ (hskew _)
  have htot : vecNormSq aL + 2 * vecNormSq (F.Km *ᵥ aL) ≤
      3 * Λ ^ 2 * (q z ^ 2 * (d * (ρ0⁻¹ * Cχ) ^ 2)) := by
    have h3 := mul_le_mul_of_nonneg_left hAn (sq_nonneg Λ)
    nlinarith
  have h4 : unitPrice F.U (F.field x z) (cellFlatVolt aL) (flatCurrent (F.Km *ᵥ aL)) ≤
      V.weight (x z) ^ cu * (cu * (3 * Λ ^ 2 * (d * (ρ0⁻¹ * Cχ) ^ 2)) * q z ^ 2) := by
    refine h1.trans ((mul_le_mul_of_nonneg_left htot hHc).trans_eq ?_)
    ring
  have hc50 : 0 ≤ cu * (3 * Λ ^ 2 * (d * (ρ0⁻¹ * Cχ) ^ 2)) := by positivity
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_trans zero_le_one hH) _),
    ← ENNReal.ofReal_rpow_of_nonneg (le_trans zero_le_one hH) hcu0, ENNReal.ofReal_mul hc50,
    ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' hweight le_rfl) le_rfl

theorem exists_correction (hd : 1 ≤ d) {V : CellEnv d S} {F : Level d n S}
    {κ c c' β e E E' K Λ κf : ℝ} {N h : ℕ} {Gs : ℕ → Level d n S}
    (hC : ChainFacts V κ c c' β e E E' K Λ κf N F Gs) (hβ : 1 / 2 < β) (hΛ : 1 ≤ Λ)
    (hκf : 0 ≤ κf) {m : Contact d n → ℝ} (hm : ∀ y, 0 ≤ m y) {t : ℝ} (ht : 0 < t)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {Cχ : ℝ}
    (hχj : ∀ k ≤ h + 1, ∀ x, jet (lin β e E E' K Gs 0) χ k x ≤ Cχ) (hχc : HasCompactSupport χ)
    {v : Contact d n → ℝ} {w : ℕ → Vec d → ℝ} (hw : ∀ i ≤ N, ContDiff ℝ ∞ (w i))
    (hwall : ∀ i, ContDiff ℝ ∞ (w i))
    {𝒰 : Set (Vec d)} (hχ𝒰 : tsupport χ ⊆ 𝒰) {B : ℝ≥0∞} {x : Sample d S} {Λz : ℝ≥0∞}
    {D' : Set (Fin d → ℤ)} (hg : Good V F c c' β e E E' K Λ κf N h Gs m t χ v w 𝒰 B x Λz D')
    {c1 cu : ℝ} (hcu : 1 ≤ cu)
    (hprice : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n, IsRegularCellMap U c1 H A →
      ∀ (ℓ j : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal j →
        unitPrice U A ℓ j ≤ cu * H ^ cu * (b ^ 2 + currentNormSq j))
    (hwt : GoodWeight V F c1 cu (lin β e E E' K Gs 0) 𝒰 x Λz) :
    ∃ (y : Contact d n → ℝ) (g : (Fin d → ℤ) → Terminal d n → ℝ), IsCorrection D' y g ∧
      ∑' z, ENNReal.ofReal (unitPrice F.U (F.field x z)
          (cellFlatVolt (cutSlope χ (w 0) v z) + cellVolt y z)
          (flatCurrent (F.Km *ᵥ cutSlope χ (w 0) v z) + g z)) ≤
        ENNReal.ofReal (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * cZero d h Cχ κf cu *
          Λ ^ (4 * h + 4) * F.U ^ (10 / (N : ℝ))) * Λz * B ∧
      ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun a => m a * y a ^ 2) ≤
        ENNReal.ofReal (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * cZero d h Cχ κf cu *
          Λ ^ (4 * h + 4) * F.U ^ (10 / (N : ℝ))) * Λz * B := by
  -- notation
  set u : ℝ := F.U ^ (10 / (N : ℝ)) with hu
  set ρ : ℕ → ℝ := rho β e E E' K Gs with hρ
  set L : ℕ → Mat d := lin β e E E' K Gs with hL
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hFU : 1 ≤ F.U := by
    have h1 := (hC.level 0 (Nat.zero_le _)).one_le
    rwa [hC.top] at h1
  have hFU0 : 0 < F.U := lt_of_lt_of_le one_pos hFU
  have hu1 : 1 ≤ u := Real.one_le_rpow hFU (by positivity)
  have hρ1 : ∀ i ≤ N, 1 ≤ ρ i := hC.one_le_rho
  have hρ0 : 0 < ρ 0 := lt_of_lt_of_le one_pos (hρ1 0 (Nat.zero_le _))
  have hLi : ∀ i, L i = ρ i • (Gs i).A := fun i => lin_eq _ _ _ _ _ _ _
  have hdet : ∀ i ≤ N, (L i).det ≠ 0 := fun i hi => det_ne_zero_of_hasRadiusGE (hC.radius i hi)
  have hA0 : (Gs 0).A = F.A := by rw [hC.top]
  have hL0 : L 0 = ρ 0 • F.A := by rw [hLi, hA0]
  have hAsymm : F.Aᵀ = F.A := hA0 ▸ hC.symm 0 (Nat.zero_le _)
  have hAdet : F.A.det ≠ 0 := hA0 ▸ (hC.posDef 0 (Nat.zero_le _)).det_pos.ne'
  have hUi : ∀ i ≤ N, 1 ≤ (Gs i).U := fun i hi => (hC.level i hi).one_le
  have hCχ : 0 ≤ Cχ := (jet_nonneg _ _ _ _).trans (hχj 0 (Nat.zero_le _) 0)
  set V0 : Vec d → Vec d := fun y => F.A *ᵥ vecGrad χ y with hV0
  have hV0s : ContDiff ℝ ∞ V0 :=
    (mclm F.A).contDiff.comp (TrialLoad.contDiff_vecGrad_of_smooth hχ)
  have hV0j : ∀ l ≤ h, ∀ y, jet (L 0) V0 l y ≤ (ρ 0)⁻¹ * Cχ := by
    intro l hl y
    rw [hL0]
    refine (jet_grad_le hχ hAsymm hρ0 l y).trans
      (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ0.le))
    rw [← hL0]
    exact hχj (l + 1) (by omega) y
  have hΛd : 1 ≤ Λ * d := one_le_mul_of_one_le_of_one_le hΛ (by exact_mod_cast hd)
  set Bv : ℝ := (ρ 0)⁻¹ * Cχ * (Λ * d) ^ h with hBv
  have hV0i : ∀ i ≤ N, ∀ l ≤ h, ∀ y, jet (L i) V0 l y ≤ Bv := by
    intro i hi l hl y
    refine (jet_change hd hV0s (hdet 0 (Nat.zero_le _)) hΛ0.le (hC.lin_top i hi) l y).trans ?_
    exact mul_le_mul (hV0j l hl y) (pow_le_pow_right₀ hΛd hl)
      (pow_nonneg (le_trans zero_le_one hΛd) _)
      (mul_nonneg (inv_nonneg.2 hρ0.le) hCχ)
  have hsq : ∀ i ≤ N, ∫⁻ y in 𝒰, ENNReal.ofReal
      (sqJets (L i) h (fun y => (Gs i).A *ᵥ vecGrad (w i) y) y) ≤
      (cM d h : ℝ≥0∞) * (ENNReal.ofReal F.U * B) := fun i hi =>
    lintegral_sqJets_le ((mclm (Gs i).A).contDiff.comp
      (TrialLoad.contDiff_vecGrad_of_smooth (hw i hi))) (L i) h 𝒰 (hg.grad i hi)
  -- the integrals of the pieces
  have hρratio : ∀ i ≤ N, ρ i ^ 2 * F.U ≤ Λ ^ 2 * ρ 0 ^ 2 * (Gs i).U := by
    intro i hi
    have hq0 : 0 ≤ (Gs i).U / F.U := div_nonneg (zero_le_one.trans (hUi i hi)) hFU0.le
    have hq1 : (Gs i).U / F.U ≤ 1 := (div_le_one hFU0).2 (hC.U_le i hi)
    have h1 := pow_le_pow_left₀ (zero_le_one.trans (hρ1 i hi)) (hC.rho_ratio i hi) 2
    have h2 : (((Gs i).U / F.U) ^ β) ^ 2 ≤ (Gs i).U / F.U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
      refine (Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 zero_le_one ?_).trans
        (Real.rpow_one _).le
      push_cast
      linarith
    rw [mul_pow, mul_pow] at h1
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (sq_nonneg _))) hFU0.le).trans_eq ?_
    rw [← hρ]
    field_simp
  set I : ℕ → ℝ≥0∞ := fun i =>
    ENNReal.ofReal (cI d h Cχ * Λ ^ (4 * h + 2) * u * (ρ i / ρ 0) ^ 2) *
      (ENNReal.ofReal F.U * B) with hI
  have hInt : ∀ i ≤ N, ∫⁻ y in 𝒰, ENNReal.ofReal
      (sqJets (L i) h (fun y => F.A *ᵥ piece χ w i y) y) ≤ I i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have hsq0 := hsq 0 (Nat.zero_le _)
      rw [hA0] at hsq0
      have h1 := lintegral_top hd hχ (hwall 0) F.A (L 0) (h := h) (Cχ := Cχ)
        (fun k hk y => hχj k (by omega) y) hsq0 (c := Λ ^ (4 * h + 2) * u)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) hu1)
      refine h1.trans_eq ?_
      change _ = ENNReal.ofReal (cI d h Cχ * Λ ^ (4 * h + 2) * u * (ρ 0 / ρ 0) ^ 2) *
        (ENNReal.ofReal F.U * B)
      rw [div_self hρ0.ne', one_pow, mul_one, mul_assoc (cI d h Cχ)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j ≤ N := by omega
      have hjN : j < N := by omega
      have e : (fun y => F.A *ᵥ piece χ w (j + 1) y) =
          fun y => (w j y - w (j + 1) y) • V0 y := by
        funext z
        rw [piece, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, mulVec_smul]
      have hrat : ρ j ^ 2 ≤ Λ ^ 2 * u * ρ (j + 1) ^ 2 := by
        have h1 := pow_le_pow_left₀ (zero_le_one.trans (hρ1 j hj)) (hC.step j hjN) 2
        rw [mul_pow, mul_pow] at h1
        have e : (F.U ^ (5 / (N : ℝ))) ^ 2 = u := by
          rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hFU0.le]
          congr 1
          push_cast
          ring
        rwa [e] at h1
      have hstep : ∀ z : Vec d, eLen ((ρ j • (Gs j).A)⁻¹ *ᵥ ((ρ (j + 1) • (Gs (j + 1)).A) *ᵥ z)) ≤
          Λ * eLen z := fun z => by
        rw [← hLi, ← hLi]
        exact hC.lin_step j hjN z
      have h1 := lintegral_diff hd (h := h) (V := V0) (Cχ := Cχ) (r₀ := ρ 0) (u := u)
        (hwall j) (hwall (j + 1)) (hC.symm j hj) (hC.symm (j + 1) hi)
        (zero_le_one.trans (hρ1 j hj)) (zero_le_one.trans (hρ1 (j + 1) hi))
        (hLi j ▸ hdet j hj) hΛ hu1 hρ0 hstep hrat hV0s
        (fun l hl y => by
          rw [← hLi]
          exact hV0i (j + 1) hi l hl y)
        (CompactK10.measurable_cellStep v) (hg.osc j hj) (hg.osc (j + 1) hi)
        (by rw [← hLi]; exact hsq j hj) (by rw [← hLi]; exact hsq (j + 1) hi)
      rw [← hLi] at h1
      rw [e]
      exact h1
  -- the corrections of the pieces
  set Kp : ℝ := (((16 * d + 1) ^ d : ℕ) : ℝ) * K11.numIdx d h with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  set P1 : ℝ := Kp * κf * d * cI d h Cχ * Λ ^ (4 * h + 4) * u with hP1
  set P2 : ℝ := 3 * cu * d * Cχ ^ 2 * Λ ^ (4 * h + 4) * u with hP2
  have hP10 : 0 ≤ P1 := by
    have := cI_nonneg d h Cχ
    have := le_trans zero_le_one hu1
    positivity
  have hP20 : 0 ≤ P2 := by
    have := le_trans zero_le_one hcu
    have := le_trans zero_le_one hu1
    positivity
  have hcorr : ∀ i : Fin (N + 1), ∃ (y : Contact d n → ℝ)
      (g : (Fin d → ℤ) → Terminal d n → ℝ), IsCorrection D' y g ∧
      ∑' z, loadPrice F x (pairLoad F.Km (piece χ w i)) y g z ≤
        Λz * ENNReal.ofReal P1 * B ∧
      ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun a => m a * y a ^ 2) ≤
        Λz * ENNReal.ofReal P1 * B := by
    intro i
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
    obtain ⟨Γ, Y, Z, h1, h2, h3, h4, h5⟩ := hg.family i hi
    have hUi0 : 0 < (Gs i).U := lt_of_lt_of_le one_pos (hUi i hi)
    obtain ⟨y, g, hc, hp, hms⟩ := load_bound hd V F (Gs i) m (t := t) (L := L i)
      (isUnit_iff_ne_zero.2 (hdet i hi)) h1 h2 h3 (K := F.Km) (A := F.A) hκf hUi0
      (hC.form i hi) (f := piece χ w i) (contDiff_piece hχ hwall i)
      ((tsupport_piece_subset χ w i).trans hχ𝒰)
      (hχc.of_isClosed_subset (isClosed_tsupport _) (tsupport_piece_subset χ w i))
      h4 h5 (hInt i hi)
    have hconst : Λz * ENNReal.ofReal (((16 * d + 1) ^ d : ℕ) * K11.numIdx d h * κf * d /
        (Gs i).U) * I i ≤ Λz * ENNReal.ofReal P1 * B := by
      have hc0 : 0 ≤ Kp * κf * d / (Gs i).U :=
        div_nonneg (mul_nonneg (mul_nonneg hKp0 hκf) (Nat.cast_nonneg _)) hUi0.le
      rw [← hKp, hI]
      dsimp only
      rw [mul_assoc Λz, mul_assoc Λz]
      refine mul_le_mul' le_rfl ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul
        (mul_nonneg hc0 (by
          have := cI_nonneg d h Cχ
          have := le_trans zero_le_one hu1
          positivity))]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hr : (ρ i / ρ 0) ^ 2 * F.U / (Gs i).U ≤ Λ ^ 2 := by
        have e : (ρ i / ρ 0) ^ 2 * F.U / (Gs i).U = ρ i ^ 2 * F.U / (ρ 0 ^ 2 * (Gs i).U) := by
          field_simp
        rw [e, div_le_iff₀ (mul_pos (pow_pos hρ0 2) hUi0), ← mul_assoc]
        exact hρratio i hi
      have hc1 : 0 ≤ Kp * κf * d * cI d h Cχ * Λ ^ (4 * h + 2) * u := by
        have := cI_nonneg d h Cχ
        have := le_trans zero_le_one hu1
        positivity
      have e1 : Kp * κf * d / (Gs i).U *
          (cI d h Cχ * Λ ^ (4 * h + 2) * u * (ρ i / ρ 0) ^ 2) * F.U =
          Kp * κf * d * cI d h Cχ * Λ ^ (4 * h + 2) * u *
            ((ρ i / ρ 0) ^ 2 * F.U / (Gs i).U) := by ring
      have e2 : P1 = Kp * κf * d * cI d h Cχ * Λ ^ (4 * h + 2) * u * Λ ^ 2 := by
        rw [hP1, show 4 * h + 4 = 4 * h + 2 + 2 from rfl, pow_add _ (4 * h + 2)]
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hr hc1
    exact ⟨y, g, hc, hp.trans hconst, hms.trans hconst⟩
  choose yy gg hcc hpr hms using hcorr
  set Y : Contact d n → ℝ := ∑ i, yy i with hY
  set J : (Fin d → ℤ) → Terminal d n → ℝ := ∑ i, gg i with hJ
  have hYJ : IsCorrection D' Y J := by
    have h1 := isCorrection_smul_sum (Finset.univ : Finset (Fin (N + 1))) 1 (Z := D')
      (y := yy) (h := gg) fun i _ => hcc i
    rwa [one_smul, one_smul] at h1
  -- the last term
  set aL : (Fin d → ℤ) → Vec d := fun z =>
    (w N (intVec z) - cellStep v (intVec z)) • vecGrad χ (intVec z) with haL
  have hcut : ∀ z, cutSlope χ (w 0) v z = (∑ i : Fin (N + 1), piece χ w i (intVec z)) + aL z := by
    intro z
    rw [Fin.sum_univ_eq_sum_range (fun i => piece χ w i (intVec z)), sum_piece, cutSlope, haL]
    dsimp only
    rw [cellStep_intVec, add_assoc, ← add_smul, sub_add_sub_cancel]
  set c5 : ℝ := cu * (3 * Λ ^ 2 * (d * ((ρ 0)⁻¹ * Cχ) ^ 2)) with hc5
  have hc50 : 0 ≤ c5 := by
    have := le_trans zero_le_one hcu
    positivity
  have hlast : ∀ z, ENNReal.ofReal (unitPrice F.U (F.field x z) (cellFlatVolt (aL z))
      (flatCurrent (F.Km *ᵥ aL z))) ≤
      {z : Fin d → ℤ | intVec z ∈ 𝒰}.indicator (fun z => Λz * ENNReal.ofReal c5 *
        ENNReal.ofReal ((w N (intVec z) - cellStep v (intVec z)) ^ 2)) z := by
    intro z
    refine last_price_le hcu hprice hFU hwt hχ𝒰 hAdet hC.inv hC.skew (fun y => ?_)
      (fun z => w N (intVec z) - cellStep v (intVec z)) z (aL z) rfl
    have h2 := hV0j 0 (Nat.zero_le _) y
    rwa [jet_zero] at h2
  have hlastsum : ∑' z, ENNReal.ofReal (unitPrice F.U (F.field x z) (cellFlatVolt (aL z))
      (flatCurrent (F.Km *ᵥ aL z))) ≤ Λz * ENNReal.ofReal P2 * B := by
    refine (ENNReal.tsum_le_tsum hlast).trans ?_
    rw [← tsum_subtype {z : Fin d → ℤ | intVec z ∈ 𝒰} (fun z => Λz * ENNReal.ofReal c5 *
      ENNReal.ofReal ((w N (intVec z) - cellStep v (intVec z)) ^ 2)), ENNReal.tsum_mul_left]
    have hosc : ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰},
        ENNReal.ofReal ((w N (intVec z.1) - cellStep v (intVec z.1)) ^ 2) ≤
        ENNReal.ofReal (ρ N ^ 2 * F.U) * B := by
      refine le_of_eq_of_le (tsum_congr fun z => ?_) hg.osc_lattice
      rw [show ∀ a b : ℝ, (a - b) ^ 2 = (b - a) ^ 2 from fun a b => by ring]
    refine (mul_le_mul' le_rfl hosc).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc50]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hr : ρ N ^ 2 * F.U / ρ 0 ^ 2 ≤ Λ ^ 2 := by
      rw [div_le_iff₀ (pow_pos hρ0 2)]
      have h1 := hρratio N le_rfl
      rwa [hC.bottom, mul_one] at h1
    have e1 : c5 * (ρ N ^ 2 * F.U) =
        cu * 3 * d * Cχ ^ 2 * Λ ^ 2 * (ρ N ^ 2 * F.U / ρ 0 ^ 2) := by
      rw [hc5]
      field_simp
    have hc6 : 0 ≤ cu * 3 * d * Cχ ^ 2 * Λ ^ 2 := by
      have := le_trans zero_le_one hcu
      positivity
    rw [e1]
    refine (mul_le_mul_of_nonneg_left hr hc6).trans ?_
    have h2 : Λ ^ 4 ≤ Λ ^ (4 * h + 4) * u :=
      (pow_le_pow_right₀ hΛ (by omega)).trans
        (le_mul_of_one_le_right (pow_nonneg hΛ0.le _) hu1)
    have h3 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 3 * cu * d * Cχ ^ 2 by
        have := le_trans zero_le_one hcu
        positivity)
    rw [hP2]
    linear_combination h3
  -- the constant
  have hfinal : ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (P1 + P2) ≤
      ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * cZero d h Cχ κf cu * Λ ^ (4 * h + 4) * u := by
    refine le_of_eq ?_
    rw [hP1, hP2, cZero, ← hKp]
    ring
  have hfin : ∀ X : ℝ≥0∞, X ≤ ((N + 2 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞) *
      (Λz * ENNReal.ofReal (P1 + P2) * B) → X ≤
      ENNReal.ofReal (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * cZero d h Cχ κf cu *
        Λ ^ (4 * h + 4) * u) * Λz * B := by
    intro X hX
    refine hX.trans ?_
    have e : ((N + 2 : ℕ) : ℝ≥0∞) * ((N + 1 : ℕ) : ℝ≥0∞) * (Λz * ENNReal.ofReal (P1 + P2) * B) =
        ENNReal.ofReal (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (P1 + P2)) * Λz * B := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      ring
    rw [e]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hfinal) le_rfl) le_rfl
  have hN1 : (1 : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos N
  refine ⟨Y, J, hYJ, hfin _ ?_, hfin _ ?_⟩
  · -- the price
    have hreg := hwt.regular
    have hz := fun z => price_split (hreg z).isNetwork (hreg z).isIrreducible F.Km
      (fun i : Fin (N + 1) => piece χ w i (intVec z)) (aL z) (cutSlope χ (w 0) v z) (hcut z)
      yy gg (fun i z => (hcc i).isCurrentField.1 z) z (U := F.U)
    refine (ENNReal.tsum_le_tsum hz).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add,
      Summable.tsum_finsetSum fun i _ => ENNReal.summable, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine (add_le_add hlastsum (Finset.sum_le_sum (g := fun _ => Λz * ENNReal.ofReal P1 * B)
      fun i _ => hpr i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_add hP10 hP20]
    refine (add_le_add (le_mul_of_one_le_left zero_le hN1) le_rfl).trans_eq ?_
    ring
  · -- the mass
    have hz := fun z => mass_split hm yy z
    have h2 : ∀ i, ENNReal.ofReal t⁻¹ * ∑' z, ENNReal.ofReal (faceSum z fun a => m a * yy i a ^ 2) ≤
        Λz * ENNReal.ofReal P1 * B := by
      intro i
      refine le_trans (le_of_eq ?_) (hms i)
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => (ENNReal.ofReal_mul (inv_nonneg.2 ht.le)).symm
    refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hz)).trans ?_
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun i _ => ENNReal.summable,
      ← mul_assoc, mul_comm (ENNReal.ofReal t⁻¹), mul_assoc, Finset.mul_sum]
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h2 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' (show ((N + 1 : ℕ) : ℝ≥0∞) ≤
      ((N + 2 : ℕ) : ℝ≥0∞) by exact_mod_cast Nat.le_succ (N + 1)) le_rfl)
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right hP20 : P1 ≤ P1 + P2))) le_rfl))
    exact le_of_eq (by ring)

end HDHC.H11
