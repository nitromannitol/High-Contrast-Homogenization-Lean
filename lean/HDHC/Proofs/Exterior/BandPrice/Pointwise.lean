module

public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Exterior.BandPrice.Fields
public import HDHC.Proofs.Exterior.BandPrice.Size
public import HDHC.Proofs.Exterior.BandTail.Cell
public import HDHC.Proofs.Exterior.ReturnedMean

/-!
# The band in one sample

Helper of `BandPrice.Stmt`. For a locally Lipschitz potential `Φ` and a smooth current `J` without
divergence, `f = (P_l - P_{2l}) Φ` and `s` is the tensor of the band. With a multiplier `r` and `Z =
(A ∇Φ / √U, A⁻¹ (J - K ∇Φ))`, the pair `(∇(r f), div (r s))` is, after the map of the form, a sum of
products of derivatives of `r`, the matrices `A⁻¹ σ A⁻¹` and the band of `Z`; so it is bounded by
the size of the band of `Z`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type}

/-- The two lengths of a band. -/
@[expose] noncomputable def bandMat (B : Mat d) (l : ℝ) : Fin 2 → Mat d := ![l • B, (2 * l) • B]

theorem posDef_bandMat {B : Mat d} (hB : B.PosDef) {l : ℝ} (hl : 0 < l) (i : Fin 2) :
    (bandMat B l i).PosDef := by
  fin_cases i
  · exact hB.smul hl
  · exact hB.smul (mul_pos two_pos hl)

/-- The field `Z` of the pair `(∇Φ, J)`. -/
@[expose] noncomputable def formField (F : Level d n S) (Φ : Vec d → ℝ) (J : Vec d → Vec d)
    (x : Vec d) : Vec d × Vec d :=
  formMap F (vecGrad Φ x, J x)

/-- The data of a band in one sample. -/
structure BandData (F : Level d n S) (χ : Vec d → ℝ) (B : Mat d) (l κ : ℝ) (Φ : Vec d → ℝ)
    (J : Vec d → Vec d) : Prop where
  bump : IsBump χ
  posA : F.A.PosDef
  skew : F.Kmᵀ = -F.Km
  U_pos : 0 < F.U
  posB : B.PosDef
  l_pos : 0 < l
  kappa : opNorm (F.A⁻¹ * B) ≤ κ
  lip : LocallyLipschitz Φ
  smooth : ContDiff ℝ ∞ J

variable {F : Level d n S} {χ : Vec d → ℝ} {B : Mat d} {l κ : ℝ} {Φ : Vec d → ℝ}
  {J : Vec d → Vec d}

namespace BandData

variable (h : BandData F χ B l κ Φ J)

include h

theorem kappa_nonneg : 0 ≤ κ := le_trans (norm_nonneg _) h.kappa

theorem locInt_grad : LocallyIntegrable (vecGrad Φ) := MeanPotential.locallyIntegrable_vecGrad h.lip

theorem locInt_J : LocallyIntegrable J := h.smooth.continuous.locallyIntegrable

theorem locInt_phi : LocallyIntegrable Φ := h.lip.continuous.locallyIntegrable

theorem locInt_field : LocallyIntegrable (formField F Φ J) := by
  have h1 := locallyIntegrable_clm ((formMap F).comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec d)))
    h.locInt_grad
  have h2 := locallyIntegrable_clm ((formMap F).comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)))
    h.locInt_J
  have e : formField F Φ J =
      (fun x => (formMap F).comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec d)) (vecGrad Φ x)) +
        fun x => (formMap F).comp (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)) (J x) := by
    funext x
    simp only [formField, Pi.add_apply, ContinuousLinearMap.comp_apply, ← map_add,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
      zero_add]
  rw [e]
  exact h1.add h2

theorem posM (i : Fin 2) : (bandMat B l i).PosDef := posDef_bandMat h.posB h.l_pos i

theorem contDiff_meanField (i : Fin 2) :
    ContDiff ℝ ∞ (kernelMean χ (bandMat B l i) (formField F Φ J)) :=
  MeanPotential.contDiff_kernelMean h.bump (h.posM i) h.locInt_field

theorem meanField_eq (i : Fin 2) (x : Vec d) :
    kernelMean χ (bandMat B l i) (formField F Φ J) x = formMap F
      (kernelMean χ (bandMat B l i) (vecGrad Φ) x, kernelMean χ (bandMat B l i) J x) :=
  kernelMean_formMap F h.bump.contDiff.continuous (MeanPotential.hasCompactSupport_bump h.bump)
    (h.posM i) h.locInt_grad h.locInt_J x

theorem contDiff_meanGrad (i : Fin 2) :
    ContDiff ℝ ∞ (kernelMean χ (bandMat B l i) (vecGrad Φ)) :=
  MeanPotential.contDiff_kernelMean h.bump (h.posM i) h.locInt_grad

theorem contDiff_meanJ (i : Fin 2) : ContDiff ℝ ∞ (kernelMean χ (bandMat B l i) J) :=
  MeanPotential.contDiff_kernelMean h.bump (h.posM i) h.locInt_J

theorem contDiff_meanPhi (i : Fin 2) : ContDiff ℝ ∞ (kernelMean χ (bandMat B l i) Φ) :=
  MeanPotential.contDiff_kernelMean h.bump (h.posM i) h.locInt_phi

theorem contDiff_bandPot : ContDiff ℝ ∞ (bandPot χ B l Φ) :=
  (h.contDiff_meanPhi 0).sub (h.contDiff_meanPhi 1)

theorem fderiv_bandPot (x v : Vec d) :
    fderiv ℝ (bandPot χ B l Φ) x v =
      vecDot (kernelMean χ (bandMat B l 0) (vecGrad Φ) x -
        kernelMean χ (bandMat B l 1) (vecGrad Φ) x) v := by
  have h1 : ∀ i, fderiv ℝ (kernelMean χ (bandMat B l i) Φ) x v =
      vecDot (kernelMean χ (bandMat B l i) (vecGrad Φ) x) v := fun i => by
    rw [MeanPotential.fderiv_apply_eq_vecDot,
      MeanPotential.vecGrad_kernelMean h.bump (h.posM i) h.lip, vecDot]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hd : ∀ i, DifferentiableAt ℝ (kernelMean χ (bandMat B l i) Φ) x := fun i =>
    (h.contDiff_meanPhi i).differentiable (by simp) x
  have e : bandPot χ B l Φ =
      kernelMean χ (bandMat B l 0) Φ - kernelMean χ (bandMat B l 1) Φ := rfl
  rw [e, fderiv_sub (hd 0) (hd 1), _root_.sub_apply, h1, h1]
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem transpose_A : F.Aᵀ = F.A := by
  simpa using h.posA.isHermitian.eq

theorem det_A : IsUnit F.A.det := isUnit_iff_ne_zero.2 h.posA.det_pos.ne'

theorem vecDot_inv_A (w v : Vec d) : vecDot (F.A⁻¹ *ᵥ w) (F.A *ᵥ v) = vecDot w v := by
  have e : ∀ x y : Vec d, vecDot x y = x ⬝ᵥ y := fun _ _ => rfl
  rw [e, e, dotProduct_mulVec, ← mulVec_transpose, h.transpose_A, mulVec_mulVec,
    mul_nonsing_inv _ h.det_A, one_mulVec]

/-! ## The differences of the means of the field -/

theorem bdd_delta {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a) :
    Bdd (l • B) y N (fun x => kernelMean χ (bandMat B l 0) (formField F Φ J) x -
      kernelMean χ (bandMat B l 1) (formField F Φ J) x) (Y + Y) := by
  have key : ∀ i, Bdd (l • B) y N (kernelMean χ (bandMat B l i) (formField F Φ J)) Y := fun i =>
    bdd_of_coordDeriv (h.contDiff_meanField i) hY.nonneg fun k hk => hY.sup i k hk y hy
  exact (key 0).sub (key 1)

/-! ## The potential of the band -/

theorem enorm_bandPot_le' {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a) :
    |bandPot χ B l Φ y| ≤ 4 * d * κ * l * √F.U * Y := by
  have hκ := h.kappa_nonneg
  have hl := h.l_pos
  have hsq : 0 < √F.U := Real.sqrt_pos.2 h.U_pos
  set c : ℝ := √F.U * (2 * l * κ) * d with hc
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ i : Fin 2,
      ‖kernelMean χ (bandMat B l i) Φ y -
          kernelMean χ (bandMat B l i.rev) (kernelMean χ (bandMat B l i) Φ) y‖ₑ ≤
        ENNReal.ofReal (c * Y) := by
    intro i
    have hs := h.contDiff_meanPhi i
    refine (MeanPotential.enorm_sub_kernelMean_le h.bump (h.posM i.rev)
      (contDiff_infty.1 hs 1).locallyLipschitz y).trans ?_
    rw [MeanPotential.vecGrad_kernelMean h.bump (h.posM i) h.lip]
    refine (lintegral_segment_le hy (kernelMean χ (bandMat B l i) (formField F Φ J)) _
      (C := ENNReal.ofReal c) ENNReal.ofReal_ne_top fun w hw s => ?_).trans ?_
    · rw [← ofReal_norm (kernelMean χ (bandMat B l i) (formField F Φ J) (y - s • w)),
        ← ENNReal.ofReal_mul hc0, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      set z := y - s • w with hz
      set g := kernelMean χ (bandMat B l i) (vecGrad Φ) z with hg
      set Z := kernelMean χ (bandMat B l i) (formField F Φ J) z with hZ
      have h1 : Z.1 = (√F.U)⁻¹ • (F.A *ᵥ g) := by
        rw [hZ, h.meanField_eq, formMap_apply]
      have h2 : F.A *ᵥ g = √F.U • Z.1 := by
        rw [h1, smul_smul, mul_inv_cancel₀ hsq.ne', one_smul]
      have h3 : vecDot w g = √F.U * vecDot (F.A⁻¹ *ᵥ w) Z.1 := by
        rw [← h.vecDot_inv_A, h2]
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have ht : (bandMat B l i.rev) = ((if i = 0 then 2 * l else l) • B) ∧
          (if i = 0 then 2 * l else l) ≤ 2 * l ∧ 0 < (if i = 0 then 2 * l else l) := by
        fin_cases i
        · exact ⟨rfl, le_rfl, mul_pos two_pos hl⟩
        · exact ⟨rfl, show l ≤ 2 * l by linarith, hl⟩
      obtain ⟨ht1, ht2, ht3⟩ := ht
      rw [ht1] at hw
      have h4 := sqrt_inv_le_of_meanKernel_ne_zero (A := F.A) h.bump h.posB ht3 h.kappa hw
      have h5 : √(vecNormSq Z.1) ≤ d * ‖Z‖ := by
        refine (X6.sqrt_vecNormSq_le_norm _).trans (mul_le_mul ?_ (norm_fst_le _) (norm_nonneg _)
          (Nat.cast_nonneg _))
        refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
        rcases Nat.eq_zero_or_pos d with hd | hd
        · simp [hd]
        · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith
      rw [h3, abs_mul, abs_of_pos hsq, hc]
      refine le_trans (mul_le_mul_of_nonneg_left ((MeanPotential.abs_vecDot_le _ _).trans
        (mul_le_mul (h4.trans (mul_le_mul_of_nonneg_right ht2 hκ)) h5 (Real.sqrt_nonneg _)
          (by positivity))) hsq.le) (le_of_eq ?_)
      ring
    · rw [ENNReal.ofReal_mul hc0]
      refine mul_le_mul_right ?_ _
      have h1 := hY.avg i 0 (Nat.zero_le _)
      rw [Fintype.sum_unique] at h1
      have e : coordDeriv (l • B) (default : Fin 0 → Fin d)
          (kernelMean χ (bandMat B l i) (formField F Φ J)) =
          kernelMean χ (bandMat B l i) (formField F Φ J) := by
        funext x
        rw [coordDeriv_eq_apply _ _ (h.contDiff_meanField i), iteratedFDeriv_zero_apply]
      rwa [e] at h1
  have e : bandPot χ B l Φ y =
      (kernelMean χ (bandMat B l 0) Φ y -
          kernelMean χ (bandMat B l 1) (kernelMean χ (bandMat B l 0) Φ) y) -
        (kernelMean χ (bandMat B l 1) Φ y -
          kernelMean χ (bandMat B l 0) (kernelMean χ (bandMat B l 1) Φ) y) := by
    rw [MeanPotential.kernelMean_comm h.bump (h.posM 0) (h.posM 1) h.locInt_phi]
    change kernelMean χ (bandMat B l 0) Φ y - kernelMean χ (bandMat B l 1) Φ y = _
    ring
  have h6 : ‖bandPot χ B l Φ y‖ₑ ≤ ENNReal.ofReal (c * Y + c * Y) := by
    rw [e, ENNReal.ofReal_add (mul_nonneg hc0 hY.nonneg) (mul_nonneg hc0 hY.nonneg)]
    exact enorm_sub_le.trans (add_le_add (key 0) (key 1))
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg hc0 hY.nonneg) (mul_nonneg hc0 hY.nonneg))] at h6
  refine h6.trans_eq ?_
  rw [hc]
  ring

theorem bdd_bandPot {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a) :
    Bdd (l • B) y N (bandPot χ B l Φ) (4 * d ^ 2 * κ * l * √F.U * Y) := by
  have hκ := h.kappa_nonneg
  have hl := h.l_pos
  have hsq : 0 < √F.U := Real.sqrt_pos.2 h.U_pos
  have hY0 := hY.nonneg
  have hf := h.contDiff_bandPot
  have hdd : (d : ℝ) ≤ d ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero d
  refine ⟨hf, by positivity, fun k hk => ?_⟩
  rcases k with - | k
  · rw [norm_iteratedFDeriv_zero]
    have h0 : chart (l • B) y 0 = y := by simp [chart]
    rw [Function.comp_apply, h0, Real.norm_eq_abs]
    refine (h.enorm_bandPot_le' hY hy).trans ?_
    gcongr
  set δ := fun x => kernelMean χ (bandMat B l 0) (formField F Φ J) x -
    kernelMean χ (bandMat B l 1) (formField F Φ J) x with hδ
  have hδb : Bdd (l • B) y N δ (Y + Y) := h.bdd_delta hY hy
  set P : Mat d := F.A⁻¹ with hP
  set Lm : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin (l • B)).toContinuousLinearMap with hLm
  -- the derivative of `f` in the coordinates, as a linear image of the difference of the means
  set T₀ : Vec d × Vec d →ₗ[ℝ] (Vec d →L[ℝ] ℝ) :=
    { toFun := fun p => LinearMap.toContinuousLinearMap
        { toFun := fun u => vecDot (√F.U • (P *ᵥ p.1)) ((l • B) *ᵥ u)
          map_add' := fun u v => by
            simp only [vecDot, mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun t u => by
            simp only [vecDot, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun p q => by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          _root_.add_apply, Prod.fst_add, mulVec_add, smul_add, vecDot, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun t p => by
        ext u
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, _root_.smul_apply, Prod.smul_fst, mulVec_smul, vecDot,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring } with hT₀
  set T : Vec d × Vec d →L[ℝ] (Vec d →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap T₀ with hT
  have hTa : ∀ p u, T p u = vecDot (√F.U • (P *ᵥ p.1)) ((l • B) *ᵥ u) := fun _ _ => rfl
  have hder : fderiv ℝ (bandPot χ B l Φ ∘ chart (l • B) y) =
      fun w => T (δ (chart (l • B) y w)) := by
    funext w
    have h1 : HasFDerivAt (chart (l • B) y) Lm w := (Lm.hasFDerivAt).const_add y
    have h2 := ((hf.differentiable (by simp)) (chart (l • B) y w)).hasFDerivAt.comp w h1
    rw [h2.fderiv]
    ext u
    set x := chart (l • B) y w with hx
    change fderiv ℝ (bandPot χ B l Φ) x ((l • B) *ᵥ u) = T (δ x) u
    rw [h.fderiv_bandPot, hTa]
    congr 1
    have h3 : (δ x).1 = (√F.U)⁻¹ • (F.A *ᵥ (kernelMean χ (bandMat B l 0) (vecGrad Φ) x -
        kernelMean χ (bandMat B l 1) (vecGrad Φ) x)) := by
      simp only [hδ, h.meanField_eq, formMap_apply, Prod.fst_sub, mulVec_sub, smul_sub]
    rw [h3, mulVec_smul, smul_smul, mul_inv_cancel₀ hsq.ne', one_smul, mulVec_mulVec, hP,
      nonsing_inv_mul _ h.det_A, one_mulVec]
  have hTn : ‖T‖ ≤ d ^ 2 * κ * l * √F.U := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hPt : Pᵀ = P := by rw [hP, transpose_nonsing_inv, h.transpose_A]
    have h1 : T p u = √F.U * (l * vecDot p.1 ((P * B) *ᵥ u)) := by
      have e : ∀ x y : Vec d, vecDot x y = x ⬝ᵥ y := fun _ _ => rfl
      rw [hTa, e, e, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mulVec_mulVec, dotProduct_mulVec p.1, ← mulVec_transpose, hPt]
      ring
    have hv : ∀ v : Vec d, √(vecNormSq v) ≤ d * ‖v‖ := fun v => by
      refine (X6.sqrt_vecNormSq_le_norm v).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
      rcases Nat.eq_zero_or_pos d with hd | hd
      · simp [hd]
      · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
    have h2 : √(vecNormSq ((P * B) *ᵥ u)) ≤ κ * (d * ‖u‖) :=
      (sqrt_vecNormSq_le_opNorm _ _).trans
        (mul_le_mul h.kappa (hv u) (Real.sqrt_nonneg _) hκ)
    have h3 : |vecDot p.1 ((P * B) *ᵥ u)| ≤ d * ‖p‖ * (κ * (d * ‖u‖)) :=
      (MeanPotential.abs_vecDot_le _ _).trans (mul_le_mul
        ((hv _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (Nat.cast_nonneg _))) h2
        (Real.sqrt_nonneg _) (by positivity))
    rw [h1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsq, abs_of_pos hl]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hl.le) hsq.le).trans_eq ?_
    ring
  rw [← norm_iteratedFDeriv_fderiv, hder]
  have h4 := (hδb.clm T).2.2 k (by omega)
  refine h4.trans ?_
  refine (mul_le_mul_of_nonneg_right hTn (add_nonneg hY0 hY0)).trans ?_
  have h5 : 0 ≤ (d : ℝ) ^ 2 * κ * l * √F.U * Y := by positivity
  linarith

end BandData

/-! ## The tensor of the band -/

/-- The entries of `P σ P` for a symmetric `P` as averages along segments. -/
theorem conj_skewPotential_apply {χ : Vec d → ℝ} (hχ : IsBump χ) {M : Mat d} (hM : M.PosDef)
    {D : Vec d → Vec d} (hD : Continuous D) {P : Mat d} (hP : Pᵀ = P) (x : Vec d) (a b : Fin d) :
    (P * skewPotential χ M D x * P) a b =
      MeanPotential.segInt (fun w => MeanPotential.meanKernel χ M w * (P *ᵥ w) b)
          (fun z => (P *ᵥ D z) a) x -
        MeanPotential.segInt (fun w => MeanPotential.meanKernel χ M w * (P *ᵥ w) a)
          (fun z => (P *ᵥ D z) b) x := by
  have hsym : ∀ i j, P i j = P j i := fun i j => by
    conv_lhs => rw [← hP]
    rfl
  have hw := MeanPotential.continuous_momentKernel hχ M
  have hws := MeanPotential.hasCompactSupport_momentKernel hχ hM
  have hDc : ∀ i, Continuous fun z => D z i := fun i => (continuous_apply i).comp hD
  have hint : ∀ i j : Fin d, Integrable (fun p : ℝ × Vec d =>
      MeanPotential.momentKernel χ M j p.2 * D (x - p.1 • p.2) i) (MeanPotential.segMeasure d) :=
    fun i j => MeanPotential.integrable_seg (hw j) (hws j) (hDc i) x
  have hker : ∀ c, Continuous fun w => MeanPotential.meanKernel χ M w * (P *ᵥ w) c := fun c =>
    (MeanPotential.contDiff_meanKernel hχ.contDiff M).continuous.mul
      ((continuous_apply c).comp (Continuous.matrix_mulVec continuous_const continuous_id))
  have hkers : ∀ c, HasCompactSupport fun w => MeanPotential.meanKernel χ M w * (P *ᵥ w) c :=
    fun c => (MeanPotential.hasCompactSupport_meanKernel
      (MeanPotential.hasCompactSupport_bump hχ) hM).mul_right
  have hPD : ∀ c, Continuous fun z => (P *ᵥ D z) c := fun c =>
    (continuous_apply c).comp (Continuous.matrix_mulVec continuous_const hD)
  have hint2 : ∀ a' b' : Fin d, Integrable (fun p : ℝ × Vec d =>
      (MeanPotential.meanKernel χ M p.2 * (P *ᵥ p.2) b') * (P *ᵥ D (x - p.1 • p.2)) a')
      (MeanPotential.segMeasure d) := fun a' b' =>
    MeanPotential.integrable_seg (hker b') (hkers b') (hPD a') x
  have hσ : ∀ i j, skewPotential χ M D x i j =
      ∫ p, (MeanPotential.momentKernel χ M j p.2 * D (x - p.1 • p.2) i -
        MeanPotential.momentKernel χ M i p.2 * D (x - p.1 • p.2) j)
          ∂MeanPotential.segMeasure d := by
    intro i j
    rw [MeanPotential.skewPotential_apply hχ hM hD, integral_sub (hint i j) (hint j i)]
    rfl
  have hentry : (P * skewPotential χ M D x * P) a b =
      ∑ j, ∑ i, P a i * skewPotential χ M D x i j * P j b := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply, Finset.sum_mul]
  have hI : ∀ i j : Fin d, Integrable (fun p : ℝ × Vec d =>
      P a i * (MeanPotential.momentKernel χ M j p.2 * D (x - p.1 • p.2) i -
        MeanPotential.momentKernel χ M i p.2 * D (x - p.1 • p.2) j) * P j b)
      (MeanPotential.segMeasure d) := fun i j =>
    (((hint i j).sub (hint j i)).const_mul _).mul_const _
  have hsum : (∑ j, ∑ i, P a i * skewPotential χ M D x i j * P j b) =
      ∫ p, ∑ j, ∑ i, P a i * (MeanPotential.momentKernel χ M j p.2 * D (x - p.1 • p.2) i -
        MeanPotential.momentKernel χ M i p.2 * D (x - p.1 • p.2) j) * P j b
          ∂MeanPotential.segMeasure d := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hI i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => hI i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ, integral_mul_const, integral_const_mul]
  rw [hentry, hsum, MeanPotential.segInt, MeanPotential.segInt]
  simp only [smul_eq_mul]
  rw [← integral_sub (hint2 a b) (hint2 b a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  set z := x - p.1 • p.2
  set w := p.2
  set m := MeanPotential.meanKernel χ M w with hm
  have hPw : ∀ c, (P *ᵥ w) c = ∑ j, P j c * w j := fun c => by
    change ∑ j, P c j * w j = _
    exact Finset.sum_congr rfl fun j _ => by rw [hsym c j]
  have hPDz : ∀ c, (P *ᵥ D z) c = ∑ i, P c i * D z i := fun c => rfl
  have key : ∀ a' b' : Fin d, m * (P *ᵥ w) b' * (P *ᵥ D z) a' =
      ∑ j, ∑ i, m * (P j b' * w j) * (P a' i * D z i) := fun a' b' => by
    rw [hPw, hPDz, Finset.mul_sum Finset.univ _ m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have key2 : m * (P *ᵥ w) a * (P *ᵥ D z) b =
      ∑ j, ∑ i, m * (P i a * w i) * (P b j * D z j) := by
    rw [key, Finset.sum_comm]
  rw [key, key2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MeanPotential.momentKernel, ← hm]
  rw [hsym i a, hsym b j]
  ring

theorem coordDeriv_clm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ →L[ℝ] E₂) (M : Mat d) {k : ℕ}
    (j : Fin k → Fin d) {g : Vec d → E₁} (hg : ContDiff ℝ ∞ g) (y : Vec d) :
    coordDeriv M j (fun x => T (g x)) y = T (coordDeriv M j g y) := by
  have e : (fun x => T (g x)) = T ∘ g := rfl
  rw [e, coordDeriv_eq_apply M j (T.contDiff.comp hg), coordDeriv_eq_apply M j hg,
    T.iteratedFDeriv_comp_left hg.contDiffAt (le_top_nat k)]
  rfl

end HDHC.X8
