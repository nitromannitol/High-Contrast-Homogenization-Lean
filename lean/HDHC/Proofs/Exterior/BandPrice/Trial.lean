module

public import HDHC.Proofs.Exterior.BandPrice.Pointwise

/-!
# The derivatives of the flat load of the band

Helper of `BandPrice.Stmt`. The pair `(∇(r f), div (r s))` of the band with the multiplier `r` is,
after the map of the form, `(f A∇r/√U, A⁻¹σA⁻¹ A∇r) + r (P_l - P_{2l}) Z`, and its derivatives are
bounded by the size of the band.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type} {F : Level d n S} {χ : Vec d → ℝ} {B : Mat d} {l κ : ℝ}
  {Φ : Vec d → ℝ} {J : Vec d → Vec d}

/-- The two skew potentials of the tensor. -/
@[expose] noncomputable def bandSig (F : Level d n S) (χ : Vec d → ℝ) (B : Mat d) (l : ℝ)
    (Φ : Vec d → ℝ) (J : Vec d → Vec d) (x : Vec d) : Mat d :=
  skewPotential χ (bandMat B l 1) (driftField χ (some (bandMat B l 0)) F.Km (vecGrad Φ) J) x -
    skewPotential χ (bandMat B l 0) (driftField χ (some (bandMat B l 1)) F.Km (vecGrad Φ) J) x

theorem bandTensor_eq (x : Vec d) : bandTensor χ B l F.Km Φ J x =
    bandPot χ B l Φ x • F.Km + bandSig F χ B l Φ J x := by
  change _ + _ - _ = _ + (_ - _)
  rw [add_sub_assoc]
  rfl

/-- The flat load of the band with the multiplier `ρ`. -/
@[expose] noncomputable def bandLoad (F : Level d n S) (χ : Vec d → ℝ) (B : Mat d) (l : ℝ)
    (Φ : Vec d → ℝ) (J : Vec d → Vec d) (ρ : Vec d → ℝ) (x : Vec d) : Vec d × Vec d :=
  (vecGrad (fun y => ρ y * bandPot χ B l Φ y) x,
    rowDiv (fun y => ρ y • bandTensor χ B l F.Km Φ J y) x)

/-- The row divergence of `ψ K`. -/
theorem rowDiv_smul_const {ψ : Vec d → ℝ} (hψ : Differentiable ℝ ψ) (K : Mat d) (x : Vec d) :
    rowDiv (fun y => ψ y • K) x = K *ᵥ vecGrad ψ x := by
  funext i
  change ∑ j, fderiv ℝ (fun y => (ψ y • K) i) x (Pi.single j 1) j = ∑ j, K i j * vecGrad ψ x j
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (fun y => (ψ y • K) i) = fun y => ψ y • K i := rfl
  rw [e, fderiv_smul_const (hψ x), ContinuousLinearMap.smulRight_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]
  rfl

theorem divergence_skew_vecGrad {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Mat d} (hK : Kᵀ = -K)
    (x : Vec d) : divergence (fun y => K *ᵥ vecGrad ψ y) x = 0 := by
  have e : (fun y => K *ᵥ vecGrad ψ y) = rowDiv fun y => ψ y • K :=
    funext fun y => (rowDiv_smul_const (hψ.differentiable (by simp)) K y).symm
  rw [e]
  refine X5.divergence_rowDiv_skew (fun i k => ?_) (fun y => ?_) x
  · exact hψ.smul contDiff_const
  · change (ψ y • K)ᵀ = -(ψ y • K)
    rw [transpose_smul, hK, smul_neg]

namespace BandData

variable (h : BandData F χ B l κ Φ J)

include h

theorem drift_eq (i : Fin 2) : driftField χ (some (bandMat B l i)) F.Km (vecGrad Φ) J =
    fun x => kernelMean χ (bandMat B l i) J x -
      F.Km *ᵥ kernelMean χ (bandMat B l i) (vecGrad Φ) x := by
  funext x
  change kernelMean χ (bandMat B l i) (fun y => J y - F.Km *ᵥ vecGrad Φ y) x = _
  set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin F.Km).toContinuousLinearMap with hT
  have hi : LocallyIntegrable fun y => T (vecGrad Φ y) := locallyIntegrable_clm T h.locInt_grad
  change kernelMean χ (bandMat B l i) (fun y => J y - T (vecGrad Φ y)) x = _ - T _
  rw [MeanPotential.kernelMean_sub h.bump (h.posM i) h.locInt_J hi,
    MeanPotential.clm_kernelMean T h.bump (h.posM i) h.locInt_grad]

theorem contDiff_drift (i : Fin 2) :
    ContDiff ℝ ∞ (driftField χ (some (bandMat B l i)) F.Km (vecGrad Φ) J) := by
  rw [h.drift_eq]
  set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin F.Km).toContinuousLinearMap with hT
  exact (h.contDiff_meanJ i).sub (T.contDiff.comp (h.contDiff_meanGrad i))

theorem inv_drift (i : Fin 2) (x : Vec d) :
    F.A⁻¹ *ᵥ driftField χ (some (bandMat B l i)) F.Km (vecGrad Φ) J x =
      (kernelMean χ (bandMat B l i) (formField F Φ J) x).2 := by
  rw [h.drift_eq, h.meanField_eq, formMap_apply]

theorem divergence_drift (hdiv : ∀ x, divergence J x = 0) (i : Fin 2)
    (x : Vec d) :
    divergence (driftField χ (some (bandMat B l i)) F.Km (vecGrad Φ) J) x = 0 := by
  rw [h.drift_eq]
  have hg : kernelMean χ (bandMat B l i) (vecGrad Φ) =
      vecGrad (kernelMean χ (bandMat B l i) Φ) :=
    (MeanPotential.vecGrad_kernelMean h.bump (h.posM i) h.lip).symm
  have h1 : Differentiable ℝ (kernelMean χ (bandMat B l i) J) :=
    (h.contDiff_meanJ i).differentiable (by simp)
  have h2 : Differentiable ℝ fun y => F.Km *ᵥ kernelMean χ (bandMat B l i) (vecGrad Φ) y := by
    set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin F.Km).toContinuousLinearMap with hT
    exact (T.contDiff.comp (h.contDiff_meanGrad i)).differentiable (by simp)
  have h3 : divergence (kernelMean χ (bandMat B l i) J) x = 0 :=
    MeanPotential.divergence_kernelMean_eq_zero h.bump (h.posM i) h.smooth hdiv x
  have h4 : divergence (fun y => F.Km *ᵥ kernelMean χ (bandMat B l i) (vecGrad Φ) y) x = 0 := by
    rw [hg]
    exact divergence_skew_vecGrad (h.contDiff_meanPhi i) h.skew x
  have e : divergence (fun y => kernelMean χ (bandMat B l i) J y -
        F.Km *ᵥ kernelMean χ (bandMat B l i) (vecGrad Φ) y) x =
      divergence (kernelMean χ (bandMat B l i) J) x -
        divergence (fun y => F.Km *ᵥ kernelMean χ (bandMat B l i) (vecGrad Φ) y) x := by
    unfold divergence
    rw [fderiv_fun_sub (h1 x) (h2 x), ← Finset.sum_sub_distrib]
    rfl
  rw [e, h3, h4, sub_zero]

theorem contDiff_sig (i j : Fin d) : ContDiff ℝ ∞ fun x => bandSig F χ B l Φ J x i j := by
  simp only [bandSig, Matrix.sub_apply]
  exact (MeanPotential.contDiff_skewPotential h.bump (h.posM 1) (h.contDiff_drift 0) i j).sub
    (MeanPotential.contDiff_skewPotential h.bump (h.posM 0) (h.contDiff_drift 1) i j)

theorem contDiff_tensor (i j : Fin d) :
    ContDiff ℝ ∞ fun x => bandTensor χ B l F.Km Φ J x i j := by
  simp only [bandTensor_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (h.contDiff_bandPot.mul contDiff_const).add (h.contDiff_sig i j)

theorem skew_tensor (x : Vec d) : IsSkewMat (bandTensor χ B l F.Km Φ J x) := by
  have h1 := MeanPotential.isSkewMat_skewPotential χ (bandMat B l 1)
    (driftField χ (some (bandMat B l 0)) F.Km (vecGrad Φ) J) x
  have h2 := MeanPotential.isSkewMat_skewPotential χ (bandMat B l 0)
    (driftField χ (some (bandMat B l 1)) F.Km (vecGrad Φ) J) x
  change (bandTensor χ B l F.Km Φ J x)ᵀ = -bandTensor χ B l F.Km Φ J x
  rw [bandTensor_eq, bandSig, transpose_add, transpose_smul, transpose_sub, h.skew, h1, h2,
    neg_add, smul_neg]
  congr 1
  abel

theorem vecGrad_bandPot (x : Vec d) : vecGrad (bandPot χ B l Φ) x =
    kernelMean χ (bandMat B l 0) (vecGrad Φ) x - kernelMean χ (bandMat B l 1) (vecGrad Φ) x := by
  funext i
  rw [vecGrad, h.fderiv_bandPot]
  simp [vecDot, Pi.single_apply]

theorem rowDiv_sig (hdiv : ∀ x, divergence J x = 0)
    (x : Vec d) : rowDiv (bandSig F χ B l Φ J) x =
    (kernelMean χ (bandMat B l 0) J x - kernelMean χ (bandMat B l 1) J x) -
      F.Km *ᵥ (kernelMean χ (bandMat B l 0) (vecGrad Φ) x -
        kernelMean χ (bandMat B l 1) (vecGrad Φ) x) := by
  funext i
  set D0 := driftField χ (some (bandMat B l 0)) F.Km (vecGrad Φ) J with hD0
  set D1 := driftField χ (some (bandMat B l 1)) F.Km (vecGrad Φ) J with hD1
  have hs0 : ContDiff ℝ ∞ D0 := h.contDiff_drift 0
  have hs1 : ContDiff ℝ ∞ D1 := h.contDiff_drift 1
  have hrow : ∀ (M : Mat d), M.PosDef → ∀ D : Vec d → Vec d, ContDiff ℝ ∞ D →
      Differentiable ℝ fun y => skewPotential χ M D y i := fun M hM D hD =>
    differentiable_pi.2 fun j =>
      (MeanPotential.contDiff_skewPotential h.bump hM hD i j).differentiable (by simp)
  have e : (fun y => bandSig F χ B l Φ J y i) =
      (fun y => skewPotential χ (bandMat B l 1) D0 y i) -
        fun y => skewPotential χ (bandMat B l 0) D1 y i := rfl
  have hsub : divergence (fun y => bandSig F χ B l Φ J y i) x =
      divergence (fun y => skewPotential χ (bandMat B l 1) D0 y i) x -
        divergence (fun y => skewPotential χ (bandMat B l 0) D1 y i) x := by
    unfold divergence
    rw [e, fderiv_sub (hrow _ (h.posM 1) _ hs0 x) (hrow _ (h.posM 0) _ hs1 x),
      ← Finset.sum_sub_distrib]
    rfl
  change divergence (fun y => bandSig F χ B l Φ J y i) x = _
  -- the two means of the field `J - K ∇Φ` commute
  have hcomm : kernelMean χ (bandMat B l 1) D0 x = kernelMean χ (bandMat B l 0) D1 x := by
    set g : Vec d → Vec d := fun y => J y - F.Km *ᵥ vecGrad Φ y with hg
    have hgi : LocallyIntegrable g := by
      set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin F.Km).toContinuousLinearMap with hT
      exact h.locInt_J.sub (locallyIntegrable_clm T h.locInt_grad)
    exact MeanPotential.kernelMean_comm h.bump (h.posM 0) (h.posM 1) hgi x
  rw [hsub,
    MeanPotential.divergence_skewPotential h.bump (h.posM 1) hs0 (h.divergence_drift hdiv 0),
    MeanPotential.divergence_skewPotential h.bump (h.posM 0) hs1 (h.divergence_drift hdiv 1), hcomm]
  have e2 : ∀ k : Fin 2, driftField χ (some (bandMat B l k)) F.Km (vecGrad Φ) J x i =
      kernelMean χ (bandMat B l k) J x i -
        (F.Km *ᵥ kernelMean χ (bandMat B l k) (vecGrad Φ) x) i := fun k => by
    rw [h.drift_eq]
    rfl
  rw [hD0, hD1, e2, e2, mulVec_sub]
  simp only [Pi.sub_apply]
  ring

theorem rowDiv_tensor (hdiv : ∀ x, divergence J x = 0)
    (x : Vec d) : rowDiv (bandTensor χ B l F.Km Φ J) x =
    kernelMean χ (bandMat B l 0) J x - kernelMean χ (bandMat B l 1) J x := by
  funext i
  have hf : Differentiable ℝ (bandPot χ B l Φ) := h.contDiff_bandPot.differentiable (by simp)
  have h1 : Differentiable ℝ fun y => (bandPot χ B l Φ y • F.Km) i :=
    hf.smul_const (F.Km i)
  have h2 : Differentiable ℝ fun y => bandSig F χ B l Φ J y i :=
    differentiable_pi.2 fun j => (h.contDiff_sig i j).differentiable (by simp)
  have e : (fun y => bandTensor χ B l F.Km Φ J y i) =
      (fun y => (bandPot χ B l Φ y • F.Km) i) + fun y => bandSig F χ B l Φ J y i := by
    funext y
    rw [bandTensor_eq]
    rfl
  have hsum : rowDiv (bandTensor χ B l F.Km Φ J) x i =
      rowDiv (fun y => bandPot χ B l Φ y • F.Km) x i + rowDiv (bandSig F χ B l Φ J) x i := by
    unfold rowDiv divergence
    rw [e, fderiv_add (h1 x) (h2 x), ← Finset.sum_add_distrib]
    rfl
  rw [hsum, rowDiv_smul_const hf, h.rowDiv_sig hdiv, h.vecGrad_bandPot]
  simp only [Pi.sub_apply]
  ring

theorem contDiff_load_tensor {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (i k : Fin d) :
    ContDiff ℝ ∞ fun y => (ρ y • bandTensor χ B l F.Km Φ J y) i k := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hρ.mul (h.contDiff_tensor i k)

theorem rowDiv_load (hdiv : ∀ x, divergence J x = 0)
    {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec d) :
    rowDiv (fun y => ρ y • bandTensor χ B l F.Km Φ J y) x =
      ρ x • (kernelMean χ (bandMat B l 0) J x - kernelMean χ (bandMat B l 1) J x) +
        bandTensor χ B l F.Km Φ J x *ᵥ vecGrad ρ x := by
  funext i
  have hρ1 : Differentiable ℝ fun y => ρ y + 1 :=
    (hρ.differentiable (by simp)).add_const 1
  have hs : ∀ i j, Differentiable ℝ fun y => bandTensor χ B l F.Km Φ J y i j := fun i j =>
    (h.contDiff_tensor i j).differentiable (by simp)
  have e : (fun y => ρ y • bandTensor χ B l F.Km Φ J y) =
      fun y => ((ρ y + 1) - 1) • bandTensor χ B l F.Km Φ J y := by
    funext y
    rw [add_sub_cancel_right]
  rw [e, X6.rowDiv_sub_one_smul hρ1 hs, add_sub_cancel_right]
  have h1 : divergence (fun y => bandTensor χ B l F.Km Φ J y i) x =
      (kernelMean χ (bandMat B l 0) J x - kernelMean χ (bandMat B l 1) J x) i :=
    congrFun (h.rowDiv_tensor hdiv x) i
  rw [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_add_const, mul_comm]
  rfl

theorem vecGrad_load {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec d) :
    vecGrad (fun y => ρ y * bandPot χ B l Φ y) x =
      ρ x • (kernelMean χ (bandMat B l 0) (vecGrad Φ) x -
          kernelMean χ (bandMat B l 1) (vecGrad Φ) x) +
        bandPot χ B l Φ x • vecGrad ρ x := by
  rw [← h.vecGrad_bandPot]
  funext i
  have h1 : DifferentiableAt ℝ ρ x := hρ.differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (bandPot χ B l Φ) x := h.contDiff_bandPot.differentiable (by simp) x
  simp only [vecGrad, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul h1 h2]
  rfl

/-- The flat load after the map of the form. -/
theorem formMap_load (hdiv : ∀ x, divergence J x = 0)
    {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Vec d) :
    formMap F (bandLoad F χ B l Φ J ρ x) =
      (bandPot χ B l Φ x • ((√F.U)⁻¹ • (F.A *ᵥ vecGrad ρ x)) +
          ρ x • (kernelMean χ (bandMat B l 0) (formField F Φ J) x -
            kernelMean χ (bandMat B l 1) (formField F Φ J) x).1,
        (F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) *ᵥ (F.A *ᵥ vecGrad ρ x) +
          ρ x • (kernelMean χ (bandMat B l 0) (formField F Φ J) x -
            kernelMean χ (bandMat B l 1) (formField F Φ J) x).2) := by
  set dG := kernelMean χ (bandMat B l 0) (vecGrad Φ) x -
    kernelMean χ (bandMat B l 1) (vecGrad Φ) x with hdG
  set dJ := kernelMean χ (bandMat B l 0) J x - kernelMean χ (bandMat B l 1) J x with hdJ
  clear_value dG dJ
  have hΔ : kernelMean χ (bandMat B l 0) (formField F Φ J) x -
      kernelMean χ (bandMat B l 1) (formField F Φ J) x =
        ((√F.U)⁻¹ • (F.A *ᵥ dG), F.A⁻¹ *ᵥ (dJ - F.Km *ᵥ dG)) := by
    rw [h.meanField_eq, h.meanField_eq, ← map_sub, Prod.mk_sub_mk, formMap_apply, hdG, hdJ]
  have hW : rowDiv (fun y => ρ y • bandTensor χ B l F.Km Φ J y) x -
      F.Km *ᵥ vecGrad (fun y => ρ y * bandPot χ B l Φ y) x =
        ρ x • (dJ - F.Km *ᵥ dG) + bandSig F χ B l Φ J x *ᵥ vecGrad ρ x := by
    rw [h.rowDiv_load hdiv hρ, h.vecGrad_load hρ, ← hdG, ← hdJ, bandTensor_eq, add_mulVec,
      smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul, smul_sub]
    abel
  rw [hΔ]
  unfold bandLoad
  rw [formMap_apply, hW, h.vecGrad_load hρ, ← hdG]
  refine Prod.ext ?_ ?_
  · simp only [mulVec_add, mulVec_smul, smul_add]
    rw [add_comm, smul_comm (√F.U)⁻¹, smul_comm (√F.U)⁻¹]
  · simp only [mulVec_add, mulVec_smul]
    rw [add_comm]
    congr 1
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ h.det_A,
      Matrix.mul_one]

/-! ## The bounds of the derivatives -/

theorem bdd_sigPart {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a)
    (i : Fin 2) (b c : Fin d) :
    Bdd (l • B) y N (MeanPotential.segInt
      (fun w => MeanPotential.meanKernel χ (bandMat B l i.rev) w * (F.A⁻¹ *ᵥ w) c)
      (fun z => (kernelMean χ (bandMat B l i) (formField F Φ J) z).2 b)) (2 * l * κ * Y) := by
  have hκ := h.kappa_nonneg
  have hl := h.l_pos
  set M := bandMat B l i.rev with hM
  set w₀ : Vec d → ℝ := fun w => MeanPotential.meanKernel χ M w * (F.A⁻¹ *ᵥ w) c with hw₀
  have hwc : Continuous w₀ :=
    (MeanPotential.contDiff_meanKernel h.bump.contDiff M).continuous.mul
      ((continuous_apply c).comp (Continuous.matrix_mulVec continuous_const continuous_id))
  have hws : HasCompactSupport w₀ := (MeanPotential.hasCompactSupport_meanKernel
    (MeanPotential.hasCompactSupport_bump h.bump) (h.posM i.rev)).mul_right
  set T : Vec d × Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin d => ℝ) b).comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) with hT
  set H := kernelMean χ (bandMat B l i) (formField F Φ J) with hH
  have hHs : ContDiff ℝ ∞ H := h.contDiff_meanField i
  have hg : ContDiff ℝ ∞ fun z => (H z).2 b := T.contDiff.comp hHs
  have hT1 : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    exact (norm_le_pi_norm p.2 b).trans (norm_snd_le p)
  have hY0 := hY.nonneg
  refine bdd_of_coordDeriv (MeanPotential.contDiff_segInt hwc hws hg) (by positivity)
    fun k hk => ?_
  have key : ∀ j : Fin k → Fin d,
      ‖coordDeriv (l • B) j (MeanPotential.segInt w₀ fun z => (H z).2 b) y‖ₑ ≤
        ENNReal.ofReal (2 * l * κ) *
          X6.segAvg χ M (cellSupE (coordDeriv (l • B) j H)) a := by
    intro j
    rw [coordDeriv_segInt hwc hws hg]
    set g' := coordDeriv (l • B) j fun z => (H z).2 b with hg'
    have hg'e : ∀ z, g' z = T (coordDeriv (l • B) j H z) := fun z =>
      coordDeriv_clm T (l • B) j hHs z
    have hg'c : Continuous g' := by
      have e : g' = fun z => T (coordDeriv (l • B) j H z) := funext hg'e
      rw [e]
      exact T.continuous.comp (continuous_coordDeriv hHs _ j)
    have h1 : ‖MeanPotential.segInt w₀ g' y‖ₑ ≤
        ∫⁻ w, ENNReal.ofReal (MeanPotential.meanKernel χ M w) *
          ∫⁻ s in Icc (0 : ℝ) 1, ‖(F.A⁻¹ *ᵥ w) c * g' (y - s • w)‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      have hm : Continuous fun p : ℝ × Vec d => w₀ p.2 • g' (y - p.1 • p.2) :=
        (hwc.comp continuous_snd).smul
          (hg'c.comp (continuous_const.sub (continuous_fst.smul continuous_snd)))
      rw [MeanPotential.segMeasure, lintegral_prod_symm _ hm.enorm.measurable.aemeasurable]
      refine lintegral_congr fun w => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun s => ?_
      rw [hw₀]
      dsimp only
      rw [smul_eq_mul, mul_assoc, enorm_mul,
        Real.enorm_of_nonneg (MeanPotential.meanKernel_nonneg h.bump (h.posM i.rev) w)]
    refine h1.trans (lintegral_segment_le hy (coordDeriv (l • B) j H) _
      ENNReal.ofReal_ne_top fun w hw s => ?_)
    have ht : M = ((if i = 0 then 2 * l else l) • B) ∧ (if i = 0 then 2 * l else l) ≤ 2 * l ∧
        0 < (if i = 0 then 2 * l else l) := by
      rw [hM]
      fin_cases i
      · exact ⟨rfl, le_rfl, mul_pos two_pos hl⟩
      · exact ⟨rfl, show l ≤ 2 * l by linarith, hl⟩
    obtain ⟨ht1, ht2, ht3⟩ := ht
    rw [ht1] at hw
    have h4 := sqrt_inv_le_of_meanKernel_ne_zero (A := F.A) h.bump h.posB ht3 h.kappa hw
    have h5 : |(F.A⁻¹ *ᵥ w) c| ≤ 2 * l * κ := by
      have h6 : |(F.A⁻¹ *ᵥ w) c| ≤ √(vecNormSq (F.A⁻¹ *ᵥ w)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs, sq]
        exact Finset.single_le_sum (f := fun k => (F.A⁻¹ *ᵥ w) k * (F.A⁻¹ *ᵥ w) k)
          (fun k _ => mul_self_nonneg _) (Finset.mem_univ c)
      exact h6.trans (h4.trans (mul_le_mul_of_nonneg_right ht2 hκ))
    rw [enorm_mul, Real.enorm_eq_ofReal_abs]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal h5) ?_
    rw [hg'e, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((T.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hT1))
  have h2 : ∑ j : Fin k → Fin d,
      ‖coordDeriv (l • B) j (MeanPotential.segInt w₀ fun z => (H z).2 b) y‖ₑ ≤
        ENNReal.ofReal (2 * l * κ * Y) := by
    refine (Finset.sum_le_sum fun j _ => key j).trans ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (p := 2 * l * κ) (by positivity)]
    exact mul_le_mul_right (hY.avg i k hk) _
  simp only [← ofReal_norm] at h2
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

theorem bdd_conj_sig {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a)
    (b c : Fin d) :
    Bdd (l • B) y N (fun x => (F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) b c) (8 * l * κ * Y) := by
  have hPt : (F.A⁻¹)ᵀ = F.A⁻¹ := by rw [transpose_nonsing_inv, h.transpose_A]
  have hD : ∀ i : Fin 2, (fun z => (F.A⁻¹ *ᵥ
      driftField χ (some (bandMat B l i)) F.Km (vecGrad Φ) J z)) =
        fun z => (kernelMean χ (bandMat B l i) (formField F Φ J) z).2 := fun i =>
    funext (h.inv_drift i)
  have e : (fun x => (F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) b c) = fun x =>
      (MeanPotential.segInt
          (fun w => MeanPotential.meanKernel χ (bandMat B l (Fin.rev 0)) w * (F.A⁻¹ *ᵥ w) c)
          (fun z => (kernelMean χ (bandMat B l 0) (formField F Φ J) z).2 b) x -
        MeanPotential.segInt
          (fun w => MeanPotential.meanKernel χ (bandMat B l (Fin.rev 0)) w * (F.A⁻¹ *ᵥ w) b)
          (fun z => (kernelMean χ (bandMat B l 0) (formField F Φ J) z).2 c) x) -
      (MeanPotential.segInt
          (fun w => MeanPotential.meanKernel χ (bandMat B l (Fin.rev 1)) w * (F.A⁻¹ *ᵥ w) c)
          (fun z => (kernelMean χ (bandMat B l 1) (formField F Φ J) z).2 b) x -
        MeanPotential.segInt
          (fun w => MeanPotential.meanKernel χ (bandMat B l (Fin.rev 1)) w * (F.A⁻¹ *ᵥ w) b)
          (fun z => (kernelMean χ (bandMat B l 1) (formField F Φ J) z).2 c) x) := by
    funext x
    rw [bandSig, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
      conj_skewPotential_apply h.bump (h.posM 1) (h.contDiff_drift 0).continuous hPt,
      conj_skewPotential_apply h.bump (h.posM 0) (h.contDiff_drift 1).continuous hPt]
    have e0 : ∀ i c', (fun z => (F.A⁻¹ *ᵥ
        driftField χ (some (bandMat B l i)) F.Km (vecGrad Φ) J z) c') =
          fun z => (kernelMean χ (bandMat B l i) (formField F Φ J) z).2 c' := fun i c' =>
      funext fun z => congrFun (h.inv_drift i z) c'
    rw [e0, e0, e0, e0]
    rfl
  rw [e]
  have key := ((h.bdd_sigPart hY hy 0 b c).sub (h.bdd_sigPart hY hy 0 c b)).sub
    ((h.bdd_sigPart hY hy 1 b c).sub (h.bdd_sigPart hY hy 1 c b))
  exact key.mono (le_of_eq (by ring))

/-- **The derivatives of the flat load.** -/
theorem bdd_load (hdiv : ∀ x, divergence J x = 0)
    {N : ℕ} {a y : Vec d} {Y : ℝ}
    (hY : CellBound χ (l • B) (bandMat B l) N (formField F Φ J) a Y) (hy : y ∈ cellAt a)
    {ρ : Vec d → ℝ} (hρs : ContDiff ℝ ∞ ρ) {R Ra : ℝ} (hρ : Bdd (l • B) y N ρ R)
    (hρa : Bdd (l • B) y N (fun x => F.A *ᵥ vecGrad ρ x) Ra) :
    Bdd (l • B) y N (fun x => formMap F (bandLoad F χ B l Φ J ρ x))
      (2 ^ N * (12 * d ^ 2 * κ * l * Ra + 4 * R) * Y) := by
  have hY0 := hY.nonneg
  have hκ := h.kappa_nonneg
  have hl := h.l_pos
  have hsq : 0 < √F.U := Real.sqrt_pos.2 h.U_pos
  have hRa := hρa.2.1
  have hR := hρ.2.1
  set a2 : Vec d → Vec d := fun x => F.A *ᵥ vecGrad ρ x with ha2
  set Δ : Vec d → Vec d × Vec d := fun x =>
    kernelMean χ (bandMat B l 0) (formField F Φ J) x -
      kernelMean χ (bandMat B l 1) (formField F Φ J) x with hΔ
  have hΔb : Bdd (l • B) y N Δ (Y + Y) := h.bdd_delta hY hy
  have hfst : ‖ContinuousLinearMap.fst ℝ (Vec d) (Vec d)‖ ≤ 1 :=
    ContinuousLinearMap.norm_fst_le ..
  have hsnd : ‖ContinuousLinearMap.snd ℝ (Vec d) (Vec d)‖ ≤ 1 :=
    ContinuousLinearMap.norm_snd_le ..
  have hΔ1 : Bdd (l • B) y N (fun x => (Δ x).1) (Y + Y) :=
    (hΔb.clm (ContinuousLinearMap.fst ℝ (Vec d) (Vec d))).mono
      (mul_le_of_le_one_left (add_nonneg hY0 hY0) hfst)
  have hΔ2 : Bdd (l • B) y N (fun x => (Δ x).2) (Y + Y) :=
    (hΔb.clm (ContinuousLinearMap.snd ℝ (Vec d) (Vec d))).mono
      (mul_le_of_le_one_left (add_nonneg hY0 hY0) hsnd)
  have hf := h.bdd_bandPot hY hy
  -- the first component
  have ha1 : Bdd (l • B) y N (fun x => (√F.U)⁻¹ • a2 x) ((√F.U)⁻¹ * Ra) := by
    refine (hρa.clm ((√F.U)⁻¹ • ContinuousLinearMap.id ℝ (Vec d))).mono
      (mul_le_mul_of_nonneg_right ?_ hRa)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hsq.le]
    exact mul_le_of_le_one_right (inv_nonneg.2 hsq.le) ContinuousLinearMap.norm_id_le
  have T1 := hf.smul ha1
  have T2 := hρ.smul hΔ1
  have T4 := hρ.smul hΔ2
  -- the second component
  have ha2b : ∀ c, Bdd (l • B) y N (fun x => a2 x c) Ra := fun c => by
    refine (hρa.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) c)).mono
      (mul_le_of_le_one_left hRa ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    exact norm_le_pi_norm p c
  have T3 : Bdd (l • B) y N
      (fun x => (F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) *ᵥ a2 x)
      (d * (d * (2 ^ N * (8 * l * κ * Y) * Ra))) := by
    have hrow : ∀ b, Bdd (l • B) y N
        (fun x => ((F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) *ᵥ a2 x) b)
        (d * (2 ^ N * (8 * l * κ * Y) * Ra)) := by
      intro b
      have h1 := Bdd.sum (L := l • B) (y := y) (N := N) Finset.univ
        (g := fun c x => (F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) b c * a2 x c)
        (B := 2 ^ N * (8 * l * κ * Y) * Ra)
        fun c _ => (h.bdd_conj_sig hY hy b c).mul (ha2b c)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    exact Bdd.pi (by positivity) hrow
  have P1 := T1.add T2
  have P2 := T3.add T4
  have Q := (P1.clm (ContinuousLinearMap.inl ℝ (Vec d) (Vec d))).add
    (P2.clm (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)))
  have e : (fun x => formMap F (bandLoad F χ B l Φ J ρ x)) = fun x =>
      ContinuousLinearMap.inl ℝ (Vec d) (Vec d)
          (bandPot χ B l Φ x • ((√F.U)⁻¹ • a2 x) + ρ x • (Δ x).1) +
        ContinuousLinearMap.inr ℝ (Vec d) (Vec d)
          ((F.A⁻¹ * bandSig F χ B l Φ J x * F.A⁻¹) *ᵥ a2 x + ρ x • (Δ x).2) := by
    funext x
    rw [h.formMap_load hdiv hρs, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add]
  rw [e]
  refine Q.mono ?_
  have hP1 := P1.2.1
  have hP2 := P2.2.1
  refine (add_le_add (mul_le_of_le_one_left hP1 (ContinuousLinearMap.norm_inl_le_one ..))
    (mul_le_of_le_one_left hP2 (ContinuousLinearMap.norm_inr_le_one ..))).trans (le_of_eq ?_)
  have h1 : √F.U * (√F.U)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
  have h2 : (4 * (d : ℝ) ^ 2 * κ * l * √F.U * Y) * ((√F.U)⁻¹ * Ra) =
      4 * d ^ 2 * κ * l * Y * Ra := by
    linear_combination (4 * (d : ℝ) ^ 2 * κ * l * Y * Ra) * h1
  linear_combination (2 : ℝ) ^ N * h2

end BandData

end HDHC.X8
