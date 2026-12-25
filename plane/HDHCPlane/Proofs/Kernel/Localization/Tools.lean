import HDHCPlane.Proofs.Cube.PairBound.Solution
import HDHCPlane.Defs.Local

/-!
# Tools for `Localization.Stmt`: Sobolev functions, solutions and energy norms on a cube

Restrictions of `H¹_loc` functions to bounded open sets, linearity of the equation, and the
monotonicity of the normalized energy.
-/

open MeasureTheory

namespace HDHC.Plane.P10

variable {U V S S' : Set (Vec 2)} {u : Vec 2 → ℝ} {g g₁ g₂ : Vec 2 → Vec 2}

/-! ## Sobolev functions -/

/-- A `H¹_loc(U)` function is in `H¹(V)` if `V` is open and its closure is a compact part of `U`. -/
def h1OfLoc (h : IsH1Loc U u g) (hVo : IsOpen V) (hc : IsCompact (closure V))
    (hVU : closure V ⊆ U) : H1Function V where
  toFun := u
  grad := g
  memL2 := (h.memL2 _ hc hVU).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  gradMemL2 i :=
    ((h.gradMemL2 _ hc hVU).mono_measure (Measure.restrict_mono subset_closure le_rfl)).eval i
  hasWeakGradient i := Homogenization.HasWeakPartialDerivOn.restrict (U := U) hVo
    (subset_closure.trans hVU) (h.hasWeakGradient i)

private theorem memLp_restrict_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Vec 2 → E}
    (hf : Continuous f) {K : Set (Vec 2)} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hM))

/-- An affine function `x ↦ e · x + c`. -/
theorem isH1Loc_affine (e : Vec 2) (c : ℝ) :
    IsH1Loc Set.univ (fun x => vecDot e x + c) (fun _ => e) := by
  have hf : ContDiff ℝ 1 fun x : Vec 2 => vecDot e x + c := by
    unfold vecDot
    fun_prop
  refine ⟨fun K hK _ => memLp_restrict_of_continuous hf.continuous hK,
    fun K hK _ => memLp_restrict_of_continuous continuous_const hK, fun i => ?_⟩
  have h := Homogenization.HasWeakPartialDerivOn.of_contDiff (U := Set.univ) (i := i) hf
  have e' : (fun x : Vec 2 => (fderiv ℝ (fun x => vecDot e x + c) x)
      (Homogenization.basisVec i)) = fun _ => e i := by
    funext x
    have hd : HasFDerivAt (fun x : Vec 2 => vecDot e x + c)
        (∑ j, e j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j) x := by
      unfold vecDot
      refine (HasFDerivAt.fun_sum fun j _ => ?_).add_const c
      exact (hasFDerivAt_apply j x).const_mul (e j)
    rw [hd.fderiv]
    fin_cases i <;> simp [Homogenization.basisVec]
  rw [e'] at h
  exact h

/-! ## Solutions -/

theorem isWeakSol_mono {A : CoeffField 2} (h : IsWeakSol A U g) (hVU : V ⊆ U) :
    IsWeakSol A V g := by
  intro φ hφ
  have h0 : ∀ W : Set (Vec 2), tsupport φ ⊆ W →
      ∫ x in W, vecDot (matVecMul (A x) (g x)) (grad φ x) =
        ∫ x, vecDot (matVecMul (A x) (g x)) (grad φ x) := by
    intro W hW
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hz : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hc => hx (hW (tsupport_fderiv_subset ℝ hc))
    simp [vecDot, grad, hz]
  rw [h0 V hφ.tsupport_subset, ← h0 U (hφ.tsupport_subset.trans hVU)]
  exact h φ ⟨hφ.contDiff, hφ.hasCompactSupport, hφ.tsupport_subset.trans hVU⟩

/-! ## A cube on which the field is elliptic -/

section Cube

variable (a : CoeffSpace 2) {Q : Cube 2} (hQ : 0 < Q.side)
include hQ

theorem memLp_flux (hg : MemLp g 2 (volume.restrict Q.toSet)) :
    MemLp (fun x => matVecMul (a.field x) (g x)) 2 (volume.restrict Q.toSet) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  have h := P2.memLp_flux_coeffOn (U := Q.domain hQ) A hg
  rw [hA] at h
  exact h

theorem isWeakSol_sub (hg₁ : MemLp g₁ 2 (volume.restrict Q.toSet))
    (hg₂ : MemLp g₂ 2 (volume.restrict Q.toSet)) (h₁ : IsWeakSol a.field Q.toSet g₁)
    (h₂ : IsWeakSol a.field Q.toSet g₂) :
    IsWeakSol a.field Q.toSet fun x => g₁ x - g₂ x := by
  intro φ hφ
  have hgrad : MemLp (grad φ) 2 (volume.restrict Q.toSet) := by
    refine MemLp.of_eval fun i => ?_
    have hc : Continuous fun x => (fderiv ℝ φ x) (Pi.single i 1) :=
      (hφ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport
      (hφ.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1))).restrict _
  have i₁ := P2.integrable_vecDot_of_memLp (memLp_flux a hQ hg₁) hgrad
  have i₂ := P2.integrable_vecDot_of_memLp (memLp_flux a hQ hg₂) hgrad
  have e : (fun x => vecDot (matVecMul (a.field x) (g₁ x - g₂ x)) (grad φ x)) = fun x =>
      vecDot (matVecMul (a.field x) (g₁ x)) (grad φ x) -
        vecDot (matVecMul (a.field x) (g₂ x)) (grad φ x) := by
    funext x
    simp only [vecDot, matVecMul, Fin.sum_univ_two, Pi.sub_apply]
    ring
  rw [e, integral_sub i₁ i₂, h₁ φ hφ, h₂ φ hφ, sub_zero]

theorem ae_elliptic :
    ∃ lam Lam : ℝ, ∀ᵐ x ∂volume.restrict Q.toSet,
      Homogenization.IsEllipticMatrix lam Lam (a.field x) := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  refine ⟨A.lam, A.Lam, ?_⟩
  rw [← hA]
  exact A.aeElliptic

theorem integrableOn_energy (hg : MemLp g 2 (volume.restrict Q.toSet)) :
    IntegrableOn (fun x => vecDot (g x) (matVecMul (symmPart (a.field x)) (g x))) Q.toSet := by
  obtain ⟨A, hA⟩ := a.exists_coeffOn Q hQ
  exact P2.integrable_symmEnergy (U := Q.domain hQ) A (by rw [hA])
    hg

theorem ae_energy_nonneg :
    ∀ᵐ x ∂volume.restrict Q.toSet,
      ∀ v : Vec 2, 0 ≤ vecDot v (matVecMul (symmPart (a.field x)) v) := by
  obtain ⟨lam, Lam, h⟩ := ae_elliptic a hQ
  filter_upwards [h] with x hx v
  exact P2.vecDot_symmPart_nonneg hx v

/-- `⟨Z_w⟩² = 2 ‖s^{1/2} ∇w‖²`. -/
theorem pairNorm_solPair (hS : S ⊆ Q.toSet) (g : Vec 2 → Vec 2) :
    pairNorm a.field S (solPair a.field g) = √2 * energyNorm a.field S g := by
  obtain ⟨lam, Lam, h⟩ := ae_elliptic a hQ
  unfold pairNorm energyNorm
  rw [← Real.sqrt_mul two_pos.le]
  congr 1
  refine Eq.trans ?_ (volumeAverage_two_mul _ _)
  refine volumeAverage_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hS h] with x hx
  exact P2.pairEnergy_self_flux hx _

/-- The energy norm of a difference. -/
theorem energyNorm_sub_le (hS : S ⊆ Q.toSet) (hg₁ : MemLp g₁ 2 (volume.restrict Q.toSet))
    (hg₂ : MemLp g₂ 2 (volume.restrict Q.toSet)) :
    energyNorm a.field S (fun x => g₁ x - g₂ x) ≤
      2 * (energyNorm a.field S g₁ + energyNorm a.field S g₂) := by
  set E : (Vec 2 → Vec 2) → Vec 2 → ℝ := fun g x =>
    vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) with hE
  have hi : ∀ g, MemLp g 2 (volume.restrict Q.toSet) → IntegrableOn (E g) S :=
    fun g hg => (integrableOn_energy a hQ hg).mono_set hS
  have hpos : ∀ g : Vec 2 → Vec 2, ∀ᵐ x ∂volume.restrict S, 0 ≤ E g x := fun g => by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS (ae_energy_nonneg a hQ)] with x hx
    exact hx _
  have hv : ∀ g, 0 ≤ volumeAverage S (E g) := fun g =>
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae (hpos g))
  have hle : volumeAverage S (E fun x => g₁ x - g₂ x) ≤
      2 * volumeAverage S (E g₁) + 2 * volumeAverage S (E g₂) := by
    unfold volumeAverage
    have h : ∫ x in S, E (fun x => g₁ x - g₂ x) x ≤ ∫ x in S, (2 * E g₁ x + 2 * E g₂ x) := by
      refine integral_mono_ae (hi _ (hg₁.sub hg₂))
        (((hi _ hg₁).const_mul 2).add ((hi _ hg₂).const_mul 2)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS (ae_energy_nonneg a hQ)] with x hx
      have h0 := hx (g₁ x + g₂ x)
      simp only [hE]
      simp only [vecDot, matVecMul, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply] at h0 ⊢
      linarith
    rw [integral_add ((hi _ hg₁).const_mul 2) ((hi _ hg₂).const_mul 2), integral_const_mul,
      integral_const_mul] at h
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ENNReal.toReal_nonneg)).trans
      (le_of_eq ?_)
    ring
  change √(volumeAverage S (E fun x => g₁ x - g₂ x)) ≤
    2 * (√(volumeAverage S (E g₁)) + √(volumeAverage S (E g₂)))
  have h1 := Real.sq_sqrt (hv g₁)
  have h2 := Real.sq_sqrt (hv g₂)
  have h3 := Real.sqrt_nonneg (volumeAverage S (E g₁))
  have h4 := Real.sqrt_nonneg (volumeAverage S (E g₂))
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg h3 h4]

/-- Passing to a smaller set costs the square root of the ratio of the volumes. -/
theorem energyNorm_mono (hS : S ⊆ S') (hS' : S' ⊆ Q.toSet)
    (hg : MemLp g 2 (volume.restrict Q.toSet)) {K : ℝ} (hK : 0 ≤ K) (h0 : 0 < volume.real S)
    (hvol : volume.real S' ≤ K ^ 2 * volume.real S) :
    energyNorm a.field S g ≤ K * energyNorm a.field S' g := by
  set E : Vec 2 → ℝ := fun x => vecDot (g x) (matVecMul (symmPart (a.field x)) (g x)) with hE
  have hi : IntegrableOn E S' := (integrableOn_energy a hQ hg).mono_set hS'
  have hpos : ∀ᵐ x ∂volume.restrict S', 0 ≤ E x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS' (ae_energy_nonneg a hQ)] with x hx
    exact hx _
  have hI : 0 ≤ ∫ x in S', E x := integral_nonneg_of_ae hpos
  have hfin : volume S' ≠ ⊤ := measure_ne_top_of_subset hS' Q.volume_ne_top
  have h0' : 0 < volume.real S' :=
    h0.trans_le (measureReal_mono hS hfin)
  have hle : volumeAverage S E ≤ K ^ 2 * volumeAverage S' E := by
    unfold volumeAverage
    change (volume.real S)⁻¹ * _ ≤ K ^ 2 * ((volume.real S')⁻¹ * _)
    have h1 : ∫ x in S, E x ≤ ∫ x in S', E x :=
      setIntegral_mono_set hi hpos (LE.le.eventuallySubset hS)
    have h2 : (volume.real S)⁻¹ ≤ K ^ 2 * (volume.real S')⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h0', inv_mul_le_iff₀ h0, mul_comm]
      exact hvol
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h0.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hI
  change √(volumeAverage S E) ≤ K * √(volumeAverage S' E)
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]

end Cube

end HDHC.Plane.P10
