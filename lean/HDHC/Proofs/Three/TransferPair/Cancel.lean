module

public import HDHC.Defs.Linear
public import HDHC.Defs.Compact.Cutoff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The cancellation of the skew terms, the integral

Helpers for `TransferPair.Stmt`: The field `K ∇g` of a skew matrix is smooth and free of divergence,
so its integral against the gradient of a Lipschitz function vanishes; hence the two skew terms
cancel.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal ContDiff

namespace HDHC.H12

variable {d : ℕ}

/-- The sum `V · ∇f` for the line derivatives of `f`. -/
noncomputable def dotGrad (V : Vec d) (f : Vec d → ℝ) (y : Vec d) : ℝ :=
  ∑ i, V i * lineDeriv ℝ f y (Pi.single i 1)

theorem contDiff_skewGrad (K : Mat d) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    ContDiff ℝ ∞ fun y => (K *ᵥ vecGrad g y) i := by
  simp only [mulVec, dotProduct, vecGrad]
  refine ContDiff.sum fun j _ => contDiff_const.mul ?_
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_skewGrad (K : Mat d) {g : Vec d → ℝ} (hc : HasCompactSupport g)
    (i : Fin d) : HasCompactSupport fun y => (K *ᵥ vecGrad g y) i := by
  refine (hc.fderiv ℝ).comp_left
    (g := fun L : Vec d →L[ℝ] ℝ => ∑ j, K i j * L (Pi.single j 1)) ?_
  simp

/-- `div (K ∇g) = 0` for a skew matrix `K`. -/
theorem sum_fderiv_skewGrad {K : Mat d} (hK : IsSkewMat K) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (y : Vec d) :
    ∑ i, fderiv ℝ (fun x => (K *ᵥ vecGrad g x) i) y (Pi.single i 1) = 0 := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  set H : Fin d → Fin d → ℝ := fun i j => fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single j 1)
    with hH
  have hsymm : ∀ i j, H i j = H j i := fun i j =>
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have h1 : ∀ i, fderiv ℝ (fun x => (K *ᵥ vecGrad g x) i) y (Pi.single i 1) =
      ∑ j, K i j * H i j := by
    intro i
    have h2 : ∀ j, DifferentiableAt ℝ (fun x => fderiv ℝ g x (Pi.single j 1)) y := fun j =>
      (hd y).clm_apply (differentiableAt_const _)
    have e : (fun x => (K *ᵥ vecGrad g x) i) =
        fun x => ∑ j, K i j * fderiv ℝ g x (Pi.single j 1) := rfl
    rw [e, fderiv_fun_sum fun j _ => (h2 j).const_mul _, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul (h2 j), _root_.smul_apply, smul_eq_mul,
      fderiv_clm_apply (hd y) (differentiableAt_const _)]
    simp [hH]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  have hskew : ∀ i j, K j i = -K i j := fun i j => by
    have h := congrFun (congrFun hK i) j
    simpa using h
  have h3 : ∑ i, ∑ j, K i j * H i j = -∑ i, ∑ j, K i j * H i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hskew i j, hsymm j i]; ring
  linarith

theorem aestronglyMeasurable_lineDeriv {f : Vec d → ℝ} (hf : Continuous f) (v : Vec d) :
    AEStronglyMeasurable (fun y => lineDeriv ℝ f y v) volume :=
  (measurable_lineDeriv hf).aestronglyMeasurable

theorem integrable_mul_lineDeriv {V f : Vec d → ℝ} {C : ℝ≥0} (hV : Integrable V)
    (hf : LipschitzWith C f) (v : Vec d) :
    Integrable fun y => V y * lineDeriv ℝ f y v := by
  refine hV.mul_bdd (c := C * ‖v‖) (aestronglyMeasurable_lineDeriv hf.continuous v) ?_
  exact Filter.Eventually.of_forall fun y => norm_lineDeriv_le_of_lipschitz ℝ hf

theorem integrable_dotGrad {V : Vec d → Vec d} {f : Vec d → ℝ} {C : ℝ≥0}
    (hV : ∀ i, Integrable fun y => V y i) (hf : LipschitzWith C f) :
    Integrable fun y => dotGrad (V y) f y :=
  integrable_finsetSum _ fun i _ => integrable_mul_lineDeriv (hV i) hf _

/-- A field `K ∇g` with compact support is orthogonal to the gradients of Lipschitz functions. -/
theorem integral_skewGrad_dotGrad {K : Mat d} (hK : IsSkewMat K) {g f : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {C : ℝ≥0} (hf : LipschitzWith C f) :
    ∫ y, dotGrad (K *ᵥ vecGrad g y) f y = 0 := by
  set V : Fin d → Vec d → ℝ := fun i y => (K *ᵥ vecGrad g y) i with hV
  have hVc : ∀ i, ContDiff ℝ ∞ (V i) := contDiff_skewGrad K hg
  have hVs : ∀ i, HasCompactSupport (V i) := hasCompactSupport_skewGrad K hc
  have hVi : ∀ i, Integrable (V i) := fun i => (hVc i).continuous.integrable_of_hasCompactSupport
    (hVs i)
  have hVd : ∀ i, Differentiable ℝ (V i) := fun i => (hVc i).differentiable (by simp)
  have hDc : ∀ i, Continuous fun y => fderiv ℝ (V i) y (Pi.single i 1) := fun i =>
    ((hVc i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : ∀ i, HasCompactSupport fun y => fderiv ℝ (V i) y (Pi.single i 1) := fun i =>
    (hVs i).fderiv_apply ℝ _
  have hfD : ∀ i, Integrable fun y => fderiv ℝ (V i) y (Pi.single i 1) * f y := fun i =>
    ((hDc i).mul hf.continuous).integrable_of_hasCompactSupport (hDs i).mul_right
  have h1 : ∀ i, ∫ y, V i y * lineDeriv ℝ f y (Pi.single i 1) =
      -∫ y, fderiv ℝ (V i) y (Pi.single i 1) * f y := by
    intro i
    obtain ⟨D, hD⟩ := (hVc i).lipschitzWith_of_hasCompactSupport (hVs i) (by simp)
    have h := hf.integral_lineDeriv_mul_eq (μ := volume) hD (hVs i) (Pi.single i 1)
    rw [← integral_neg]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans
      (h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)))
    · exact mul_comm _ _
    · simp only
      rw [(hVd i y).lineDeriv_eq_fderiv, map_neg, neg_mul]
  unfold dotGrad
  rw [integral_finsetSum _ fun i _ => integrable_mul_lineDeriv (hVi i) hf _]
  change ∑ i, ∫ y, V i y * lineDeriv ℝ f y (Pi.single i 1) = 0
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => hfD i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [← Finset.sum_mul, Pi.zero_apply]
  rw [sum_fderiv_skewGrad hK hg, zero_mul]

theorem lipschitz_mul_of_compact {f g : Vec d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f)
    (hg : LipschitzWith D g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ∃ E : ℝ≥0, LipschitzWith E fun y => f y * g y := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨N, hN⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  refine ⟨Real.toNNReal (M * D + N * C), LipschitzWith.of_dist_le' fun x y => ?_⟩
  rw [Real.dist_eq]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  have h1 : |g x - g y| ≤ D * dist x y := by
    rw [← Real.dist_eq]; exact hg.dist_le_mul x y
  have h2 : |f x - f y| ≤ C * dist x y := by
    rw [← Real.dist_eq]; exact hf.dist_le_mul x y
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul (hM x) h1 (abs_nonneg _) hM0)
    (mul_le_mul (hN y) h2 (abs_nonneg _) hN0)

/-- The two skew terms together have integral zero. Here `pu`, `pw` are the interpolations and
`su`, `sw` the smoothings. -/
theorem integral_skew_cancel {K : Mat d} (hK : IsSkewMat K) {χ su sw pu pw : Vec d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsu : ContDiff ℝ ∞ su)
    (hsw : ContDiff ℝ ∞ sw) {C D : ℝ≥0} (hpu : LipschitzWith C pu) (hpw : LipschitzWith D pw)
    (huc : HasCompactSupport pu) (hwc : HasCompactSupport pw) :
    ∫ y, (dotGrad (K *ᵥ (χ y • vecGrad su y + (su y - pu y) • vecGrad χ y)) pw y +
      dotGrad (K *ᵥ (χ y • vecGrad sw y + (sw y - pw y) • vecGrad χ y)) pu y) = 0 := by
  obtain ⟨E, hE⟩ := lipschitz_mul_of_compact hpu hpw huc hwc
  have hgu : ContDiff ℝ ∞ fun y => χ y * su y := hχ.mul hsu
  have hgw : ContDiff ℝ ∞ fun y => χ y * sw y := hχ.mul hsw
  have hcu : HasCompactSupport fun y => χ y * su y := hχc.mul_right
  have hcw : HasCompactSupport fun y => χ y * sw y := hχc.mul_right
  have hint : ∀ {g f : Vec d → ℝ} {L : ℝ≥0}, ContDiff ℝ ∞ g → HasCompactSupport g →
      LipschitzWith L f → Integrable fun y => dotGrad (K *ᵥ vecGrad g y) f y := by
    intro g f L hg hc hf
    exact integrable_dotGrad (fun i => (contDiff_skewGrad K hg i).continuous
      |>.integrable_of_hasCompactSupport (hasCompactSupport_skewGrad K hc i)) hf
  have key : ∀ᵐ y : Vec d,
      dotGrad (K *ᵥ (χ y • vecGrad su y + (su y - pu y) • vecGrad χ y)) pw y +
        dotGrad (K *ᵥ (χ y • vecGrad sw y + (sw y - pw y) • vecGrad χ y)) pu y =
      dotGrad (K *ᵥ vecGrad (fun x => χ x * su x) y) pw y +
        dotGrad (K *ᵥ vecGrad (fun x => χ x * sw x) y) pu y -
        dotGrad (K *ᵥ vecGrad χ y) (fun x => pu x * pw x) y := by
    filter_upwards [hpu.ae_differentiableAt, hpw.ae_differentiableAt] with y h1 h2
    have hmul : ∀ v, lineDeriv ℝ (fun x => pu x * pw x) y v =
        pu y * lineDeriv ℝ pw y v + pw y * lineDeriv ℝ pu y v := by
      intro v
      rw [(h1.fun_mul h2).lineDeriv_eq_fderiv, h1.lineDeriv_eq_fderiv, h2.lineDeriv_eq_fderiv,
        fderiv_fun_mul h1 h2]
      simp
    have hgrad : ∀ s : Vec d → ℝ, ContDiff ℝ ∞ s → ∀ q : ℝ,
        K *ᵥ (χ y • vecGrad s y + (s y - q) • vecGrad χ y) =
          K *ᵥ vecGrad (fun x => χ x * s x) y - q • (K *ᵥ vecGrad χ y) := by
      intro s hs q
      have e : vecGrad (fun x => χ x * s x) y = χ y • vecGrad s y + s y • vecGrad χ y := by
        funext i
        simp only [vecGrad]
        rw [fderiv_fun_mul (hχ.differentiable (by simp) y) (hs.differentiable (by simp) y)]
        simp [vecGrad]
      rw [← mulVec_smul, ← mulVec_sub, e]
      congr 1
      rw [sub_smul]; abel
    rw [hgrad su hsu, hgrad sw hsw]
    simp only [dotGrad, hmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have i1 := hint hgu hcu hpw
  have i2 := hint hgw hcw hpu
  have i3 := hint hχ hχc hE
  have i12 : Integrable fun y => dotGrad (K *ᵥ vecGrad (fun x => χ x * su x) y) pw y +
      dotGrad (K *ᵥ vecGrad (fun x => χ x * sw x) y) pu y := i1.add i2
  rw [integral_congr_ae key, integral_sub i12 i3, integral_add i1 i2,
    integral_skewGrad_dotGrad hK hgu hcu hpw, integral_skewGrad_dotGrad hK hgw hcw hpu,
    integral_skewGrad_dotGrad hK hχ hχc hE]
  ring

end HDHC.H12
