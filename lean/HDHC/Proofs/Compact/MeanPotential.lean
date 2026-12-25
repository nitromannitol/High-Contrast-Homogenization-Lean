module

public import HDHC.Statements.Compact.MeanPotential
public import HDHC.Proofs.Compact.MeanPotential.Segment
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# `MeanPotential.Stmt`: the potential for a difference of means
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace MeanPotential

variable {d : ℕ}

theorem contDiff_vecGrad {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (vecGrad f) :=
  contDiff_pi.2 fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- `div (K ∇f) = 0` for a skew matrix `K`. -/
theorem sum_fderiv_skew_vecGrad {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) {K : Mat d}
    (hK : IsSkewMat K) (x : Vec d) :
    ∑ i, fderiv ℝ (fun y => (K *ᵥ vecGrad f y) i) x (Pi.single i 1) = 0 := by
  have hg : ∀ j, DifferentiableAt ℝ (fun y => vecGrad f y j) x := fun j =>
    (contDiff_pi.1 (contDiff_vecGrad hf) j).differentiable (by simp) x
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  set H : Fin d → Fin d → ℝ := fun i j =>
    fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) with hH
  have hsymm : ∀ i j, H i j = H j i := fun i j =>
    hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) _ _
  have hder : ∀ i j, fderiv ℝ (fun y => vecGrad f y j) x (Pi.single i 1) = H i j := by
    intro i j
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) = _
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp [hH]
  have hrow : ∀ i, fderiv ℝ (fun y => (K *ᵥ vecGrad f y) i) x (Pi.single i 1) =
      ∑ j, K i j * H i j := by
    intro i
    simp only [mulVec, dotProduct]
    rw [fderiv_fun_sum fun j _ => (hg j).const_mul _, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul (hg j), _root_.smul_apply, hder, smul_eq_mul]
  simp only [hrow]
  have h1 : ∑ i, ∑ j, K i j * H i j = -∑ i, ∑ j, K i j * H i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : K j i = -K i j := by
      have := congrFun (congrFun hK i) j
      simpa using this
    rw [h2, hsymm j i, neg_mul]
  linarith

/-- A smooth field that is divergence free in the sense of distributions has divergence zero. -/
theorem divergence_eq_zero_of_weak {J : Vec d → Vec d} (hJ : ContDiff ℝ ∞ J)
    (h : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ y, fderiv ℝ g y (J y) = 0)
    (x : Vec d) : divergence J x = 0 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun y => J y i := fun i => contDiff_pi.1 hJ i
  have e : divergence J = fun y => ∑ i, fderiv ℝ (fun z => J z i) y (Pi.single i 1) := by
    funext y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_apply (hJ.differentiable (by simp) y)]
    rfl
  have hcont : Continuous (divergence J) := by
    rw [e]
    exact continuous_finsetSum _ fun i _ =>
      ((hc i).continuous_fderiv (by simp)).clm_apply continuous_const
  have h0 : ∀ᵐ y : Vec d, divergence J y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable fun g hg hgs => ?_
    have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    have hgd : ∀ i, Integrable fun y => fderiv ℝ g y (Pi.single i 1) * J y i := fun i =>
      ((hg'.clm_apply continuous_const).mul (hc i).continuous).integrable_of_hasCompactSupport
        ((hgs.fderiv_apply ℝ (Pi.single i 1)).mul_right)
    have hdg : ∀ i, Integrable fun y => g y * fderiv ℝ (fun z => J z i) y (Pi.single i 1) :=
      fun i => (hg.continuous.mul (((hc i).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hgs.mul_right
    have hparts : ∀ i, ∫ y, g y * fderiv ℝ (fun z => J z i) y (Pi.single i 1) =
        -∫ y, fderiv ℝ g y (Pi.single i 1) * J y i := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hgd i) (hdg i)
        ((hg.continuous.mul (hc i).continuous).integrable_of_hasCompactSupport hgs.mul_right)
        (fun y _ => hg.differentiable (by simp) y) (fun y _ => (hc i).differentiable (by simp) y)
    simp only [e, smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hdg i]
    simp only [hparts, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun i _ => hgd i, neg_eq_zero]
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) (h g hg hgs)
    dsimp only
    rw [fderiv_apply_eq_vecDot g y (J y), vecDot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 h0) x

/-- `div P_L J = P_L div J = 0`. -/
theorem divergence_kernelMean_eq_zero {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {J : Vec d → Vec d} (hJ : ContDiff ℝ ∞ J) (h : ∀ x, divergence J x = 0) (x : Vec d) :
    divergence (kernelMean χ L J) x = 0 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun y => J y i := fun i => contDiff_pi.1 hJ i
  have hsm : ContDiff ℝ ∞ (kernelMean χ L J) :=
    contDiff_kernelMean hχ hL hJ.continuous.locallyIntegrable
  have hcg : ∀ i, Continuous fun y => vecGrad (fun z => J z i) y i := fun i =>
    (continuous_apply i).comp (contDiff_vecGrad (hc i)).continuous
  have hrow : ∀ i, (fderiv ℝ (kernelMean χ L J) x) (Pi.single i 1) i =
      kernelMean χ L (fun y => vecGrad (fun z => J z i) y i) x := by
    intro i
    have h1 : (fun y => kernelMean χ L J y i) = kernelMean χ L fun z => J z i :=
      funext fun y => kernelMean_apply hχ hL hJ.continuous.locallyIntegrable y i
    have h2 : (fderiv ℝ (kernelMean χ L J) x) (Pi.single i 1) i =
        vecGrad (kernelMean χ L fun z => J z i) x i := by
      rw [← h1, vecGrad, fderiv_apply (hsm.differentiable (by simp) x)]
      rfl
    have hl : LocallyLipschitz fun z => J z i :=
      (contDiff_infty.1 (hc i) 1).locallyLipschitz
    rw [h2, vecGrad_kernelMean hχ hL hl,
      kernelMean_apply hχ hL (locallyIntegrable_vecGrad hl)]
  simp only [divergence, hrow, kernelMean_eq_integral]
  rw [← integral_finsetSum _ fun i _ =>
    integrable_meanKernel_smul hχ hL (hcg i).locallyIntegrable x]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => ?_)
  have h0 : ∑ i, vecGrad (fun z => J z i) (x - t) i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h (x - t))
    rw [vecGrad, fderiv_apply (hJ.differentiable (by simp) _)]
    rfl
  simp only [Pi.zero_apply, ← Finset.smul_sum, h0, smul_zero]

private theorem locallyIntegrable_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) {g : Vec d → V}
    (hg : LocallyIntegrable g) : LocallyIntegrable fun x => T (g x) := by
  intro x
  obtain ⟨s, hs, hi⟩ := hg x
  exact ⟨s, hs, T.integrable_comp hi⟩

end MeanPotential

open MeanPotential

/-- C9. -/
theorem MeanPotential.proof : MeanPotential.Stmt := by
  intro d χ _ hχ
  refine ⟨?_, ?_, ?_⟩
  · intro L L' hL hL' g hg x
    simp only [meanDiff, optMean]
    rw [kernelMean_comm hχ hL hL' hg]
    abel
  · intro L hL Φ hΦ
    exact ⟨contDiff_kernelMean hχ hL hΦ.continuous.locallyIntegrable,
      fun x => congrFun (vecGrad_kernelMean hχ hL hΦ) x⟩
  intro o L' K' θ Φ J ho hL' hK hK0 hθ _ hΦ hJ hweak D σ B
  -- the inner means
  set Φ₁ : Vec d → ℝ := optMean χ o Φ with hΦ₁def
  set J₁ : Vec d → Vec d := optMean χ o J with hJ₁def
  set F₁ : Vec d → Vec d := optMean χ o (vecGrad Φ) with hF₁def
  have hdivJ := divergence_eq_zero_of_weak hJ hweak
  have h₁ : LocallyLipschitz Φ₁ ∧ F₁ = vecGrad Φ₁ ∧ ContDiff ℝ ∞ J₁ ∧
      (∀ x, divergence J₁ x = 0) ∧ (K' ≠ 0 → ContDiff ℝ ∞ Φ₁) := by
    rcases o with _ | L
    · exact ⟨hΦ, rfl, hJ, hdivJ, fun h => absurd (hK0 rfl) h⟩
    · have hL := ho L rfl
      have hs : ContDiff ℝ ∞ (kernelMean χ L Φ) :=
        contDiff_kernelMean hχ hL hΦ.continuous.locallyIntegrable
      exact ⟨(contDiff_infty.1 hs 1).locallyLipschitz,
        (vecGrad_kernelMean hχ hL hΦ).symm,
        contDiff_kernelMean hχ hL hJ.continuous.locallyIntegrable,
        divergence_kernelMean_eq_zero hχ hL hJ hdivJ, fun _ => hs⟩
  obtain ⟨hΦ₁, hF₁, hJ₁, hdivJ₁, hsm⟩ := h₁
  -- a smooth potential that can replace `Φ₁` wherever `K'` acts on it
  obtain ⟨Ψ, hΨ, hKΨ, hKφ⟩ : ∃ Ψ : Vec d → ℝ, ContDiff ℝ ∞ Ψ ∧
      (∀ x, K' *ᵥ vecGrad Ψ x = K' *ᵥ F₁ x) ∧
      ∀ x (v : Vec d), (Φ₁ x - kernelMean χ L' Φ₁ x) • (K' *ᵥ v) =
        (Ψ x - kernelMean χ L' Ψ x) • (K' *ᵥ v) := by
    by_cases h : K' = 0
    · exact ⟨fun _ => 0, contDiff_const, fun x => by simp [h], fun x v => by simp [h]⟩
    · exact ⟨Φ₁, hsm h, fun x => by rw [hF₁], fun _ _ => rfl⟩
  have hΨl : LocallyLipschitz Ψ := (contDiff_infty.1 hΨ 1).locallyLipschitz
  set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin K').toContinuousLinearMap with hT
  have hTv : ∀ v, T v = K' *ᵥ v := fun _ => rfl
  have hKg : ContDiff ℝ ∞ fun x => K' *ᵥ vecGrad Ψ x := T.contDiff.comp (contDiff_vecGrad hΨ)
  -- the drift field
  have hD : D = fun x => J₁ x - K' *ᵥ vecGrad Ψ x := by
    funext x
    rw [hKΨ]
    change driftField χ o K' (vecGrad Φ) J x = _
    rw [hJ₁def, hF₁def]
    unfold driftField
    rcases o with _ | L
    · rfl
    · have hL := ho L rfl
      have hF := locallyIntegrable_vecGrad hΦ
      have hTF : LocallyIntegrable fun y => K' *ᵥ vecGrad Φ y := locallyIntegrable_clm T hF
      simp only [optMean]
      rw [kernelMean_sub hχ hL hJ.continuous.locallyIntegrable hTF, ← hTv,
        clm_kernelMean T hχ hL hF]
      simp only [hTv]
  have hDs : ContDiff ℝ ∞ D := by
    rw [hD]
    exact hJ₁.sub hKg
  have hdivD : ∀ x, divergence D x = 0 := by
    intro x
    have h1 : ∀ i, (fderiv ℝ D x) (Pi.single i 1) i =
        (fderiv ℝ J₁ x) (Pi.single i 1) i -
          fderiv ℝ (fun y => (K' *ᵥ vecGrad Ψ y) i) x (Pi.single i 1) := by
      intro i
      have hJd := hJ₁.differentiable (by simp) x
      have hKd := hKg.differentiable (by simp) x
      rw [hD, fderiv_fun_sub hJd hKd, _root_.sub_apply, Pi.sub_apply, fderiv_apply hKd]
      rfl
    rw [divergence, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
      sum_fderiv_skew_vecGrad hΨ hK, sub_zero]
    exact hdivJ₁ x
  -- the skew potential
  have hσ : ∀ i j, ContDiff ℝ ∞ fun x => σ x i j := contDiff_skewPotential hχ hL' hDs
  have hskew : ∀ x, IsSkewMat (σ x) := isSkewMat_skewPotential χ L' D
  have hrow : ∀ x i, divergence (fun y => σ y i) x = D x i - kernelMean χ L' D x i :=
    fun x i => divergence_skewPotential hχ hL' hDs hdivD x i
  -- the corrected field
  set φ : Vec d → ℝ := fun x => Ψ x - kernelMean χ L' Ψ x with hφdef
  have hPΨ : ContDiff ℝ ∞ (kernelMean χ L' Ψ) :=
    contDiff_kernelMean hχ hL' hΨ.continuous.locallyIntegrable
  have hφ : ContDiff ℝ ∞ φ := hΨ.sub hPΨ
  have hB : B = fun x i => φ x * (K' *ᵥ vecGrad θ x) i + ∑ j, σ x i j * vecGrad θ x j := by
    funext x i
    have h1 : B x = φ x • (K' *ᵥ vecGrad θ x) + σ x *ᵥ vecGrad θ x := by
      rw [← hKφ x (vecGrad θ x)]
      rfl
    rw [h1]
    rfl
  have hθg : ∀ j, ContDiff ℝ ∞ fun x => vecGrad θ x j :=
    fun j => contDiff_pi.1 (contDiff_vecGrad hθ) j
  have hKθ : ∀ i, ContDiff ℝ ∞ fun x => (K' *ᵥ vecGrad θ x) i :=
    fun i => contDiff_pi.1 (T.contDiff.comp (contDiff_vecGrad hθ)) i
  have hBi : ∀ i, ContDiff ℝ ∞ fun x => B x i := by
    intro i
    simp only [hB]
    exact (hφ.mul (hKθ i)).add (ContDiff.sum fun j _ => (hσ i j).mul (hθg j))
  have hBs : ContDiff ℝ ∞ B := contDiff_pi.2 hBi
  have hdivB : ∀ x, divergence B x = -vecDot (vecGrad θ x) (meanDiff χ o L' J x) := by
    intro x
    have hd1 : ∀ {f : Vec d → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f x :=
      fun hf => hf.differentiable (by simp) x
    have h1 : ∀ i, (fderiv ℝ B x) (Pi.single i 1) i =
        vecGrad φ x i * (K' *ᵥ vecGrad θ x) i +
          φ x * fderiv ℝ (fun y => (K' *ᵥ vecGrad θ y) i) x (Pi.single i 1) +
          ∑ j, (fderiv ℝ (fun y => σ y i j) x (Pi.single i 1) * vecGrad θ x j +
            σ x i j * fderiv ℝ (fun y => vecGrad θ y j) x (Pi.single i 1)) := by
      intro i
      have e1 : (fderiv ℝ B x) (Pi.single i 1) i =
          fderiv ℝ (fun y => B y i) x (Pi.single i 1) := by
        rw [fderiv_apply (hBs.differentiable (by simp) x)]
        rfl
      have e2 : (fun y => B y i) = fun y =>
          φ y * (K' *ᵥ vecGrad θ y) i + ∑ j, σ y i j * vecGrad θ y j := by
        simp only [hB]
      have hprod : ∀ j, DifferentiableAt ℝ (fun y => σ y i j * vecGrad θ y j) x :=
        fun j => hd1 ((hσ i j).mul (hθg j))
      rw [e1, e2, fderiv_fun_add (hd1 (hφ.mul (hKθ i)))
          (hd1 (ContDiff.sum fun j _ => (hσ i j).mul (hθg j))),
        fderiv_fun_mul (hd1 hφ) (hd1 (hKθ i)), fderiv_fun_sum fun j _ => hprod j]
      simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      congr 1
      · simp only [vecGrad]
        ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [fderiv_fun_mul (hd1 (hσ i j)) (hd1 (hθg j))]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
    have hA : ∀ j, ∑ i, fderiv ℝ (fun y => σ y i j) x (Pi.single i 1) =
        -(D x j - kernelMean χ L' D x j) := by
      intro j
      rw [← hrow x j, divergence, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : (fun y => σ y i j) = fun y => -(σ y j i) := by
        funext y
        have := congrFun (congrFun (hskew y) j) i
        simpa using this
      rw [e, fderiv_fun_neg, _root_.neg_apply,
        fderiv_pi fun k => hd1 (hσ j k), ContinuousLinearMap.pi_apply]
    have hzero : ∑ i, ∑ j, σ x i j * fderiv ℝ (fun y => vecGrad θ y j) x (Pi.single i 1) = 0 := by
      have h2 : ∀ i, ∑ j, σ x i j * fderiv ℝ (fun y => vecGrad θ y j) x (Pi.single i 1) =
          fderiv ℝ (fun y => (σ x *ᵥ vecGrad θ y) i) x (Pi.single i 1) := by
        intro i
        simp only [mulVec, dotProduct]
        rw [fderiv_fun_sum fun j _ => (hd1 (hθg j)).const_mul _, _root_.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fderiv_const_mul (hd1 (hθg j)), _root_.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => h2 i]
      exact sum_fderiv_skew_vecGrad hθ (hskew x) x
    have hgφ : vecGrad φ x = vecGrad Ψ x - kernelMean χ L' (vecGrad Ψ) x := by
      rw [← vecGrad_kernelMean hχ hL' hΨl]
      funext i
      simp only [vecGrad, hφdef, Pi.sub_apply]
      rw [fderiv_fun_sub (hd1 hΨ) (hd1 hPΨ), _root_.sub_apply]
    have hDm : ∀ j, D x j - kernelMean χ L' D x j =
        meanDiff χ o L' J x j - (K' *ᵥ vecGrad φ x) j := by
      intro j
      have hg := (contDiff_vecGrad hΨ).continuous.locallyIntegrable (μ := volume)
      have e : kernelMean χ L' D x =
          kernelMean χ L' J₁ x - K' *ᵥ kernelMean χ L' (vecGrad Ψ) x := by
        rw [hD, kernelMean_sub hχ hL' hJ₁.continuous.locallyIntegrable
          hKg.continuous.locallyIntegrable, ← hTv, clm_kernelMean T hχ hL' hg]
        simp only [hTv]
      have e' : meanDiff χ o L' J x = J₁ x - kernelMean χ L' J₁ x := rfl
      rw [e, e', hgφ, mulVec_sub, hD]
      simp only [Pi.sub_apply]
      ring
    have hsk : vecDot (vecGrad φ x) (K' *ᵥ vecGrad θ x) =
        -vecDot (vecGrad θ x) (K' *ᵥ vecGrad φ x) := by
      change vecGrad φ x ⬝ᵥ K' *ᵥ vecGrad θ x = -(vecGrad θ x ⬝ᵥ K' *ᵥ vecGrad φ x)
      rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have hsum : divergence B x = vecDot (vecGrad φ x) (K' *ᵥ vecGrad θ x) +
        ∑ j, (-(D x j - kernelMean χ L' D x j)) * vecGrad θ x j := by
      rw [divergence, Finset.sum_congr rfl fun i _ => h1 i]
      simp only [Finset.sum_add_distrib]
      rw [← Finset.mul_sum, sum_fderiv_skew_vecGrad hθ hK, mul_zero, add_zero, hzero, add_zero,
        Finset.sum_comm]
      simp only [← Finset.sum_mul, hA]
      rfl
    rw [hsum, hsk]
    simp only [hDm, vecDot, neg_sub, sub_mul, Finset.sum_sub_distrib]
    have e1 : ∑ j, (K' *ᵥ vecGrad φ x) j * vecGrad θ x j =
        ∑ j, vecGrad θ x j * (K' *ᵥ vecGrad φ x) j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e2 : ∑ j, meanDiff χ o L' J x j * vecGrad θ x j =
        ∑ j, vecGrad θ x j * meanDiff χ o L' J x j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e1, e2]
    ring
  refine ⟨hDs, hBs, hskew, hdivD, hrow, hdivB, fun A x hA => ?_⟩
  intro κ
  refine ⟨?_, ?_⟩
  · have e : meanDiff χ o L' Φ x = Φ₁ x - kernelMean χ L' Φ₁ x := rfl
    rw [e, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_sub_kernelMean_le hχ hL' hΦ₁ x).trans_eq (lintegral_congr fun y => ?_)
    change _ * _ = ENNReal.ofReal (meanKernel χ L' y) * _
    congr 1
    refine lintegral_congr fun s => ?_
    rw [← Real.enorm_eq_ofReal_abs, ← hF₁]
    congr 1
    have hAt : Aᵀ = A := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hA.isHermitian.eq
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
    change y ⬝ᵥ F₁ (x - s • y) = (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ F₁ (x - s • y))
    rw [dotProduct_mulVec, ← mulVec_transpose, hAt, mulVec_mulVec, mul_nonsing_inv A hAu,
      one_mulVec]
  · have hAt : (A⁻¹)ᵀ = A⁻¹ := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hA.inv.isHermitian.eq
    exact opNorm_conj_skewPotential_le hχ hL' hDs.continuous hAt x

end HDHC
