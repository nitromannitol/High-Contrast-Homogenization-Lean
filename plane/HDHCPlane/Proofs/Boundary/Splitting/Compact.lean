import HDHCPlane.Proofs.Cube.PairBound.Solution
import HDHC.Bridge.Response
import HDHC.Bridge.Basic
import HDHCPlane.Defs.Boundary
import Homogenization.Sobolev.Truncation.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Testing with compactly supported `H¹` functions

A field that is orthogonal to the gradients of the test functions of a cube is orthogonal to the
gradient of every `H¹` function that vanishes off a compact subset of the cube; `div R∇ = 0`.
-/

open MeasureTheory
open scoped ContDiff

namespace HDHC.Plane.P12

variable {Q : Cube 2} {w : H1Function Q.toSet} {K : Set (Vec 2)}

/-- A function of `H¹(Q)` with compact support in `Q` is in `H¹₀(Q)`, with the same gradient. -/
theorem exists_h10_of_compactSupport (hQ : 0 < Q.side) (hK : IsCompact K) (hKQ : K ⊆ Q.toSet)
    (hw : ∀ x, x ∉ K → w.toFun x = 0) :
    ∃ v : Homogenization.H10Function Q.toSet,
      ∀ᵐ x ∂volume.restrict Q.toSet, v.toH1Function.grad x = w.grad x := by
  obtain ⟨v, hv⟩ := Homogenization.memH10_of_compactSupport (Q.domain hQ).isDomain w.toLib
    hK hKQ hw
  change v.toH1Function.toFun = w.toFun at hv
  refine ⟨v, ?_⟩
  have key : ∀ i, ∀ᵐ x ∂volume.restrict Q.toSet, v.toH1Function.grad x i = w.grad x i := by
    intro i
    have hfin : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact Q.volume_ne_top.lt_top⟩
    have hv2 : MemLp (fun x => v.toH1Function.grad x i) 2 (volume.restrict Q.toSet) :=
      v.toH1Function.gradMemL2 i
    have hf : MemLp (fun x => v.toH1Function.grad x i - w.grad x i) 2
        (volume.restrict Q.toSet) := hv2.sub (w.gradMemL2 i)
    have h0 := Q.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (f := fun x => v.toH1Function.grad x i - w.grad x i)
      (IntegrableOn.locallyIntegrableOn (hf.integrable one_le_two)) (fun g g1 g2 g3 => ?_)
    · rw [ae_restrict_iff' Q.measurableSet]
      filter_upwards [h0] with x hx hxQ
      exact sub_eq_zero.1 (hx hxQ)
    have hg : MemLp g 2 (volume.restrict Q.toSet) :=
      (g1.continuous.memLp_of_hasCompactSupport g2).restrict _
    have i1 : Integrable (fun x => v.toH1Function.grad x i * g x) (volume.restrict Q.toSet) :=
      hv2.integrable_mul hg
    have i2 : Integrable (fun x => w.grad x i * g x) (volume.restrict Q.toSet) :=
      (w.gradMemL2 i).integrable_mul hg
    have e1 := v.toH1Function.hasWeakGradient i g g1 g2 g3
    have e2 := w.hasWeakGradient i g g1 g2 g3
    rw [hv] at e1
    have e : ∫ x in Q.toSet, v.toH1Function.grad x i * g x =
        ∫ x in Q.toSet, w.grad x i * g x := neg_injective (e1.symm.trans e2)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q.toSet) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h' => hx (g3 h')]]
    have e' : ∫ x in Q.toSet, g x • (v.toH1Function.grad x i - w.grad x i) =
        (∫ x in Q.toSet, v.toH1Function.grad x i * g x) -
          ∫ x in Q.toSet, w.grad x i * g x := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
    rw [e', e, sub_self]
  filter_upwards [ae_all_iff.2 key] with x hx
  exact funext hx

/-- `∫_Q F · ∇w = 0` if `F` is orthogonal to the gradients of the test functions. -/
theorem integral_vecDot_grad_eq_zero (hQ : 0 < Q.side) (hK : IsCompact K) (hKQ : K ⊆ Q.toSet)
    (hw : ∀ x, x ∉ K → w.toFun x = 0) {F : Vec 2 → Vec 2}
    (hF : MemLp F 2 (volume.restrict Q.toSet))
    (h : ∀ φ : Vec 2 → ℝ, IsLocalTest Q.toSet φ →
      ∫ x in Q.toSet, vecDot (F x) (grad φ x) = 0) :
    ∫ x in Q.toSet, vecDot (F x) (w.grad x) = 0 := by
  obtain ⟨v, hv⟩ := exists_h10_of_compactSupport hQ hK hKQ hw
  refine (integral_congr_ae ?_).trans (P2.setIntegral_vecDot_H10_grad_eq_zero hF h v)
  filter_upwards [hv] with x hx
  rw [hx]

/-- `div R∇ = 0`: `∫_Q ∇v · R ∇w = 0`. -/
theorem integral_vecDot_rot_grad_eq_zero (hQ : 0 < Q.side) (hK : IsCompact K) (hKQ : K ⊆ Q.toSet)
    (hw : ∀ x, x ∉ K → w.toFun x = 0) (v : H1Function Q.toSet) :
    ∫ x in Q.toSet, vecDot (v.grad x) (matVecMul !![0, -1; 1, 0] (w.grad x)) = 0 := by
  set F : Vec 2 → Vec 2 := fun x => ![v.grad x 1, -v.grad x 0] with hF
  have hFm : MemLp F 2 (volume.restrict Q.toSet) := by
    refine MemLp.of_eval fun i => ?_
    fin_cases i
    · exact v.gradMemL2 1
    · exact (v.gradMemL2 0).neg
  have alg : ∀ x (g : Vec 2), vecDot (v.grad x) (matVecMul !![0, -1; 1, 0] g) =
      vecDot (F x) g := by
    intro x g
    simp [hF, vecDot, matVecMul, Fin.sum_univ_two]
    ring
  simp only [alg]
  refine integral_vecDot_grad_eq_zero hQ hK hKQ hw hFm fun φ hφ => ?_
  have d : ∀ a : Vec 2, ContDiff ℝ ∞ fun x => fderiv ℝ φ x a := fun a =>
    (hφ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have dc : ∀ a : Vec 2, HasCompactSupport fun x => fderiv ℝ φ x a := fun a =>
    hφ.hasCompactSupport.fderiv_apply ℝ a
  have ds : ∀ a : Vec 2, tsupport (fun x => fderiv ℝ φ x a) ⊆ Q.toSet := fun a =>
    (tsupport_fderiv_apply_subset ℝ a).trans hφ.tsupport_subset
  have sym : ∀ x (a b : Vec 2), fderiv ℝ (fun y => fderiv ℝ φ y a) x b =
      fderiv ℝ (fun y => fderiv ℝ φ y b) x a := by
    intro x a b
    have h2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (((contDiff_infty.1 hφ.contDiff 2).fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero) x
    have s : IsSymmSndFDerivAt ℝ φ x :=
      (contDiff_infty.1 hφ.contDiff 2).contDiffAt.isSymmSndFDerivAt (by simp)
    rw [fderiv_clm_apply h2 (differentiableAt_const a),
      fderiv_clm_apply h2 (differentiableAt_const b)]
    simpa using s b a
  have w1 := v.hasWeakGradient 1 _ (d (Pi.single 0 1)) (dc _) (ds _)
  have w0 := v.hasWeakGradient 0 _ (d (Pi.single 1 1)) (dc _) (ds _)
  have e : ∫ x in Q.toSet, v.toFun x *
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single 0 1)) x (Pi.single 1 1) =
      ∫ x in Q.toSet, v.toFun x *
        fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single 1 1)) x (Pi.single 0 1) :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [sym x (Pi.single 0 1) (Pi.single 1 1)])
  rw [w1, w0] at e
  have mem : ∀ a : Vec 2, MemLp (fun x => fderiv ℝ φ x a) 2 (volume.restrict Q.toSet) := fun a =>
    ((d a).continuous.memLp_of_hasCompactSupport (dc a)).restrict _
  have i1 : Integrable (fun x => v.grad x 1 * fderiv ℝ φ x (Pi.single 0 1))
      (volume.restrict Q.toSet) := (v.gradMemL2 1).integrable_mul (mem _)
  have i0 : Integrable (fun x => v.grad x 0 * fderiv ℝ φ x (Pi.single 1 1))
      (volume.restrict Q.toSet) := (v.gradMemL2 0).integrable_mul (mem _)
  have r : ∫ x in Q.toSet, vecDot (F x) (grad φ x) =
      (∫ x in Q.toSet, v.grad x 1 * fderiv ℝ φ x (Pi.single 0 1)) -
        ∫ x in Q.toSet, v.grad x 0 * fderiv ℝ φ x (Pi.single 1 1) := by
    rw [← integral_sub i1 i0]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [hF, vecDot, grad, Fin.sum_univ_two, sub_eq_add_neg]
  rw [r, neg_injective e, sub_self]

end HDHC.Plane.P12
