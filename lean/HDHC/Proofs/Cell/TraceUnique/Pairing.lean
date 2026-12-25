module

public import HDHC.Proofs.Cell.TraceUnique.Faces
public import Homogenization.Sobolev.WeakDerivatives

/-!
# Two facts used for the uniqueness of traces

Used for the target `HDHC.TraceUnique.Stmt`. The weak gradient depends on the class of the function
only, and the boundary pairing of a trace with a field `φ e_i` that lives on one face.
-/

@[expose] public section

open MeasureTheory Set Homogenization
open scoped ContDiff

namespace HDHC.TraceBasic

variable {d : ℕ}

private theorem locallyIntegrableOn_of_memL2 {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) : LocallyIntegrableOn f U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable one_le_two)

/-- The weak gradient of `u ∈ H¹` depends on the class of `u` only. -/
theorem grad_ae_eq {U : Set (Vec d)} (hU : IsOpen U) (u v : H1Function U)
    (huv : u.toFun =ᵐ[volume.restrict U] v.toFun) :
    u.grad =ᵐ[volume.restrict U] v.grad := by
  have h : ∀ i, (fun x => u.grad x i) =ᵐ[volume.restrict U] fun x => v.grad x i := by
    intro i
    refine HasWeakPartialDerivOn.ae_eq hU (u := u.toFun) (i := i)
      (locallyIntegrableOn_of_memL2 (u.gradMemL2 i))
      (locallyIntegrableOn_of_memL2 (v.gradMemL2 i)) (u.hasWeakGradient i) ?_
    intro φ hφ hc hs
    rw [← v.hasWeakGradient i φ hφ hc hs]
    refine integral_congr_ae ?_
    filter_upwards [huv] with x hx
    rw [hx]
    rfl
  filter_upwards [ae_all_iff.2 h] with x hx
  exact funext hx

theorem contDiff_single (i : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun x => (Pi.single i (φ x) : Vec d) := by
  refine contDiff_pi.2 fun j => ?_
  by_cases h : j = i
  · subst h
    simpa using hφ
  · simpa [h] using contDiff_const

theorem vecDot_single (i : Fin d) (a : ℝ) (w : Vec d) : vecDot (Pi.single i a) w = a * w i := by
  refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_
  · simp [hj]
  · simp

/-- The boundary pairing of `g` with the field `φ e_i`, when `φ` lives on the face `(i, b)`. -/
theorem integral_trace_single {O : Box d} (hO : O.IsNondegenerate) (i : Fin d) (b : Bool)
    {g : Vec d → ℝ} (hg : MemLp g 2 O.surface) {φ : Vec d → ℝ} (hφ : Continuous φ)
    (h0 : ∀ (j : Fin d) (c : Bool), (j, c) ≠ (i, b) →
      ∀ᵐ x ∂O.faceMeasure j (faceVal O j c), φ x = 0) :
    ∫ x, g x * vecDot (Pi.single i (φ x)) (O.outerNormal x) ∂O.surface =
      (if b then 1 else -1) * ∫ x, g x * φ x ∂O.faceMeasure i (faceVal O i b) := by
  have hn : ∀ᵐ x ∂O.faceMeasure i (faceVal O i b), O.outerNormal x i = if b then 1 else -1 := by
    filter_upwards [O.ae_faceMeasure i (faceVal O i b)] with x hx
    have h := hx.1
    cases b
    · simp [Box.outerNormal, faceVal] at h ⊢
      simp [h, (hO i).ne]
    · simp [Box.outerNormal, faceVal] at h ⊢
      simp [h]
  have hm : Measurable fun x => O.outerNormal x i := by
    unfold Box.outerNormal
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
        measurable_const) measurable_const measurable_const)
  have hbd : ∀ x, ‖O.outerNormal x i‖ ≤ 1 := fun x => by
    unfold Box.outerNormal; split_ifs <;> simp
  have hint : Integrable (fun x => g x * (φ x * O.outerNormal x i)) O.surface := by
    have h1 := hg.integrable_mul (O.memLp_surface_of_continuousOn hO hφ.continuousOn 2)
    have h2 := h1.mul_bdd (c := 1) hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    simpa only [Pi.mul_apply, mul_assoc] using h2
  simp only [vecDot_single]
  have h := integral_surface_eq_face O univ i b
    (h := fun x => g x * (φ x * O.outerNormal x i)) (by rwa [Measure.restrict_univ])
    fun j c hjc => (h0 j c hjc).mono fun x hx => by simp [hx]
  simp only [Measure.restrict_univ] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hn] with x hx
  rw [hx]
  ring

end HDHC.TraceBasic
