module

public import HDHC.Statements.Cell.TraceUnique
public import HDHC.Proofs.Cell.TraceUnique.Faces
public import HDHC.Proofs.Cell.TraceUnique.Pairing

/-!
# `TraceUnique`: traces and normal traces are unique

Target `HDHC.TraceUnique.Stmt`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace HDHC

open TraceBasic

theorem TraceUnique.proof : TraceUnique.Stmt := by
  intro d O hO
  have hcongr : ∀ (u v : H1Function O.toSet) (g h : Vec d → ℝ), IsTrace O u g →
      u.toFun =ᵐ[volume.restrict O.toSet] v.toFun → g =ᵐ[O.surface] h → IsTrace O v h := by
    intro u v g h hg huv hgh
    have hgrad := grad_ae_eq O.isOpen_toSet u v huv
    refine ⟨hg.memL2.ae_eq hgh, fun Φ hΦ => ?_⟩
    have h1 : ∫ x in O.toSet, (v.toFun x * divergence Φ x + vecDot (v.grad x) (Φ x)) =
        ∫ x in O.toSet, (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [huv, hgrad] with x h1 h2
      rw [h1, h2]
    rw [h1, hg.green Φ hΦ]
    refine integral_congr_ae ?_
    filter_upwards [hgh] with x hx
    rw [hx]
  have htr : ∀ (u v : H1Function O.toSet) (g h : Vec d → ℝ), IsTrace O u g → IsTrace O v h →
      u.toFun =ᵐ[volume.restrict O.toSet] v.toFun → g =ᵐ[O.surface] h := by
    intro u v g h hg hh huv
    have hh' : IsTrace O u h := hcongr v u h h hh huv.symm (Filter.EventuallyEq.refl _ _)
    have hf : MemLp (g - h) 2 O.surface := hg.memL2.sub hh'.memL2
    have key : ∀ᵐ x ∂O.surface.restrict (∅ : Set (Vec d))ᶜ, (g - h) x = 0 := by
      refine (ae_surface_restrict_iff O _ _).2 fun i b => ?_
      refine ae_face_eq_zero hO i b isClosed_empty
        ((hf.mono_measure (faceMeasure_le_surface O i b)).restrict _) fun φ hφ _ h0 => ?_
      rw [compl_empty, Measure.restrict_univ]
      have h1 := hg.green _ (contDiff_single i hφ)
      have h2 := hh'.green _ (contDiff_single i hφ)
      rw [h1, integral_trace_single hO i b hg.memL2 hφ.continuous h0,
        integral_trace_single hO i b hh'.memL2 hφ.continuous h0] at h2
      have hφm : MemLp φ 2 (O.faceMeasure i (faceVal O i b)) :=
        (O.memLp_surface_of_continuousOn hO hφ.continuous.continuousOn 2).mono_measure
          (faceMeasure_le_surface O i b)
      have h3 : ∫ x, (g - h) x * φ x ∂O.faceMeasure i (faceVal O i b) =
          (∫ x, g x * φ x ∂O.faceMeasure i (faceVal O i b)) -
            ∫ x, h x * φ x ∂O.faceMeasure i (faceVal O i b) := by
        simp only [Pi.sub_apply, sub_mul]
        exact integral_sub
          ((hg.memL2.mono_measure (faceMeasure_le_surface O i b)).integrable_mul hφm)
          ((hh'.memL2.mono_measure (faceMeasure_le_surface O i b)).integrable_mul hφm)
      rw [h3, sub_eq_zero]
      cases b <;> simpa using h2
    rw [compl_empty, Measure.restrict_univ] at key
    filter_upwards [key] with x hx
    exact sub_eq_zero.1 hx
  have hoff : ∀ (Γ : Set (Vec d)) (i j : Vec d → Vec d) (b c : Vec d → ℝ),
      O.surface (closure Γ \ Γ) = 0 → IsNormalTraceOff O Γ i b → IsNormalTraceOff O Γ j c →
        i =ᵐ[volume.restrict O.toSet] j → b =ᵐ[O.surface.restrict Γᶜ] c := by
    intro Γ i j b c hΓ hb hc hij
    have hae : (Γᶜ : Set (Vec d)) =ᵐ[O.surface] ((closure Γ)ᶜ : Set (Vec d)) := by
      refine ae_eq_set_compl_compl.2 (ae_eq_set.2 ⟨?_, hΓ⟩)
      rw [sdiff_eq_empty.2 subset_closure, measure_empty]
    have hres := Measure.restrict_congr_set hae
    have hbm := hb.memL2
    have hcm := hc.memL2
    rw [hres] at hbm hcm ⊢
    have hf : MemLp (b - c) 2 (O.surface.restrict (closure Γ)ᶜ) := hbm.sub hcm
    have key : ∀ᵐ x ∂O.surface.restrict (closure Γ)ᶜ, (b - c) x = 0 := by
      refine (ae_surface_restrict_iff O _ _).2 fun k s => ?_
      refine ae_face_eq_zero hO k s isClosed_closure
        (hf.mono_measure (Measure.restrict_mono subset_rfl (faceMeasure_le_surface O k s)))
        fun φ hφ hφC h0 => ?_
      have hφ0 : ∀ x ∈ Γ, φ x = 0 := fun x hx => hφC x (subset_closure hx)
      have h1 := hb.green φ hφ hφ0
      have h2 := hc.green φ hφ hφ0
      rw [hres] at h1 h2
      have h12 : ∫ x in O.toSet, vecDot (i x) (fun l => (fderiv ℝ φ x) (Pi.single l 1)) =
          ∫ x in O.toSet, vecDot (j x) (fun l => (fderiv ℝ φ x) (Pi.single l 1)) := by
        refine integral_congr_ae ?_
        filter_upwards [hij] with x hx
        rw [hx]
      rw [h12, h2] at h1
      have hφm : MemLp φ 2 (O.surface.restrict (closure Γ)ᶜ) :=
        (O.memLp_surface_of_continuousOn hO hφ.continuous.continuousOn 2).restrict _
      have hint : Integrable (fun x => (b - c) x * φ x) (O.surface.restrict (closure Γ)ᶜ) :=
        hf.integrable_mul hφm
      rw [← integral_surface_eq_face O _ k s hint fun j' c' h' =>
        (h0 j' c' h').mono fun x hx => by simp [hx]]
      have h3 : ∫ x in (closure Γ)ᶜ, (b - c) x * φ x ∂O.surface =
          (∫ x in (closure Γ)ᶜ, b x * φ x ∂O.surface) -
            ∫ x in (closure Γ)ᶜ, c x * φ x ∂O.surface := by
        simp only [Pi.sub_apply, sub_mul]
        exact integral_sub (hbm.integrable_mul hφm) (hcm.integrable_mul hφm)
      rw [h3, h1, sub_self]
    filter_upwards [key] with x hx
    exact sub_eq_zero.1 hx
  refine ⟨htr, hcongr, fun i j b c hb hc hij => ?_, hoff⟩
  have h := hoff ∅ i j b c (by simp) (isNormalTraceOff_empty.2 hb) (isNormalTraceOff_empty.2 hc) hij
  rwa [compl_empty, Measure.restrict_univ] at h

end HDHC
