module

public import HDHC.Defs.Cell.SanityTrace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The faces of a box, and test functions that live on one face

Used for the targets `HDHC.TraceUnique.Stmt`, `HDHC.TraceSubBox.Stmt`. The surface measure is a sum
over the pairs `(i, b)` of a direction and a side. `exists_faceTest` gives a smooth function on
`ℝ^d` with prescribed values on one face, zero on the others and on a closed set. `ae_face_eq_zero`
is the fundamental lemma on one face.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace HDHC.TraceBasic

variable {d : ℕ}

/-- The coordinate `x i` on the face of `O` normal to `e_i`; `b = true` is the upper face. -/
def faceVal (O : Box d) (i : Fin d) (b : Bool) : ℝ := if b then O.hi i else O.lo i

/-- The coordinates other than the `i`-th one. -/
def faceProj (i : Fin d) (x : Vec d) : {j : Fin d // j ≠ i} → ℝ := fun j => x j.1

theorem faceProj_facePoint (i : Fin d) (t : ℝ) (y : {j : Fin d // j ≠ i} → ℝ) :
    faceProj i (facePoint i t y) = y := by
  funext j
  exact facePoint_ne i t y j.2

theorem contDiff_faceProj (i : Fin d) : ContDiff ℝ ∞ (faceProj i : Vec d → _) :=
  contDiff_pi.2 fun j => contDiff_apply ℝ ℝ j.1

theorem measurableEmbedding_facePoint (i : Fin d) (t : ℝ) :
    MeasurableEmbedding (facePoint i t) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := faceProj i) (measurable_facePoint i t)
    ?_ (contDiff_faceProj i).continuous.measurable (faceProj_facePoint i t)
  have h : range (facePoint i t) = {x : Vec d | x i = t} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact facePoint_self i t y
    · intro hx
      refine ⟨faceProj i x, funext fun j => ?_⟩
      by_cases h : j = i
      · subst h
        rw [facePoint_self]
        exact hx.symm
      · exact facePoint_ne i t _ h
  rw [h]
  exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const

/-! ## The surface measure as a sum over the faces -/

theorem surface_eq_sum (O : Box d) :
    O.surface = ∑ p : Fin d × Bool, O.faceMeasure p.1 (faceVal O p.1 p.2) := by
  rw [Box.surface, Fintype.sum_prod_type]
  simp [faceVal]

theorem surface_restrict_eq_sum (O : Box d) (S : Set (Vec d)) :
    O.surface.restrict S =
      ∑ p : Fin d × Bool, (O.faceMeasure p.1 (faceVal O p.1 p.2)).restrict S := by
  have h := map_sum (Measure.restrictₗ (m0 := inferInstance) S)
    (fun p : Fin d × Bool => O.faceMeasure p.1 (faceVal O p.1 p.2)) Finset.univ
  simpa only [Measure.restrictₗ_apply, ← surface_eq_sum] using h

theorem faceMeasure_le_surface (O : Box d) (i : Fin d) (b : Bool) :
    O.faceMeasure i (faceVal O i b) ≤ O.surface := by
  rw [surface_eq_sum]
  exact Finset.single_le_sum (f := fun p : Fin d × Bool => O.faceMeasure p.1 (faceVal O p.1 p.2))
    (fun _ _ => Measure.zero_le _) (Finset.mem_univ (i, b))

theorem ae_surface_restrict_iff (O : Box d) (S : Set (Vec d)) (P : Vec d → Prop) :
    (∀ᵐ x ∂O.surface.restrict S, P x) ↔
      ∀ (i : Fin d) (b : Bool), ∀ᵐ x ∂(O.faceMeasure i (faceVal O i b)).restrict S, P x := by
  rw [surface_restrict_eq_sum, ae_finsetSum_measure_iff]
  simp

theorem ae_surface_iff (O : Box d) (P : Vec d → Prop) :
    (∀ᵐ x ∂O.surface, P x) ↔
      ∀ (i : Fin d) (b : Bool), ∀ᵐ x ∂O.faceMeasure i (faceVal O i b), P x := by
  simpa only [Measure.restrict_univ] using ae_surface_restrict_iff O univ P

/-- A function that vanishes on all faces but `(i, b)` integrates over that face only. -/
theorem integral_surface_eq_face (O : Box d) (S : Set (Vec d)) (i : Fin d) (b : Bool)
    {h : Vec d → ℝ} (hh : Integrable h (O.surface.restrict S))
    (h0 : ∀ (j : Fin d) (c : Bool), (j, c) ≠ (i, b) →
      ∀ᵐ x ∂O.faceMeasure j (faceVal O j c), h x = 0) :
    ∫ x in S, h x ∂O.surface = ∫ x in S, h x ∂O.faceMeasure i (faceVal O i b) := by
  rw [surface_restrict_eq_sum] at hh ⊢
  rw [integral_finsetSum_measure fun p _ => hh.mono_measure
    (Finset.single_le_sum (f := fun p : Fin d × Bool =>
      (O.faceMeasure p.1 (faceVal O p.1 p.2)).restrict S)
      (fun _ _ => Measure.zero_le _) (Finset.mem_univ p))]
  refine Finset.sum_eq_single_of_mem (i, b) (Finset.mem_univ _) fun p _ hp => ?_
  exact integral_eq_zero_of_ae (ae_restrict_of_ae (h0 p.1 p.2 hp))

/-! ## Test functions on one face -/

/-- A smooth function on `ℝ^d` that equals `ψ` on the plane of the face `(i, b)`, vanishes on the
closed set `C` and vanishes on the other faces. Here `ψ` is supported in the base of the face, away
from the points of `C`. -/
theorem exists_faceTest {O : Box d} (hO : O.IsNondegenerate) (i : Fin d) (b : Bool)
    {C : Set (Vec d)} (hC : IsClosed C) {ψ : ({j : Fin d // j ≠ i} → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ O.faceBase i ∩ facePoint i (faceVal O i b) ⁻¹' Cᶜ) :
    ∃ φ : Vec d → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ∈ C, φ x = 0) ∧
      (∀ y, φ (facePoint i (faceVal O i b) y) = ψ y) ∧
      ∀ (j : Fin d) (c : Bool), (j, c) ≠ (i, b) →
        ∀ᵐ x ∂O.faceMeasure j (faceVal O j c), φ x = 0 := by
  set t := faceVal O i b with ht
  have hK : IsCompact (facePoint i t '' tsupport ψ) :=
    hψc.isCompact.image ((continuous_facePoint i).comp (Continuous.prodMk_right t))
  have hKC : facePoint i t '' tsupport ψ ⊆ Cᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hψs hy).2
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hC.isOpen_compl hKC
  have hl : 0 < O.hi i - O.lo i := sub_pos.2 (hO i)
  set r := min δ (O.hi i - O.lo i) with hr
  have hr0 : 0 < r := lt_min hδ hl
  let χ : ContDiffBump t := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχ0 : ∀ s : ℝ, r / 2 ≤ |s - t| → χ s = 0 := fun s hs =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq])
  refine ⟨fun x => χ (x i) * ψ (faceProj i x), ?_, ?_, ?_, ?_⟩
  · exact (χ.contDiff.comp (contDiff_apply ℝ ℝ i)).mul (hψ.comp (contDiff_faceProj i))
  · intro x hx
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have h3 : |x i - t| < r / 2 := by
      by_contra h
      exact h1 (hχ0 _ (not_lt.1 h))
    refine hsub ?_ hx
    rw [Metric.mem_thickening_iff]
    refine ⟨facePoint i t (faceProj i x), ⟨_, subset_tsupport _ h2, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro j
    by_cases h : j = i
    · subst h
      rw [facePoint_self, Real.dist_eq]
      exact h3.trans_le (by linarith [min_le_left δ (O.hi j - O.lo j)])
    · rw [facePoint_ne i t _ h]
      simpa [faceProj] using hδ
  · intro y
    have h1 : χ t = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      change 0 ≤ r / 4
      linarith))
    simp [facePoint_self, faceProj_facePoint, h1]
  · intro j c hjc
    filter_upwards [O.ae_faceMeasure j (faceVal O j c)] with x hx
    by_cases h : j = i
    · subst h
      have hcb : c ≠ b := fun h => hjc (by rw [h])
      have hd : |x j - t| = O.hi j - O.lo j := by
        rw [hx.1, ht]
        cases c <;> cases b <;> simp_all [faceVal, abs_of_pos, abs_sub_comm (O.lo j)]
      have h2 : r / 2 ≤ |x j - t| := by
        rw [hd]
        linarith [min_le_right δ (O.hi j - O.lo j)]
      simp [hχ0 _ h2]
    · have h2 : ψ (faceProj i x) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have h3 : x j ∈ Ioo (O.lo j) (O.hi j) := (hψs hmem).1 ⟨j, h⟩ trivial
        rw [hx.1] at h3
        cases c <;> simp [faceVal] at h3
      simp [h2]

/-- **The fundamental lemma on one face.** If `f ∈ L²` of the part of the face `(i, b)` off the
closed set `C` is orthogonal to all smooth functions that vanish on `C` and on the other faces,
then `f = 0` there. -/
theorem ae_face_eq_zero {O : Box d} (hO : O.IsNondegenerate) (i : Fin d) (b : Bool)
    {C : Set (Vec d)} (hC : IsClosed C) {f : Vec d → ℝ}
    (hf : MemLp f 2 ((O.faceMeasure i (faceVal O i b)).restrict Cᶜ))
    (h : ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → (∀ x ∈ C, φ x = 0) →
      (∀ (j : Fin d) (c : Bool), (j, c) ≠ (i, b) →
        ∀ᵐ x ∂O.faceMeasure j (faceVal O j c), φ x = 0) →
      ∫ x in Cᶜ, f x * φ x ∂O.faceMeasure i (faceVal O i b) = 0) :
    ∀ᵐ x ∂(O.faceMeasure i (faceVal O i b)).restrict Cᶜ, f x = 0 := by
  set t := faceVal O i b with ht
  set F := facePoint i t with hF
  have hFm : MeasurableEmbedding F := measurableEmbedding_facePoint i t
  set W := O.faceBase i ∩ F ⁻¹' Cᶜ with hW
  have hFc : Continuous F := (continuous_facePoint i).comp (Continuous.prodMk_right t)
  have hbo : IsOpen (O.faceBase i) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hWo : IsOpen W := hbo.inter (hC.isOpen_compl.preimage hFc)
  have hmap : (O.faceMeasure i t).restrict Cᶜ = (volume.restrict W).map F := by
    rw [Box.faceMeasure, hFm.restrict_map, Measure.restrict_restrict
      (hFm.measurable hC.measurableSet.compl), inter_comm]
  have hfW : MemLp (f ∘ F) 2 (volume.restrict W) := by
    rw [hmap] at hf
    exact hFm.memLp_map_measure_iff.1 hf
  have hfin : IsFiniteMeasure ((volume : Measure ({j : Fin d // j ≠ i} → ℝ)).restrict W) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    refine (measure_mono inter_subset_left).trans_lt ?_
    rw [Box.faceBase, Real.volume_pi_Ioo]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hloc : LocallyIntegrableOn (f ∘ F) W volume :=
    IntegrableOn.locallyIntegrableOn (hfW.integrable one_le_two)
  have key := hWo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψc hψs => by
    obtain ⟨φ, hφ, hφC, hφF, hφ0⟩ := exists_faceTest hO i b hC hψ hψc hψs
    have h1 := h φ hφ hφC hφ0
    rw [hmap, hFm.integral_map] at h1
    have h2 : ∫ y in W, f (F y) * ψ y = ∫ y, ψ y • (f ∘ F) y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · simp [mul_comm]
      · intro y hy
        have : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hψs hm)
        simp [this]
    rw [← h2, ← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hF, ht]
    rw [hφF]
  rw [hmap, hFm.ae_map_iff, ae_restrict_iff' hWo.measurableSet]
  exact key

end HDHC.TraceBasic
