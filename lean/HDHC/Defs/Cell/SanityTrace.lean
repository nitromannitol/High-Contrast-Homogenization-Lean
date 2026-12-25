module

public import HDHC.Defs.Cell.Boundary
public import HDHC.Defs.SanityUnit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Checks of the trace definitions

* `integral_partialDeriv`: Green's formula on a box in one direction.
* `isTrace_of_continuousOn`: the trace of a function of `H¹` that is continuous on the closed box
  and differentiable inside is its restriction to the boundary.
* `Box.faceMeasure_univ`: the area of a face.

Used without a statement.
-/

@[expose] public section

open MeasureTheory Set

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Geometry -/

theorem Box.toSet_eq_pi (O : Box d) :
    O.toSet = Set.univ.pi fun i => Set.Ioo (O.lo i) (O.hi i) := by
  ext x; simp [Box.toSet]

theorem Box.closedSet_eq_Icc (O : Box d) : O.closedSet = Set.Icc O.lo O.hi := by
  ext x; simp [Box.closedSet, Set.mem_Icc, Pi.le_def, forall_and]

theorem Box.measurableSet_toSet (O : Box d) : MeasurableSet O.toSet := by
  rw [O.toSet_eq_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem Box.isOpen_toSet (O : Box d) : IsOpen O.toSet := by
  rw [O.toSet_eq_pi]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem Box.isCompact_closedSet (O : Box d) : IsCompact O.closedSet := by
  rw [O.closedSet_eq_Icc]; exact isCompact_Icc

theorem Box.toSet_subset_closedSet (O : Box d) : O.toSet ⊆ O.closedSet :=
  fun _ h i => ⟨(h i).1.le, (h i).2.le⟩

theorem Box.volume_ne_top (O : Box d) : volume O.toSet ≠ ⊤ :=
  ((measure_mono O.toSet_subset_closedSet).trans_lt O.isCompact_closedSet.measure_lt_top).ne

theorem facePoint_self (i : Fin d) (t : ℝ) (y : {j : Fin d // j ≠ i} → ℝ) :
    facePoint i t y i = t := by simp [facePoint]

theorem facePoint_ne (i : Fin d) (t : ℝ) (y : {j : Fin d // j ≠ i} → ℝ) {j : Fin d}
    (h : j ≠ i) : facePoint i t y j = y ⟨j, h⟩ := by simp [facePoint, h]

theorem continuous_facePoint (i : Fin d) :
    Continuous fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) => facePoint i p.1 p.2 := by
  refine continuous_pi fun j => ?_
  by_cases h : j = i
  · simpa [facePoint, h] using continuous_fst
  · have h1 : Continuous fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) => p.2 ⟨j, h⟩ :=
      (continuous_apply (⟨j, h⟩ : {j : Fin d // j ≠ i})).comp continuous_snd
    simpa [facePoint, h] using h1

theorem measurable_facePoint (i : Fin d) (t : ℝ) : Measurable (facePoint i t) :=
  ((continuous_facePoint i).comp (Continuous.prodMk_right t)).measurable

theorem Box.measurableSet_faceBase (O : Box d) (i : Fin d) : MeasurableSet (O.faceBase i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem facePoint_mem_toSet {O : Box d} {i : Fin d} {t : ℝ} {y : {j : Fin d // j ≠ i} → ℝ} :
    facePoint i t y ∈ O.toSet ↔ t ∈ Ioo (O.lo i) (O.hi i) ∧ y ∈ O.faceBase i := by
  constructor
  · intro h
    refine ⟨by simpa [facePoint_self] using h i, fun j _ => ?_⟩
    simpa [facePoint_ne i t y j.2] using h j
  · rintro ⟨h1, h2⟩ j
    by_cases h : j = i
    · subst h; simpa [facePoint_self] using h1
    · simpa [facePoint_ne i t y h] using h2 ⟨j, h⟩ trivial

theorem facePoint_mem_closedSet {O : Box d} {i : Fin d} {t : ℝ}
    {y : {j : Fin d // j ≠ i} → ℝ} (ht : t ∈ Icc (O.lo i) (O.hi i)) (hy : y ∈ O.faceBase i) :
    facePoint i t y ∈ O.closedSet := by
  intro j
  by_cases h : j = i
  · subst h; simpa [facePoint_self] using ht
  · have := hy ⟨j, h⟩ trivial
    simpa [facePoint_ne i t y h] using ⟨this.1.le, this.2.le⟩

/-- The splitting of `ℝ^d` into the `i`-th coordinate and the others preserves the volume. -/
theorem measurePreserving_facePoint (i : Fin d) :
    MeasurePreserving (fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) => facePoint i p.1 p.2)
      (volume.prod volume) volume := by
  have h1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) fun j => j = i).symm
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique {j : Fin d // j = i} ℝ).symm volume
      (@volume _ (@MeasureSpace.pi _ (Subtype.fintype fun j => j = i) _ fun _ => _)) := by
    convert (volume_preserving_funUnique {j : Fin d // j = i} ℝ).symm
  have h3 := h1.comp (h2.prod (MeasurePreserving.id
    (volume : Measure ({j : Fin d // ¬ j = i} → ℝ))))
  convert h3 using 1
  funext p j
  by_cases h : j = i <;>
    simp [facePoint, h, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
      MeasurableEquiv.funUnique]

/-! ## Green's formula -/

theorem Box.isFiniteMeasure_faceMeasure (O : Box d) (i : Fin d) (t : ℝ) :
    IsFiniteMeasure (O.faceMeasure i t) := by
  have : IsFiniteMeasure ((volume : Measure ({j : Fin d // j ≠ i} → ℝ)).restrict
      (O.faceBase i)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Box.faceBase, Real.volume_pi_Ioo]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  exact Measure.isFiniteMeasure_map _ _

/-- The area of a face is the product of the other sides of the box. -/
theorem Box.faceMeasure_univ (O : Box d) (i : Fin d) (t : ℝ) :
    O.faceMeasure i t Set.univ = ∏ j : {j : Fin d // j ≠ i}, ENNReal.ofReal (O.hi j - O.lo j) := by
  rw [Box.faceMeasure, Measure.map_apply (measurable_facePoint i t) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Box.faceBase, Real.volume_pi_Ioo]

instance Box.isFiniteMeasure_surface (O : Box d) : IsFiniteMeasure O.surface := by
  have := O.isFiniteMeasure_faceMeasure
  unfold Box.surface
  infer_instance

theorem Box.ae_faceMeasure (O : Box d) (i : Fin d) (t : ℝ) :
    ∀ᵐ x ∂O.faceMeasure i t, x i = t ∧ ∀ j ≠ i, O.lo j < x j ∧ x j < O.hi j := by
  have hms : MeasurableSet {x : Vec d | x i = t ∧ ∀ j ≠ i, O.lo j < x j ∧ x j < O.hi j} := by
    measurability
  rw [Box.faceMeasure, ae_map_iff (measurable_facePoint i t).aemeasurable hms]
  filter_upwards [ae_restrict_mem (O.measurableSet_faceBase i)] with y hy
  refine ⟨facePoint_self i t y, fun j hj => ?_⟩
  rw [facePoint_ne i t y hj]
  exact hy ⟨j, hj⟩ trivial

/-- The surface measure is carried by the boundary. -/
theorem Box.ae_surface_mem_boundary {O : Box d} (hO : O.IsNondegenerate) :
    ∀ᵐ x ∂O.surface, x ∈ O.boundary := by
  rw [Box.surface, ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [O.ae_faceMeasure i (O.hi i)] with x hx
    refine ⟨fun j => ?_, fun h => (h i).2.ne hx.1⟩
    by_cases h : j = i
    · subst h; exact ⟨hx.1 ▸ (hO j).le, hx.1.le⟩
    · exact ⟨(hx.2 j h).1.le, (hx.2 j h).2.le⟩
  · filter_upwards [O.ae_faceMeasure i (O.lo i)] with x hx
    refine ⟨fun j => ?_, fun h => (h i).1.ne' hx.1⟩
    by_cases h : j = i
    · subst h; exact ⟨hx.1.ge, hx.1 ▸ (hO j).le⟩
    · exact ⟨(hx.2 j h).1.le, (hx.2 j h).2.le⟩

/-- A function continuous on the closed box is in every `L^p` of the boundary. -/
theorem Box.memLp_surface_of_continuousOn {O : Box d} (hO : O.IsNondegenerate)
    {f : Vec d → ℝ} (hf : ContinuousOn f O.closedSet) (p : ENNReal) : MemLp f p O.surface := by
  have hm : O.surface.restrict O.closedSet = O.surface :=
    Measure.restrict_eq_self_of_ae_mem ((O.ae_surface_mem_boundary hO).mono fun _ h => h.1)
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ?_ C ((O.ae_surface_mem_boundary hO).mono fun x hx => hC x hx.1)
  rw [← hm]
  exact hf.aestronglyMeasurable O.isCompact_closedSet.measurableSet

/-- Green's formula in one direction: `∫_O ∂_i F` is the difference of the integrals of `F` over the
two faces normal to `e_i`. -/
theorem integral_partialDeriv {O : Box d} (hO : O.IsNondegenerate) (i : Fin d) {F : Vec d → ℝ}
    (hc : ContinuousOn F O.closedSet) (hd : ∀ x ∈ O.toSet, DifferentiableAt ℝ F x)
    (hi : IntegrableOn (fun x => (fderiv ℝ F x) (Pi.single i 1)) O.toSet) :
    ∫ x in O.toSet, (fderiv ℝ F x) (Pi.single i 1) =
      ∫ x, F x ∂O.faceMeasure i (O.hi i) - ∫ x, F x ∂O.faceMeasure i (O.lo i) := by
  have hmp := measurePreserving_facePoint i
  have hpre : (fun p : ℝ × ({j : Fin d // j ≠ i} → ℝ) => facePoint i p.1 p.2) ⁻¹' O.toSet =
      Ioo (O.lo i) (O.hi i) ×ˢ O.faceBase i := by
    ext p; exact facePoint_mem_toSet
  have hmp' := hmp.restrict_preimage O.measurableSet_toSet
  rw [hpre, ← Measure.prod_restrict] at hmp'
  have hi' := hmp'.integrable_comp_of_integrable hi
  have h1 : ∫ x in O.toSet, (fderiv ℝ F x) (Pi.single i 1) =
      ∫ y in O.faceBase i, ∫ t in Ioo (O.lo i) (O.hi i),
        (fderiv ℝ F (facePoint i t y)) (Pi.single i 1) := by
    rw [← hmp'.map_eq, integral_map hmp'.measurable.aemeasurable
      (hmp'.map_eq ▸ hi.aestronglyMeasurable)]
    exact integral_prod_symm _ hi'
  have h2 : ∀ᵐ y ∂(volume : Measure ({j : Fin d // j ≠ i} → ℝ)).restrict (O.faceBase i),
      ∫ t in Ioo (O.lo i) (O.hi i), (fderiv ℝ F (facePoint i t y)) (Pi.single i 1) =
        F (facePoint i (O.hi i) y) - F (facePoint i (O.lo i) y) := by
    filter_upwards [hi'.prod_left_ae, ae_restrict_mem (O.measurableSet_faceBase i)] with y hy hyO
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hO i).le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hO i).le
      (f := fun t => F (facePoint i t y)) ?_ ?_ ?_
    · refine hc.comp ((continuous_facePoint i).comp (Continuous.prodMk_left y)).continuousOn ?_
      exact fun t ht => facePoint_mem_closedSet ht hyO
    · intro t ht
      have hx := hd _ (facePoint_mem_toSet.2 ⟨ht, hyO⟩)
      refine hx.hasFDerivAt.comp_hasDerivAt t ?_
      rw [hasDerivAt_pi]
      intro j
      by_cases h : j = i
      · subst h
        simpa [facePoint] using hasDerivAt_id' t
      · simpa [facePoint, h] using hasDerivAt_const t (y ⟨j, h⟩)
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hO i).le]
      exact hy
  have h3 : ∀ t ∈ Icc (O.lo i) (O.hi i), Integrable F (O.faceMeasure i t) := by
    intro t ht
    have := O.isFiniteMeasure_faceMeasure i t
    have hae : ∀ᵐ x ∂O.faceMeasure i t, x ∈ O.closedSet := by
      filter_upwards [O.ae_faceMeasure i t] with x hx j
      by_cases h : j = i
      · subst h; rw [hx.1]; exact ht
      · exact ⟨(hx.2 j h).1.le, (hx.2 j h).2.le⟩
    obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hc
    refine Integrable.of_bound ?_ C (hae.mono hC)
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hc.aestronglyMeasurable O.isCompact_closedSet.measurableSet
  have hhi := h3 _ (right_mem_Icc.2 (hO i).le)
  have hlo := h3 _ (left_mem_Icc.2 (hO i).le)
  have hm := fun t => (measurable_facePoint i t).aemeasurable
    (μ := (volume : Measure ({j : Fin d // j ≠ i} → ℝ)).restrict (O.faceBase i))
  have h4 := integral_sub (hhi.comp_aemeasurable (hm _)) (hlo.comp_aemeasurable (hm _))
  simp only [Function.comp_apply] at h4
  rw [h1, integral_congr_ae h2, h4]
  unfold Box.faceMeasure at hhi hlo ⊢
  rw [integral_map (hm _) hhi.aestronglyMeasurable, integral_map (hm _) hlo.aestronglyMeasurable]

/-- A boundary integral against the normal, face by face. -/
theorem Box.integral_surface_normal {O : Box d} (hO : O.IsNondegenerate) {G : Vec d → Vec d}
    (hG : ∀ i, ContinuousOn (fun x => G x i) O.closedSet) :
    ∫ x, vecDot (G x) (O.outerNormal x) ∂O.surface =
      ∑ i, (∫ x, G x i ∂O.faceMeasure i (O.hi i) - ∫ x, G x i ∂O.faceMeasure i (O.lo i)) := by
  have hn : ∀ i, Measurable fun x => O.outerNormal x i := fun i => by
    unfold Box.outerNormal
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
        measurable_const) measurable_const measurable_const)
  have hb : ∀ i x, ‖O.outerNormal x i‖ ≤ 1 := fun i x => by
    unfold Box.outerNormal; split_ifs <;> simp
  have hint : Integrable (fun x => vecDot (G x) (O.outerNormal x)) O.surface := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact (memLp_one_iff_integrable.1 (O.memLp_surface_of_continuousOn hO (hG i) 1)).mul_bdd
      (c := 1) (hn i).aestronglyMeasurable (Filter.Eventually.of_forall (hb i))
  have hle : ∀ i, O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i) ≤ O.surface := fun i =>
    Finset.single_le_sum (f := fun i => O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i))
      (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
  have hint' := fun i => hint.mono_measure (hle i)
  have e : O.surface = ∑ i, (O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i)) := rfl
  conv_lhs => rw [e]
  rw [integral_finsetSum_measure fun i _ => hint' i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (hint' i).left_of_add_measure (hint' i).right_of_add_measure,
    sub_eq_add_neg, ← integral_neg]
  have key : ∀ (x : Vec d), (∀ j ≠ i, O.lo j < x j ∧ x j < O.hi j) →
      vecDot (G x) (O.outerNormal x) = G x i * O.outerNormal x i := by
    intro x hx
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_
    simp [Box.outerNormal, (hx j hj).1.ne', (hx j hj).2.ne]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [O.ae_faceMeasure i (O.hi i)] with x hx
    rw [key x hx.2]; simp [Box.outerNormal, hx.1]
  · refine integral_congr_ae ?_
    filter_upwards [O.ae_faceMeasure i (O.lo i)] with x hx
    rw [key x hx.2]; simp [Box.outerNormal, hx.1, (hO i).ne]

/-! ## The trace of a function that is smooth up to the boundary -/

/-- **Test of the definition of the trace.** If `u ∈ H¹(O)` is continuous on the closed box and
differentiable inside, with its derivative as weak gradient, then the restriction of `u` to the
boundary is the trace of `u`. -/
theorem isTrace_of_continuousOn {O : Box d} (hO : O.IsNondegenerate) (u : H1Function O.toSet)
    (hc : ContinuousOn u.toFun O.closedSet)
    (hd : ∀ x ∈ O.toSet, DifferentiableAt ℝ u.toFun x)
    (hg : ∀ x ∈ O.toSet, ∀ i, u.grad x i = (fderiv ℝ u.toFun x) (Pi.single i 1)) :
    IsTrace O u u.toFun := by
  refine ⟨O.memLp_surface_of_continuousOn hO hc 2, fun Φ hΦ => ?_⟩
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict O.toSet) :=
    ⟨by simpa using O.volume_ne_top.lt_top⟩
  have hΦi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun x => Φ x i := fun i => contDiff_pi.1 hΦ i
  have hΦd : ∀ i, Differentiable ℝ fun x => Φ x i := fun i => (hΦi i).differentiable (by simp)
  have hmem : ∀ f : Vec d → ℝ, Continuous f → MemLp f 2 (volume.restrict O.toSet) := by
    intro f hf
    obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
    exact hC x (O.toSet_subset_closedSet hx)
  have hderiv : ∀ i, ∀ x ∈ O.toSet, (fderiv ℝ (fun y => u.toFun y * Φ y i) x) (Pi.single i 1) =
      u.toFun x * (fderiv ℝ (fun y => Φ y i) x) (Pi.single i 1) + u.grad x i * Φ x i := by
    intro i x hx
    rw [fderiv_fun_mul (hd x hx) (hΦd i x), hg x hx i]
    simp [mul_comm]
  have hint1 : ∀ i, IntegrableOn (fun x =>
      u.toFun x * (fderiv ℝ (fun y => Φ y i) x) (Pi.single i 1)) O.toSet := fun i =>
    u.memL2.integrable_mul (hmem _ (((hΦi i).continuous_fderiv (by simp)).clm_apply
      continuous_const))
  have hint2 : ∀ i, IntegrableOn (fun x => u.grad x i * Φ x i) O.toSet := fun i =>
    (u.gradMemL2 i).integrable_mul (hmem _ (hΦi i).continuous)
  have hdiv : ∀ x, divergence Φ x = ∑ i, (fderiv ℝ (fun y => Φ y i) x) (Pi.single i 1) := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hasFDerivAt_pi'.1 ((hΦ.differentiable (by simp)) x).hasFDerivAt i
    rw [h.fderiv]
    rfl
  have hG : ∀ i, ContinuousOn (fun x => (u.toFun x • Φ x) i) O.closedSet := fun i =>
    hc.mul (hΦi i).continuous.continuousOn
  have hsurf : (fun x => u.toFun x * vecDot (Φ x) (O.outerNormal x)) =
      fun x => vecDot (u.toFun x • Φ x) (O.outerNormal x) := by
    funext x
    simp only [vecDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsurf, O.integral_surface_normal hO hG]
  have hvol : ∀ x, u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x) =
      ∑ i, (u.toFun x * (fderiv ℝ (fun y => Φ y i) x) (Pi.single i 1) +
        u.grad x i * Φ x i) := by
    intro x
    rw [hdiv, Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  simp only [hvol]
  have hsum := integral_finsetSum Finset.univ fun i _ => (hint1 i).add (hint2 i)
  simp only [Pi.add_apply] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcongr : EqOn (fun x => (fderiv ℝ (fun y => u.toFun y * Φ y i) x) (Pi.single i 1))
      (fun x => u.toFun x * (fderiv ℝ (fun y => Φ y i) x) (Pi.single i 1) +
        u.grad x i * Φ x i) O.toSet := hderiv i
  rw [← setIntegral_congr_fun O.measurableSet_toSet hcongr]
  exact integral_partialDeriv hO i (hG i) (fun x hx => (hd x hx).mul (hΦd i x))
    (((hint1 i).add (hint2 i)).congr_fun hcongr.symm O.measurableSet_toSet)

end

end HDHC
