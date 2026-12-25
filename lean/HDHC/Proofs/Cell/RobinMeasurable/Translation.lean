module

public import HDHC.Bridge.Basic
public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cell.SanityTrace
public import Homogenization.Sobolev.H1.Translation
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Translation of boxes, traces and forward extensions

Helper for `HDHC.RobinMeasurable.Stmt` (the same rule in every translated cell). If `u` is the
forward extension on `O` for `𝐚`, then `u(· - v)` is the one on `O + v` for `𝐚(· - v)`. Other
packets may use these.
-/

public section

open MeasureTheory

namespace HDHC.C3

variable {d : ℕ}

/-- The box `O + v`. -/
@[expose] def shiftBox (O : Box d) (v : Vec d) : Box d := ⟨O.lo + v, O.hi + v⟩

theorem mem_shiftBox_toSet {O : Box d} {v y : Vec d} :
    y ∈ (shiftBox O v).toSet ↔ y - v ∈ O.toSet := by
  refine forall_congr' fun i => ?_
  simp only [shiftBox, Pi.add_apply, Pi.sub_apply]
  exact and_congr lt_sub_iff_add_lt.symm sub_lt_iff_lt_add.symm

theorem shiftBox_neg (O : Box d) (v : Vec d) : shiftBox (shiftBox O v) (-v) = O := by
  ext i <;> simp [shiftBox]

theorem isNondegenerate_shiftBox {O : Box d} (hO : O.IsNondegenerate) (v : Vec d) :
    (shiftBox O v).IsNondegenerate := fun i => by
  simpa [shiftBox] using hO i

private theorem translateSet_toSet (O : Box d) (v : Vec d) :
    Homogenization.translateSet v O.toSet = (shiftBox O v).toSet := by
  ext y
  rw [Homogenization.mem_translateSet_iff_sub_mem, mem_shiftBox_toSet]

/-- The function `u(· - v)` on the box `O + v`. -/
theorem exists_shift_h1 {O : Box d} (u : H1Function O.toSet) (v : Vec d) :
    ∃ w : H1Function (shiftBox O v).toSet,
      (∀ y, w.toFun y = u.toFun (y - v)) ∧ ∀ y, w.grad y = u.grad (y - v) := by
  have h : ∃ w : H1Function (Homogenization.translateSet v O.toSet),
      (∀ y, w.toFun y = u.toFun (y - v)) ∧ ∀ y, w.grad y = u.grad (y - v) :=
    ⟨H1Function.ofLib (u.toLib.translate v), fun _ => by rfl, fun _ => by rfl⟩
  rwa [translateSet_toSet] at h

/-! ## The measures -/

theorem measurePreserving_shift (O : Box d) (v : Vec d) :
    MeasurePreserving (fun y : Vec d => y - v) (volume.restrict (shiftBox O v).toSet)
      (volume.restrict O.toSet) := by
  have h := (measurePreserving_sub_right (volume : Measure (Vec d)) v).restrict_preimage
    O.measurableSet_toSet
  have he : (fun y : Vec d => y - v) ⁻¹' O.toSet = (shiftBox O v).toSet := by
    ext y
    exact mem_shiftBox_toSet.symm
  rwa [he] at h

theorem setIntegral_shiftBox (O : Box d) (v : Vec d) (F : Vec d → ℝ) :
    ∫ y in (shiftBox O v).toSet, F y = ∫ x in O.toSet, F (x + v) := by
  have h := (measurePreserving_shift O v).integral_comp
    (MeasurableEquiv.subRight v).measurableEmbedding fun x => F (x + v)
  simpa using h

private theorem faceMeasure_shiftBox (O : Box d) (v : Vec d) (i : Fin d) (t : ℝ) :
    (shiftBox O v).faceMeasure i (t + v i) = (O.faceMeasure i t).map fun x => x + v := by
  set v' : {j : Fin d // j ≠ i} → ℝ := fun j => v j with hv'
  have hbase : (fun y => y + v') ⁻¹' (shiftBox O v).faceBase i = O.faceBase i := by
    ext y
    simp only [Box.faceBase, Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    simp only [shiftBox, Pi.add_apply, hv', Set.mem_Ioo, add_lt_add_iff_right]
  have h := ((measurePreserving_add_right (volume : Measure ({j : Fin d // j ≠ i} → ℝ))
    v').restrict_preimage ((shiftBox O v).measurableSet_faceBase i)).map_eq
  rw [hbase] at h
  have hcomp : facePoint i (t + v i) ∘ (fun y => y + v') =
      (fun x => x + v) ∘ facePoint i t := by
    funext y j
    by_cases hj : j = i
    · subst hj
      simp [facePoint]
    · simp [facePoint, hj, hv']
  rw [Box.faceMeasure, Box.faceMeasure, ← h,
    Measure.map_map (measurable_facePoint i _) (measurable_add_const v'), hcomp,
    Measure.map_map (measurable_add_const v) (measurable_facePoint i t)]

theorem surface_shiftBox (O : Box d) (v : Vec d) :
    (shiftBox O v).surface = O.surface.map (MeasurableEquiv.addRight v) := by
  have h1 : ∀ i, (shiftBox O v).faceMeasure i ((shiftBox O v).hi i) =
      (O.faceMeasure i (O.hi i)).map (MeasurableEquiv.addRight v) := fun i =>
    faceMeasure_shiftBox O v i (O.hi i)
  have h2 : ∀ i, (shiftBox O v).faceMeasure i ((shiftBox O v).lo i) =
      (O.faceMeasure i (O.lo i)).map (MeasurableEquiv.addRight v) := fun i =>
    faceMeasure_shiftBox O v i (O.lo i)
  refine Measure.ext fun s hs => ?_
  rw [MeasurableEquiv.map_apply, Box.surface, Box.surface]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.add_apply, h1, h2,
    MeasurableEquiv.map_apply]

theorem restrict_surface_shiftBox (O : Box d) (v : Vec d) (s : Set (Vec d)) :
    (shiftBox O v).surface.restrict ((fun y => y - v) ⁻¹' s) =
      (O.surface.restrict s).map (MeasurableEquiv.addRight v) := by
  rw [surface_shiftBox, MeasurableEquiv.restrict_map]
  have he : MeasurableEquiv.addRight v ⁻¹' ((fun y => y - v) ⁻¹' s) = s := by
    ext x
    simp
  rw [he]

theorem memLp_shift_surface {O : Box d} {g : Vec d → ℝ} (hg : MemLp g 2 O.surface) (v : Vec d) :
    MemLp (fun y => g (y - v)) 2 (shiftBox O v).surface := by
  rw [surface_shiftBox, MeasurableEquiv.memLp_map_measure_iff]
  have he : (fun y => g (y - v)) ∘ MeasurableEquiv.addRight v = g := by
    funext x
    simp
  rwa [he]

/-! ## Traces and forward extensions -/

private theorem outerNormal_shiftBox (O : Box d) (v x : Vec d) :
    (shiftBox O v).outerNormal (x + v) = O.outerNormal x := by
  funext i
  simp [Box.outerNormal, shiftBox]

theorem isTrace_shift {O : Box d} {v : Vec d} {u : H1Function O.toSet} {g : Vec d → ℝ}
    (h : IsTrace O u g) {w : H1Function (shiftBox O v).toSet}
    (hf : ∀ y, w.toFun y = u.toFun (y - v)) (hg : ∀ y, w.grad y = u.grad (y - v)) :
    IsTrace (shiftBox O v) w fun y => g (y - v) := by
  refine ⟨memLp_shift_surface h.memL2 v, fun Φ hΦ => ?_⟩
  have hΦ' : ContDiff ℝ (⊤ : ℕ∞) fun x => Φ (x + v) :=
    hΦ.comp (contDiff_id.add contDiff_const)
  have hdiv : ∀ x, divergence (fun y => Φ (y + v)) x = divergence Φ (x + v) := fun x => by
    simp only [divergence, fderiv_comp_add_right]
  rw [setIntegral_shiftBox, surface_shiftBox, integral_map_equiv]
  refine Eq.trans ?_ ((h.green _ hΦ').trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf, hg, add_sub_cancel_right, hdiv]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [MeasurableEquiv.coe_addRight, add_sub_cancel_right, outerNormal_shiftBox]

variable {X : Type*} [Fintype X]

/-- The contacts of `O + v`. -/
@[expose] def shiftContacts (𝒦 : ContactSystem d X) (v : Vec d) : ContactSystem d X :=
  ⟨fun x => (fun y => y - v) ⁻¹' 𝒦.patch x, 𝒦.cond⟩

omit [Fintype X] in
theorem setIntegral_shiftPatch (O : Box d) (𝒦 : ContactSystem d X) (v : Vec d) (x : X)
    (F : Vec d → ℝ) :
    ∫ y in (shiftContacts 𝒦 v).patch x, F y ∂(shiftBox O v).surface =
      ∫ y in 𝒦.patch x, F (y + v) ∂O.surface := by
  change ∫ y, F y ∂(shiftBox O v).surface.restrict ((fun y => y - v) ⁻¹' 𝒦.patch x) = _
  rw [restrict_surface_shiftBox, integral_map_equiv]
  rfl

theorem isForwardExtension_shift {O : Box d} {𝒦 : ContactSystem d X} {a : CoeffField d}
    {f : X → ℝ} {v : Vec d} {u : H1Function O.toSet} {g : Vec d → ℝ}
    (h : IsForwardExtension O 𝒦 a f u g) {w : H1Function (shiftBox O v).toSet}
    (hf : ∀ y, w.toFun y = u.toFun (y - v)) (hg : ∀ y, w.grad y = u.grad (y - v)) :
    IsForwardExtension (shiftBox O v) (shiftContacts 𝒦 v) (fun y => a (y - v)) f w
      fun y => g (y - v) := by
  refine ⟨isTrace_shift h.trace hf hg, fun φ k hk => ?_⟩
  obtain ⟨ψ', hψf, hψg⟩ := exists_shift_h1 φ (-v)
  have hback : ∃ ψ : H1Function O.toSet, (∀ x, ψ.toFun x = φ.toFun (x + v)) ∧
      (∀ x, ψ.grad x = φ.grad (x + v)) ∧ IsTrace O ψ fun x => k (x + v) := by
    have h1 := isTrace_shift (v := -v) hk hψf hψg
    have h2 : ∃ ψ : H1Function (shiftBox (shiftBox O v) (-v)).toSet,
        (∀ x, ψ.toFun x = φ.toFun (x + v)) ∧ (∀ x, ψ.grad x = φ.grad (x + v)) ∧
          IsTrace (shiftBox (shiftBox O v) (-v)) ψ fun x => k (x + v) :=
      ⟨ψ', fun x => by rw [hψf, sub_neg_eq_add], fun x => by rw [hψg, sub_neg_eq_add],
        by simpa only [sub_neg_eq_add] using h1⟩
    rwa [shiftBox_neg] at h2
  obtain ⟨ψ, h1, h2, h3⟩ := hback
  have hL : ∫ y in (shiftBox O v).toSet,
        vecDot (φ.grad y) (matVecMul (a (y - v)) (w.grad y)) =
      ∫ x in O.toSet, vecDot (ψ.grad x) (matVecMul (a x) (u.grad x)) := by
    rw [setIntegral_shiftBox]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hg, h2, add_sub_cancel_right]
  rw [hL, h.weak ψ _ h3]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = 𝒦.cond x * _
  rw [setIntegral_shiftPatch]
  simp only [add_sub_cancel_right]

end HDHC.C3
