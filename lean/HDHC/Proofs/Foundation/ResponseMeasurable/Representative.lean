module

public import HDHC.Bridge.Cubes
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# A representative of the field that is jointly measurable in the field and the point

Helper for `HDHC.ResponseMeasurable.Stmt`. On an open set `U` the field is the limit of its
mollifications, whose values at points well inside `U` are tests of the field in `U`. So there is a
matrix function of `(𝐚, x)`, measurable for `coeffSigma d U` and the Borel σ-field of `ℝ^d`, which
equals `𝐚` almost everywhere in `U`.
-/

public section

open MeasureTheory Filter Topology Metric
open scoped Convolution

namespace HDHC.F2

variable {d : ℕ}

/-- The radius of the `n`-th mollifier. -/
private noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem tendsto_radius : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The `n`-th mollifier, supported in the ball of radius `radius n`. -/
private noncomputable def bump (d n : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨radius n / 2, radius n, half_pos (radius_pos n), half_lt_self (radius_pos n)⟩

private theorem isLocalTest_bump {U : Set (Vec d)} {x : Vec d} {n : ℕ}
    (h : closedBall x (radius n) ⊆ U) :
    IsLocalTest U fun y => (bump d n).normed volume (x - y) := by
  have hsupp : tsupport (fun y => (bump d n).normed volume (x - y)) ⊆
      closedBall x (radius n) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have hxy : x - y ∈ Function.support ((bump d n).normed volume) := hy
    rw [(bump d n).support_normed_eq, mem_ball_zero_iff] at hxy
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hxy.le
  refine ⟨(bump d n).contDiff_normed.comp (contDiff_const.sub contDiff_id), ?_, hsupp.trans h⟩
  exact (isCompact_closedBall x (radius n)).of_isClosed_subset (isClosed_tsupport _) hsupp

/-- The mollification of the entry `(i, j)` of the field. -/
private noncomputable def mollified (n : ℕ) (i j : Fin d) (a : CoeffSpace d) (x : Vec d) : ℝ :=
  coeffPairing (Pi.single j 1) (Pi.single i 1) (fun y => (bump d n).normed volume (x - y)) a

private theorem mollified_eq_convolution (n : ℕ) (i j : Fin d) (a : CoeffSpace d) :
    mollified n i j a = ((bump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun y => a.field y i j) := by
  funext x
  rw [convolution_lsmul_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [vecDot, matVecMul, Pi.single_apply, mul_comm]

private theorem continuous_mollified (n : ℕ) (i j : Fin d) (a : CoeffSpace d) :
    Continuous (mollified n i j a) := by
  rw [mollified_eq_convolution]
  exact (bump d n).hasCompactSupport_normed.continuous_convolution_left _
    (bump d n).continuous_normed (a.locallyIntegrable_entry i j)

/-- The points at which the `n`-th mollification only sees the field in `U`. -/
private def inner (U : Set (Vec d)) (n : ℕ) : Set (Vec d) := {x | closedBall x (radius n) ⊆ U}

private theorem isOpen_inner {U : Set (Vec d)} (hU : IsOpen U) (n : ℕ) :
    IsOpen (inner U n) := by
  refine isOpen_iff.2 fun x hx => ?_
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall x (radius n)).exists_cthickening_subset_open hU hx
  refine ⟨δ, hδ, fun y hy => Set.Subset.trans ?_ h⟩
  rw [cthickening_closedBall hδ.le (radius_pos n).le]
  exact closedBall_subset_closedBall' (add_le_add_right (mem_ball.1 hy).le _ |>.trans_eq
    (add_comm _ _))

open Classical in
/-- The mollification, set to zero near the boundary of `U`. -/
private noncomputable def cut (U : Set (Vec d)) (n : ℕ) (i j : Fin d)
    (p : CoeffSpace d × Vec d) : ℝ :=
  if p.2 ∈ inner U n then mollified n i j p.1 p.2 else 0

/-- A function continuous in the point and measurable in the sample at the points of an open
set, set to zero off that set, is jointly measurable. -/
private theorem measurable_ite_of_continuous {Ω : Type*} [MeasurableSpace Ω] {V : Set (Vec d)}
    (hV : IsOpen V) [∀ x, Decidable (x ∈ V)] (u : Vec d → Ω → ℝ)
    (hc : ∀ a, Continuous fun x => u x a) (hm : ∀ x ∈ V, Measurable (u x)) :
    Measurable fun p : Ω × Vec d => if p.2 ∈ V then u p.2 p.1 else 0 := by
  have h : Measurable (Function.uncurry fun (x : V) (a : Ω) => u x a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a => (hc a).comp continuous_subtype_val) (fun x => hm x x.2)
  have hs : MeasurableSet {p : Ω × Vec d | p.2 ∈ V} := measurable_snd hV.measurableSet
  refine Measurable.dite (s := {p : Ω × Vec d | p.2 ∈ V}) (f := fun p => u p.1.2 p.1.1)
    (g := fun _ => 0) ?_ measurable_const hs
  have h1 : Measurable fun p : {p : Ω × Vec d | p.2 ∈ V} => (⟨p.1.2, p.2⟩ : V) :=
    (measurable_snd.comp measurable_subtype_coe).subtype_mk
  exact h.comp (h1.prodMk (measurable_fst.comp measurable_subtype_coe))

private theorem measurable_cut {U : Set (Vec d)} (hU : IsOpen U) (n : ℕ) (i j : Fin d) :
    Measurable[(coeffSigma d U).prod inferInstance] (cut U n i j) := by
  classical
  exact @measurable_ite_of_continuous d (CoeffSpace d) (coeffSigma d U) (inner U n)
    (isOpen_inner hU n) _ (fun x a => mollified n i j a x) (continuous_mollified n i j)
    (fun _ hx => measurable_coeffPairing_local _ _ (isLocalTest_bump hx))

/-- There is a version of the field on `U` that is measurable jointly in the field, for the
σ-field of `U`, and the point. -/
theorem exists_measurable_representative {U : Set (Vec d)} (hU : IsOpen U) :
    ∃ M : CoeffSpace d × Vec d → Fin d → Fin d → ℝ,
      (∀ i j, Measurable[(coeffSigma d U).prod inferInstance] fun p => M p i j) ∧
      ∀ a : CoeffSpace d, (fun x => Matrix.of (M (a, x))) =ᵐ[volume.restrict U] a.field := by
  classical
  refine ⟨fun p i j => limsup (fun n => cut U n i j p) atTop, fun i j => ?_, fun a => ?_⟩
  · let _ : MeasurableSpace (CoeffSpace d) := coeffSigma d U
    exact Measurable.limsup fun n => measurable_cut hU n i j
  have hlim : ∀ᵐ x ∂volume, ∀ i j : Fin d,
      Tendsto (fun n => mollified n i j a x) atTop (𝓝 (a.field x i j)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := bump d) (l := atTop) (K := 2) tendsto_radius
      (Eventually.of_forall fun n => by
        change radius n ≤ 2 * (radius n / 2)
        linarith) (a.locallyIntegrable_entry i j)
    simpa only [mollified_eq_convolution] using h
  filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem hU.measurableSet] with x hx hxU
  ext i j
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hU x hxU
  have hin : ∀ᶠ n in atTop, x ∈ inner U n := by
    filter_upwards [tendsto_radius.eventually_lt_const hε] with n hn
    exact (closedBall_subset_ball hn).trans hball
  refine ((hx i j).congr' ?_).limsup_eq
  filter_upwards [hin] with n hn
  exact (ite_eq_left (c := x ∈ inner U n) hn).symm

end HDHC.F2
