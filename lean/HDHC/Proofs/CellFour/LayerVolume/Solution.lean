module

public import HDHC.Defs.Cell.RefinedFields
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Bridge.Basic
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.Cell.PatchPairing.Elliptic
public import HDHC.Proofs.Cell.PatchPairing.Restrict
public import HDHC.Proofs.CellFour.TestMollification.Averages
public import Homogenization.Sobolev.W1p.ZeroExtensionGraph
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The solution on the cell and on its descendants

A forward extension solves the equation in the cell and in every descendant, its energy is at most
that of the voltage, and the test density of a smooth voltage gradient is integrable.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace HDHC

namespace CellC.LayerVolume

variable {d m : ℕ}

/-! ## The equation -/

theorem isWeakSolution_forward {X : Type*} [Fintype X] {O : Box d} (hO : O.IsNondegenerate)
    {𝒦 : ContactSystem d X} {a : CoeffField d} {f : X → ℝ} {u : H1Function O.toSet}
    {g : Vec d → ℝ} (hu : IsForwardExtension O 𝒦 a f u g) : IsWeakSolution a u := by
  intro φ
  have h := hu.weak φ.toH1Function _ ((TraceZero.proof d O hO).1 φ)
  simpa only [zero_mul, integral_zero, mul_zero, Finset.sum_const_zero] using h

theorem isWeakSolution_restrict {U V : Set (Vec d)} {a : CoeffField d} {u : H1Function V}
    (h : IsWeakSolution a u) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    IsWeakSolution a (C6.restrictH1 hUV u) := by
  intro φ
  have h1 := h (H10Function.ofLib
    (φ.toLib.extendByZeroToOpenSuperset hU.measurableSet hV hUV))
  change ∫ x in V, vecDot ((φ.toLib.extendByZeroToOpenSuperset hU.measurableSet hV
    hUV).toH1Function.grad x) (matVecMul (a x) (u.grad x)) = 0 at h1
  rw [Homogenization.H10Function.extendByZeroToOpenSuperset_grad] at h1
  have e : (fun x => vecDot (φ.toLib.zeroExtensionGrad x) (matVecMul (a x) (u.grad x))) =
      U.indicator fun x => vecDot (φ.grad x) (matVecMul (a x) (u.grad x)) := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx,
        Homogenization.H10Function.zeroExtensionGrad_apply_of_mem φ.toLib hx]
      rfl
    · rw [Set.indicator_of_notMem hx,
        Homogenization.H10Function.zeroExtensionGrad_apply_of_not_mem φ.toLib hx]
      simp [vecDot]
  rw [e, setIntegral_indicator hU.measurableSet, Set.inter_eq_self_of_subset_right hUV] at h1
  exact h1

/-! ## A component of a test -/

theorem norm_le_sum_abs (b : Volt m) : ‖b‖ ≤ ∑ i, |b i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

theorem abs_compGrad_le {W : Vec d → Volt m → ℝ} {κ L M : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hM : 0 ≤ M) {U : Set (Vec d)} (hU : IsOpen U)
    (hlip : ∀ x ∈ U, ∀ b b', |W x b - W x b'| ≤ L * ‖b - b'‖)
    (hsp : ∀ x ∈ U, ∀ y ∈ U, ∀ b, |W x b - W y b| ≤ κ * eucDist x y * (M + ‖b‖))
    {S : Set (Vec d)} (u : Fin m → H1Function S) {x : Vec d} (hx : x ∈ U) (k : Fin d) :
    |compGrad W u x k| ≤ κ * √d * (M + ‖valueOf u x‖) + L * ∑ i, |(u i).grad x k| := by
  set b := valueOf u x
  unfold compGrad
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hC : 0 ≤ κ * √d * (M + ‖b‖) :=
      mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) (add_nonneg hM (norm_nonneg _))
    have hl : LipschitzOnWith (κ * √d * (M + ‖b‖)).toNNReal (fun y => W y b) U := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC]
      have h1 := CellD.TestMollification.eucDist_sub_le z (z - y)
      rw [sub_sub_cancel, norm_sub_rev] at h1
      refine (hsp y hy z hz b).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hκ)
        (add_nonneg hM (norm_nonneg _))).trans_eq ?_
      ring
    have h2 := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hl
    rw [Real.coe_toNNReal _ hC] at h2
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact h2
  · have hl : LipschitzWith L.toNNReal fun c => W x c := by
      refine LipschitzWith.of_dist_le_mul fun c c' => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
      exact hlip x hx c c'
    have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := b) hl
    rw [Real.coe_toNNReal L hL] at h1
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact h1

theorem aestronglyMeasurable_compGrad {W : Vec d → Volt m → ℝ}
    (hW : ContDiff ℝ ∞ fun q : Vec d × Volt m => W q.1 q.2) {S : Set (Vec d)} {μ : Measure (Vec d)}
    (u : Fin m → H1Function S) (hu : ∀ i, AEStronglyMeasurable (u i).toFun μ)
    (hg : ∀ i k, AEStronglyMeasurable (fun x => (u i).grad x k) μ) (k : Fin d) :
    AEStronglyMeasurable (fun x => compGrad W u x k) μ := by
  have hv : AEStronglyMeasurable (fun x => valueOf u x) μ :=
    (PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun i => (hu i).aemeasurable).aestronglyMeasurable
  have hp : AEStronglyMeasurable (fun x => (x, valueOf u x)) μ :=
    aestronglyMeasurable_id.prodMk hv
  have h1 : ContDiff ℝ 0 fun p : Vec d × Volt m => fderiv ℝ (fun y => W y p.2) p.1 :=
    ContDiff.fderiv (f := fun (p : Vec d × Volt m) y => W y p.2)
      (hW.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))) contDiff_fst
      (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ 0 fun p : Vec d × Volt m => fderiv ℝ (W p.1) p.2 :=
    ContDiff.fderiv (f := fun (p : Vec d × Volt m) c => W p.1 c)
      (hW.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
      (by exact_mod_cast le_top)
  unfold compGrad
  refine AEStronglyMeasurable.add ?_ ?_
  · exact (h1.continuous.clm_apply continuous_const).comp_aestronglyMeasurable hp
  · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => AEStronglyMeasurable.mul ?_ (hg i k)
    exact (h2.continuous.clm_apply continuous_const).comp_aestronglyMeasurable hp

/-! ## The integrals on the cell -/

theorem cell_nondegenerate : (unitCell (0 : Fin d → ℤ)).toBox.IsNondegenerate := by
  intro i
  simp [Cube.toBox, unitCell, intVec]

theorem cell_subset_closedCell : (unitCell (0 : Fin d → ℤ)).toBox.toSet ⊆ closedCell d := by
  intro x hx i
  have h := hx i
  simp only [Cube.toBox, unitCell, intVec, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add] at h
  exact abs_le.2 ⟨h.1.le, h.2.le⟩

theorem integrable_testDensity_box (a : CoeffSpace d) {W : Vec d → Volt m → Volt m}
    {κ L M : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hW : IsSmoothMap W)
    (ht : IsTestFunction κ L M W) (O : Box d) (hO : O.toSet ⊆ closedCell d)
    (u : Fin m → H1Function O.toSet) : IntegrableOn (testDensity a.field W u) O.toSet := by
  have : IsFiniteMeasure (volume.restrict O.toSet) := CellC2.isFiniteMeasure_restrict_box O
  suffices hk : ∀ i k, MemLp (fun x => compGrad (fun y b => W y b i) u x k) 2
      (volume.restrict O.toSet) by
    exact integrable_finsetSum _ fun i _ => C6.integrable_vecDot (hk i)
      (C6.memLp_flux (C6.isEllipticOn_coeff a O) (u i).gradMemL2)
  intro i k
  have hWi : ContDiff ℝ ∞ fun q : Vec d × Volt m => W q.1 q.2 i :=
    (EuclideanSpace.proj i : Volt m →L[ℝ] ℝ).contDiff.comp hW
  have hcomp : ∀ b b' : Volt m, |b i - b' i| ≤ ‖b - b'‖ := fun b b' => by
    have := PiLp.norm_apply_le (b - b') i
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  have hbound : MemLp (fun x => κ * √d * (M + ∑ j, |(u j).toFun x|) +
      L * ∑ j, |(u j).grad x k|) 2 (volume.restrict O.toSet) := by
    refine MemLp.add (MemLp.const_mul ((memLp_const M).add ?_) _) (MemLp.const_mul ?_ _)
    · exact memLp_finsetSum _ fun j _ => (u j).memL2.norm
    · exact memLp_finsetSum _ fun j _ => ((u j).gradMemL2 k).norm
  refine hbound.mono' (aestronglyMeasurable_compGrad hWi u
    (fun j => (u j).memL2.aestronglyMeasurable)
    (fun j l => ((u j).gradMemL2 l).aestronglyMeasurable) k) ?_
  filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_compGrad_le (W := fun y b => W y b i) hκ hL hM O.isOpen_toSet
    (fun y hy b b' => (hcomp _ _).trans (ht.lipschitz y (hO hy) b b'))
    (fun y hy z hz b => (hcomp _ _).trans
      (ht.spatial y (hO hy) z (hO hz) b)) u hx k).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (mul_nonneg hκ (Real.sqrt_nonneg _))) le_rfl
  exact norm_le_sum_abs (valueOf u x)

theorem integrable_testDensity (a : CoeffSpace d) {W : Vec d → Volt m → Volt m} {κ L M : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hW : IsSmoothMap W) (ht : IsTestFunction κ L M W)
    (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) :
    IntegrableOn (testDensity a.field W u) (unitCell (0 : Fin d → ℤ)).toBox.toSet :=
  integrable_testDensity_box a hκ hL hM hW ht _ cell_subset_closedCell u

/-! ## The energy -/

/-- The energy density of the components. -/
def density (a : CoeffField d) {S : Set (Vec d)} (u : Fin m → H1Function S) (x : Vec d) : ℝ :=
  ∑ i, vecDot ((u i).grad x) (matVecMul (a x) ((u i).grad x))

theorem integrable_density (a : CoeffSpace d)
    (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) :
    IntegrableOn (density a.field u) (unitCell (0 : Fin d → ℤ)).toBox.toSet :=
  integrable_finsetSum _ fun i _ => C6.integrable_vecDot (u i).gradMemL2
    fun k => C6.memLp_flux (C6.isEllipticOn_coeff a _) (u i).gradMemL2 k

theorem density_nonneg (a : CoeffSpace d) {S : Set (Vec d)} (u : Fin m → H1Function S) :
    ∀ᵐ x ∂volume.restrict (unitCell (0 : Fin d → ℤ)).toBox.toSet, 0 ≤ density a.field u x := by
  obtain ⟨_, lam, Lam, hb⟩ := C6.isEllipticOn_coeff a (unitCell (0 : Fin d → ℤ)).toBox
  filter_upwards [hb] with x hx
  refine Finset.sum_nonneg fun i _ => le_trans ?_ (hx.2.2.1 ((u i).grad x))
  exact mul_nonneg hx.1.le (vecNormSq_nonneg _)

theorem gradEnergy_le (hd : 2 ≤ d) (a : CoeffSpace d) {n : ℕ} {Λ : CellMap d n}
    (hΛ : IsCellRobinMap a.field 0 Λ) (v : Terminal d n → Volt m)
    (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (g : Fin m → Vec d → ℝ)
    (hfe : ∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a.field (fun x => v x i) (Z i) (g i)) :
    gradEnergy (unitCell (0 : Fin d → ℤ)).toSet a.field Z ≤ energy Λ v := by
  have : NeZero d := ⟨by omega⟩
  have hK := (CellContacts.proof d (unitCell 0) one_pos n (mesh n)⁻¹
    (inv_pos.2 (mesh_pos n))).1
  have hcomp : ∀ i, ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet,
      vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)) ≤
      energy Λ fun x => v x i := by
    intro i
    have h := (RobinEnergy.proof d _ cell_nondegenerate a.field (C6.isEllipticOn_coeff a _) _ _
      hK Λ hΛ _ (Z i) (g i) (hfe i)).2.1
    rw [h]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => mul_nonneg ?_ ?_)
    · exact (inv_pos.2 (mesh_pos n)).le
    · exact integral_nonneg fun _ => sq_nonneg _
  change ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, density a.field Z x ≤ _
  unfold density
  rw [integral_finsetSum _ fun i _ => C6.integrable_vecDot (Z i).gradMemL2
    fun k => C6.memLp_flux (C6.isEllipticOn_coeff a _) (Z i).gradMemL2 k,
    energy_eq_sum_components]
  exact Finset.sum_le_sum fun i _ => hcomp i

end CellC.LayerVolume

end HDHC
