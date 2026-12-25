module

public import HDHC.Proofs.Compact.ResidualVoltage.Cutoff
public import HDHC.Statements.Compact.FaceValues
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Face integrals and values at the center

Target `FaceValues.Stmt`, node C11d.

Jensen on each square of the boundary, `V(z + p) - V(z) = ∫₀¹ p · ∇V(z + s p) ds`, and
`|p|² ≤ d / 4` on the closed cell.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace K9

variable {d n : ℕ}

theorem closedCell_eq_closedBall (d : ℕ) : closedCell d = Metric.closedBall (0 : Vec d) (1 / 2)
    := by
  ext y
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  rfl

theorem isCompact_closedCell : IsCompact (closedCell d) :=
  closedCell_eq_closedBall d ▸ isCompact_closedBall _ _

theorem volume_closedCell : volume (closedCell d) = 1 := by
  rw [closedCell_eq_closedBall, Real.volume_pi_closedBall _ (by norm_num)]
  norm_num

/-- The square of a mean over the unit cell. -/
theorem sq_setIntegral_cell_le {f : Vec d → ℝ} (hf : Continuous f) :
    (∫ t in closedCell d, f t) ^ 2 ≤ ∫ t in closedCell d, f t ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (closedCell d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_closedCell]⟩
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
    (μ := volume.restrict (closedCell d)) (f := f)
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hf.continuousOn.integrableOn_compact isCompact_closedCell)
    ((hf.pow 2).continuousOn.integrableOn_compact isCompact_closedCell)
  exact h

theorem sq_integral_unit_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, f s ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (f := f)
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (hf.integrableOn_Ioc) ((hf.pow 2).integrableOn_Ioc)

theorem continuous_squarePoint (a : Terminal d n) : Continuous (squarePoint a) := by
  unfold squarePoint
  exact continuous_const.add ((continuous_id.update a.dir continuous_const).const_smul (mesh n))

theorem squarePoint_mem (a : Terminal d n) {t : Vec d} (ht : t ∈ closedCell d) :
    squarePoint a t ∈ closedCell d := by
  intro j
  have hp := a.point_mem j
  by_cases h : j = a.dir
  · simpa only [squarePoint, Pi.add_apply, Pi.smul_apply, h, Function.update_self, smul_zero,
      add_zero] using h ▸ hp
  · simp only [squarePoint, Pi.add_apply, Pi.smul_apply, Function.update_of_ne h, smul_eq_mul,
      Terminal.point, h, dite_false]
    have h1 : ((a.idx ⟨j, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ n := by exact_mod_cast (a.idx ⟨j, h⟩).isLt
    have h2 : (0 : ℝ) ≤ ((a.idx ⟨j, h⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (3 : ℝ) ^ n * mesh n = 1 := mul_inv_cancel₀ (by positivity)
    have h4 := mesh_pos n
    have h5 := abs_le.1 (ht j)
    rw [abs_le]
    constructor <;> nlinarith

theorem vecDot_normal (v : Vec d) (a : Terminal d n) : vecDot v a.normal = v a.dir * a.sign := by
  simp [vecDot, Terminal.normal, Pi.single_apply]

theorem sign_sq (a : Terminal d n) : a.sign ^ 2 = 1 := by
  unfold Terminal.sign
  split_ifs <;> norm_num

theorem sq_le_vecNormSq (v : Vec d) (i : Fin d) : v i ^ 2 ≤ vecNormSq v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem vecNormSq_le_of_mem {p : Vec d} (hp : p ∈ closedCell d) : vecNormSq p ≤ d / 4 := by
  simp only [vecNormSq, vecDot]
  refine (Finset.sum_le_sum (g := fun _ => (1 / 4 : ℝ)) fun i _ => ?_).trans_eq ?_
  · have := abs_le.1 (hp i)
    nlinarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Cauchy–Schwarz on the squares: the face integrals of a continuous field. -/
theorem currentNormSq_le_of_setIntegral {g : Terminal d n → Vec d → ℝ}
    (hg : ∀ a, Continuous (g a)) :
    currentNormSq (fun a : Terminal d n => contactArea d n * ∫ t in closedCell d, g a t) ≤
      ∑ a : Terminal d n, contactArea d n * ∫ t in closedCell d, g a t ^ 2 := by
  refine Finset.sum_le_sum fun a _ => ?_
  have hω := contactArea_pos d n
  rw [Real.norm_eq_abs, sq_abs, mul_pow, sq (contactArea d n), mul_assoc,
    mul_div_cancel_left₀ _ hω.ne']
  exact mul_le_mul_of_nonneg_left (sq_setIntegral_cell_le (hg a)) hω.le

theorem continuous_faceTrace {V : Vec d → Vec d} (hV : Continuous V) (z : Fin d → ℤ)
    (a : Terminal d n) : Continuous fun t => V (intVec z + squarePoint a t) :=
  hV.comp (continuous_const.add (continuous_squarePoint a))

/-- The face current of a continuous field. -/
theorem currentNormSq_faceFlux_le {V : Vec d → Vec d} (hV : Continuous V) (z : Fin d → ℤ) :
    currentNormSq (fun a : Terminal d n => faceFlux V z a) ≤
      ∑ a : Terminal d n, contactArea d n *
        ∫ t in closedCell d, vecNormSq (V (intVec z + squarePoint a t)) := by
  have hc : ∀ (a : Terminal d n) i, Continuous fun t => V (intVec z + squarePoint a t) i :=
    fun a i => (continuous_apply i).comp (continuous_faceTrace hV z a)
  have hg : ∀ a : Terminal d n, Continuous fun t =>
      vecDot (V (intVec z + squarePoint a t)) a.normal := fun a => by
    simp only [vecDot_normal]
    exact (hc a _).mul continuous_const
  refine (currentNormSq_le_of_setIntegral hg).trans (Finset.sum_le_sum fun a _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (contactArea_pos d n).le
  refine setIntegral_mono_on (((hg a).pow 2).continuousOn.integrableOn_compact
    isCompact_closedCell) ?_ isCompact_closedCell.measurableSet fun t _ => ?_
  · refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_closedCell
    unfold vecNormSq vecDot
    exact continuous_finsetSum _ fun i _ => (hc a i).mul (hc a i)
  · rw [vecDot_normal, mul_pow, sign_sq, mul_one]
    exact sq_le_vecNormSq _ _

/-- Taylor's formula on the segment `[z, z + p]`, `p` in the closed cell. -/
theorem sq_sub_center_le {V : Vec d → Vec d} (hV : ContDiff ℝ ∞ V) (x : Vec d) {p : Vec d}
    (hp : p ∈ closedCell d) (k : Fin d) :
    (V (x + p) k - V x k) ^ 2 ≤ d / 4 * ∫ s in (0 : ℝ)..1,
      ∑ i, vecNormSq (fderiv ℝ V (x + s • p) (Pi.single i 1)) := by
  have hd : Differentiable ℝ V := hV.differentiable (by simp)
  have hf' : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  have hseg : Continuous fun s : ℝ => x + s • p :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hD : ∀ i, Continuous fun s : ℝ => fderiv ℝ V (x + s • p) (Pi.single i 1) := fun i =>
    (hf'.comp hseg).clm_apply continuous_const
  set D : ℝ → ℝ := fun s => ∑ i, p i * fderiv ℝ V (x + s • p) (Pi.single i 1) k with hDd
  have hDc : Continuous D := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply k).comp (hD i))
  have hder : ∀ s : ℝ, HasDerivAt (fun s => V (x + s • p) k) (D s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => x + s • p) p s := by
      simpa using ((hasDerivAt_id s).smul_const p).const_add x
    have h2 := hasDerivAt_pi.1 ((hd _).hasFDerivAt.comp_hasDerivAt s h1) k
    have e : fderiv ℝ V (x + s • p) p k = D s := by
      have h3 : fderiv ℝ V (x + s • p) p =
          ∑ i, p i • fderiv ℝ V (x + s • p) (Pi.single i 1) := by
        simp only [← map_smul, ← map_sum]
        rw [← pi_eq_sum_univ' p]
      simp only [h3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hDd]
    exact e ▸ h2
  have hftc : ∫ s in (0 : ℝ)..1, D s = V (x + p) k - V x k := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
      (hDc.intervalIntegrable _ _)]
    simp
  have hsum : Continuous fun s : ℝ => ∑ i, vecNormSq (fderiv ℝ V (x + s • p) (Pi.single i 1)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    unfold vecNormSq vecDot
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (hD i)).mul ((continuous_apply j).comp (hD i))
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine (sq_integral_unit_le hDc).trans (intervalIntegral.integral_mono_on zero_le_one
    ((hDc.pow 2).intervalIntegrable _ _) ((hsum.const_mul _).intervalIntegrable _ _)
    fun s _ => ?_)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p
    fun i => fderiv ℝ V (x + s • p) (Pi.single i 1) k
  have h2 : ∑ i, p i ^ 2 ≤ d / 4 := by
    refine le_of_eq_of_le ?_ (vecNormSq_le_of_mem hp)
    simp only [vecNormSq, vecDot, sq]
  refine h1.trans (mul_le_mul h2 (Finset.sum_le_sum fun i _ => sq_le_vecNormSq _ k)
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity))

end K9

open K9 in
theorem FaceValues.proof : FaceValues.Stmt := by
  intro d _
  refine ⟨d / 4, by positivity, fun n V z hV => ?_⟩
  have hf' : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  set g : Terminal d n → Vec d → ℝ := fun a t =>
    vecDot (V (intVec z + squarePoint a t) - V (intVec z)) a.normal with hg
  have hgc : ∀ a, Continuous (g a) := fun a => by
    simp only [hg, vecDot_normal, Pi.sub_apply]
    exact (((continuous_apply _).comp (continuous_faceTrace hV.continuous z a)).sub
      continuous_const).mul continuous_const
  have e : (fun a : Terminal d n => faceFlux V z a - flatCurrent (V (intVec z)) a) =
      fun a => contactArea d n * ∫ t in closedCell d, g a t := by
    funext a
    have h1 : IntegrableOn (fun t => vecDot (V (intVec z + squarePoint a t)) a.normal)
        (closedCell d) := by
      refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_closedCell
      simp only [vecDot_normal]
      exact ((continuous_apply _).comp (continuous_faceTrace hV.continuous z a)).mul
        continuous_const
    have e1 : ∀ t, g a t = vecDot (V (intVec z + squarePoint a t)) a.normal -
        vecDot (V (intVec z)) a.normal := fun t => by
      simp only [hg, vecDot_normal, Pi.sub_apply, sub_mul]
    simp only [e1]
    have hconst : IntegrableOn (fun _ : Vec d => vecDot (V (intVec z)) a.normal)
        (closedCell d) := continuousOn_const.integrableOn_compact isCompact_closedCell
    have e2 : ∫ _t in closedCell d, vecDot (V (intVec z)) a.normal =
        vecDot (V (intVec z)) a.normal := by
      rw [setIntegral_const, measureReal_def, volume_closedCell, ENNReal.toReal_one, one_smul]
    rw [integral_sub h1 hconst, e2, mul_sub]
    rfl
  rw [e]
  refine (currentNormSq_le_of_setIntegral hgc).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm (d / 4 : ℝ), ← integral_const_mul (d / 4 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (contactArea_pos d n).le
  have hsum : Continuous fun q : Vec d × ℝ =>
      ∑ i, vecNormSq (fderiv ℝ V (intVec z + q.2 • squarePoint a q.1) (Pi.single i 1)) := by
    have h0 : Continuous fun q : Vec d × ℝ => intVec z + q.2 • squarePoint a q.1 :=
      continuous_const.add (continuous_snd.smul ((continuous_squarePoint a).comp continuous_fst))
    have h1 : ∀ i, Continuous fun q : Vec d × ℝ =>
        fderiv ℝ V (intVec z + q.2 • squarePoint a q.1) (Pi.single i 1) := fun i =>
      (hf'.comp h0).clm_apply continuous_const
    refine continuous_finsetSum _ fun i _ => ?_
    unfold vecNormSq vecDot
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (h1 i)).mul ((continuous_apply j).comp (h1 i))
  refine setIntegral_mono_on (((hgc a).pow 2).continuousOn.integrableOn_compact
    isCompact_closedCell) ?_ isCompact_closedCell.measurableSet fun t ht => ?_
  · refine Continuous.continuousOn (Continuous.const_mul ?_ _) |>.integrableOn_compact
      isCompact_closedCell
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      simpa only [Function.uncurry_def] using hsum) 0 1
  · simp only [hg, vecDot_normal, Pi.sub_apply, mul_pow, sign_sq, mul_one]
    exact sq_sub_center_le hV _ (squarePoint_mem a ht) _

end HDHC
