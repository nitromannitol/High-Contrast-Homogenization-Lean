module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.ErrorSetting
public import HDHC.Proofs.Compact.FieldRegularity.Flux
public import HDHC.Proofs.Compact.MeanPotential.Segment
public import HDHC.Proofs.Exterior.BandTail.Pointwise
public import HDHC.Defs.Exterior.Trial

/-!
# The voltage and the current of one cell, and the multiplier of a band

Helper of `BandTail.Stmt`. A smooth voltage and a continuous current bounded on a cell give the two
quantities of the second bound of C11a. The row divergence of `(r - 1) s` is computed, and the
gradient of a ramp of width `l` is `O(1/l)`.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology

namespace HDHC.X6

variable {d n : ℕ}

theorem squarePoint_mem_cell (a : Terminal d n) {t : Vec d} (ht : t ∈ closedCell d) :
    squarePoint a t ∈ closedCell d := by
  intro i
  have hm : 0 < mesh n := mesh_pos n
  by_cases hi : i = a.dir
  · subst hi
    have e : squarePoint a t a.dir = a.sign / 2 := by
      simp [squarePoint, Terminal.point]
    rw [e]
    unfold Terminal.sign
    split_ifs <;> norm_num [abs_of_nonneg]
  · have e : squarePoint a t i =
        -(1 / 2) + ((a.idx ⟨i, hi⟩ : ℕ) + 1 / 2) * mesh n + mesh n * t i := by
      simp [squarePoint, Terminal.point, hi]
    have h1 : ((a.idx ⟨i, hi⟩ : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (a.idx ⟨i, hi⟩).isLt
    have h2 : (3 : ℝ) ^ n * mesh n = 1 := by
      unfold mesh
      exact mul_inv_cancel₀ (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 hm.le
    have h4 : 0 ≤ ((a.idx ⟨i, hi⟩ : ℕ) : ℝ) * mesh n := by positivity
    have h5 := abs_le.1 (ht i)
    rw [e, abs_le]
    constructor <;> nlinarith

theorem point_mem_cell (a : Terminal d n) : a.point ∈ closedCell d :=
  fun i => FieldFlux.abs_point_le_half a i

theorem add_mem_cellAt {c y : Vec d} (hy : y ∈ closedCell d) : c + y ∈ cellAt c := by
  rw [mem_cellAt, add_sub_cancel_left]
  exact hy

theorem convex_cellAt (c : Vec d) : Convex ℝ (cellAt c) :=
  convex_pi fun _ _ => convex_Icc _ _

/-- A smooth voltage with bounded partial derivatives on a cell has a Lipschitz bound there. -/
theorem hasLipBound_of_partial {V : Vec d → ℝ} (hV : Differentiable ℝ V) (c : Vec d) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ y ∈ cellAt c, ∀ i, |fderiv ℝ V y (Pi.single i 1)| ≤ B) :
    HasLipBound (n := n) (fun a => V (c + a.point)) (d * B) := by
  intro x y
  have hop : ∀ z ∈ cellAt c, ‖fderiv ℝ V z‖ ≤ d * B := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.univ, ‖fderiv ℝ V z (v i • Pi.single i (1 : ℝ))‖ ≤ ‖v‖ * B := by
      intro i _
      rw [map_smul, norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (h z hz i) (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1 := (convex_cellAt c).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := V)
    (x := c + y.point) (y := c + x.point) (fun z _ => hV z) hop
    (add_mem_cellAt (point_mem_cell y)) (add_mem_cellAt (point_mem_cell x))
  rw [Real.norm_eq_abs, add_sub_add_left_eq_sub] at h1
  have hdist : ‖x.point - y.point‖ ≤ eucDist x.point y.point := by
    refine norm_le_of_vecNormSq_le (Real.sqrt_nonneg _) (Real.sq_sqrt ?_).ge
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))

/-- The norm of the face integrals of a current bounded on a cell. -/
theorem currentNormSq_faceFlux_cell {W : Vec d → Vec d} (hW : Continuous W) (z : Fin d → ℤ) {B : ℝ}
    (h : ∀ y ∈ cellAt (intVec z), ‖W y‖ ≤ B) :
    currentNormSq (fun a : Terminal d n => faceFlux W z a) ≤ 2 * d ^ 2 * B ^ 2 := by
  have hsq : ∀ y ∈ cellAt (intVec z), vecNormSq (W y) ≤ d * B ^ 2 := by
    intro y hy
    have h1 : vecNormSq (W y) ≤ d * ‖W y‖ ^ 2 := by
      have h2 := sqrt_vecNormSq_le_norm (W y)
      have h0 : 0 ≤ vecNormSq (W y) := by
        simp only [vecNormSq, vecDot]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h3
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) (h y hy) 2
  have h1 := TrialLoad.currentNormSq_faceFlux_le (n := n) hW z
  have h2 : ∀ a : Terminal d n, ∫⁻ t in closedCell d,
      ENNReal.ofReal (vecNormSq (W (intVec z + squarePoint a t))) ≤
        ENNReal.ofReal (d * B ^ 2) := by
    intro a
    have hm : MeasurableSet (closedCell d) := by
      have e : closedCell d = cellAt 0 := by
        ext y; rw [mem_cellAt, sub_zero]
      rw [e]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (d * B ^ 2)) hm
      fun t ht => ?_).trans ?_
    · exact ENNReal.ofReal_le_ofReal (hsq _ (add_mem_cellAt (squarePoint_mem_cell a ht)))
    · rw [setLIntegral_const, TrialLoad.volume_closedCell, mul_one]
  have h3 : ∑ a : Terminal d n, ENNReal.ofReal (contactArea d n) *
        ∫⁻ t in closedCell d, ENNReal.ofReal (vecNormSq (W (intVec z + squarePoint a t))) ≤
      ENNReal.ofReal (2 * d ^ 2 * B ^ 2) := by
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_right (h2 a) _).trans_eq ?_
    have h4 : ∀ a ∈ (Finset.univ : Finset (Terminal d n)),
        ENNReal.ofReal (contactArea d n) * ENNReal.ofReal (d * B ^ 2) =
          ENNReal.ofReal (contactArea d n * (d * B ^ 2)) := fun _ _ =>
      (ENNReal.ofReal_mul (contactArea_pos d n).le).symm
    rw [Finset.sum_congr rfl h4, ← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      mul_nonneg (contactArea_pos d n).le (by positivity), ← Finset.sum_mul, sum_contactArea]
    congr 1
    ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h3)

/-- The gradient of a ramp of width `l`. -/
theorem abs_fderiv_ramp_le {z₀ : Fin d → ℤ} {L : ℕ} {l : ℝ} {M : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L l M r) (hl : 0 < l) (y : Vec d) (i : Fin d) :
    |fderiv ℝ r y (Pi.single i 1)| ≤ |M 1| / l := by
  have h := hr.deriv_le l hl.le le_rfl 1 (fun _ => i) y
  rw [coordDeriv_eq_apply _ _ hr.contDiff, iteratedFDeriv_one_apply] at h
  have e : (l • (1 : Mat d)) *ᵥ Pi.single i 1 = l • (Pi.single i 1 : Vec d) := by
    rw [smul_mulVec, one_mulVec]
  rw [e, map_smul, smul_eq_mul, abs_mul, abs_of_pos hl] at h
  rw [le_div_iff₀ hl, mul_comm]
  exact h.trans (le_abs_self _)

/-- The row divergence of `(r - 1) s`. -/
theorem rowDiv_sub_one_smul {r : Vec d → ℝ} {s : Vec d → Mat d} (hr : Differentiable ℝ r)
    (hs : ∀ i j, Differentiable ℝ fun y => s y i j) (y : Vec d) (i : Fin d) :
    rowDiv (fun y => (r y - 1) • s y) y i =
      (r y - 1) * divergence (fun y' => s y' i) y +
        ∑ j, fderiv ℝ r y (Pi.single j 1) * s y i j := by
  have hsi : DifferentiableAt ℝ (fun y' => s y' i) y :=
    differentiableAt_pi.2 fun j => hs i j y
  have hr1 : DifferentiableAt ℝ (fun y => r y - 1) y := (hr y).sub_const 1
  have e : (fun y' => ((r y' - 1) • s y') i) = fun y' => (r y' - 1) • s y' i := rfl
  unfold rowDiv divergence
  rw [e, fderiv_fun_smul hr1 hsi, fderiv_sub_const, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ContinuousLinearMap.smulRight_apply]

end HDHC.X6
