module

public import HDHC.Proofs.Compact.CutCorrection.Faces
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import HDHC.Defs.Network.Facts

/-!
# Face currents: locality, linearity and the condition for a current field

Used for the targets `ReturnedMean.Stmt` and `TrialDifference.Stmt`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace X5

variable {d n : ℕ}

/-- The points of the faces of a cell lie in the closed cell. -/
theorem abs_squarePoint_le (a : Terminal d n) {t : Vec d} (ht : t ∈ closedCell d) (i : Fin d) :
    |squarePoint a t i| ≤ 1 / 2 := by
  by_cases h : i = a.dir
  · have h1 : squarePoint a t i = a.point i := by
      simp [squarePoint, h]
    rw [h1]
    exact Terminal.point_mem a i
  have hm : (0 : ℝ) < mesh n := by unfold mesh; positivity
  have h1 : squarePoint a t i =
      -(1 / 2) + ((a.idx ⟨i, h⟩ : ℕ) + 1 / 2) * mesh n + mesh n * t i := by
    simp [squarePoint, Terminal.point, h]
  have h2 : ((a.idx ⟨i, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ n := by exact_mod_cast (a.idx ⟨i, h⟩).isLt
  have h3 : (((a.idx ⟨i, h⟩ : ℕ) : ℝ) + 1) * mesh n ≤ 1 := by
    have h4 : (3 : ℝ) ^ n * mesh n = 1 := by
      unfold mesh; exact mul_inv_cancel₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right h2 hm.le).trans_eq h4
  have h5 : |t i| ≤ 1 / 2 := ht i
  rw [abs_le] at h5
  have h6 : 0 ≤ ((a.idx ⟨i, h⟩ : ℕ) : ℝ) * mesh n := mul_nonneg (Nat.cast_nonneg _) hm.le
  have h7 := mul_le_mul_of_nonneg_left h5.1 hm.le
  have h8 := mul_le_mul_of_nonneg_left h5.2 hm.le
  rw [h1, abs_le]
  constructor <;> nlinarith

/-- A face current sees the field in the closed cell only. -/
theorem faceFlux_congr {V W : Vec d → Vec d} {z : Fin d → ℤ}
    (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → V y = W y) (a : Terminal d n) :
    faceFlux V z a = faceFlux W z a := by
  unfold faceFlux
  congr 1
  refine setIntegral_congr_fun (CutCorrection.measurableSet_closedCell d) fun t ht => ?_
  rw [h _ fun i => ?_]
  simpa [intVec] using abs_squarePoint_le a ht i

theorem faceFlux_eq_zero {V : Vec d → Vec d} {z : Fin d → ℤ}
    (h : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → V y = 0) (a : Terminal d n) :
    faceFlux V z a = 0 := by
  rw [faceFlux_congr (W := fun _ => 0) h]
  simp [faceFlux, vecDot]

theorem integrableOn_face {V : Vec d → Vec d} (hV : Continuous V) (z : Fin d → ℤ)
    (a : Terminal d n) :
    IntegrableOn (fun t => vecDot (V (intVec z + squarePoint a t)) a.normal) (closedCell d) := by
  have hs : Continuous fun t : Vec d => intVec z + squarePoint a t := by
    unfold squarePoint
    have h : Continuous fun t : Vec d => Function.update t a.dir (0 : ℝ) :=
      continuous_id.update _ continuous_const
    exact continuous_const.add (continuous_const.add (h.const_smul (mesh n)))
  refine ContinuousOn.integrableOn_compact (CutCorrection.isCompact_closedCell d)
    (Continuous.continuousOn ?_)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (hV.comp hs)).mul continuous_const

theorem faceFlux_sub {V W : Vec d → Vec d} (hV : Continuous V) (hW : Continuous W)
    (z : Fin d → ℤ) (a : Terminal d n) :
    faceFlux (fun y => V y - W y) z a = faceFlux V z a - faceFlux W z a := by
  have e : ∀ u v w : Vec d, vecDot (u - v) w = vecDot u w - vecDot v w := fun u v w =>
    sub_dotProduct u v w
  simp only [faceFlux, e]
  rw [integral_sub (integrableOn_face hV z a) (integrableOn_face hW z a)]
  ring

theorem faceFlux_const_smul (c : ℝ) (V : Vec d → Vec d) (z : Fin d → ℤ) (a : Terminal d n) :
    faceFlux (fun y => c • V y) z a = c * faceFlux V z a := by
  have e : ∀ u w : Vec d, vecDot (c • u) w = c * vecDot u w := fun u w => smul_dotProduct c u w
  simp only [faceFlux, e, integral_const_mul]
  ring

/-- Currents of total zero that are opposite on the two sides of every face form a current
field. -/
theorem isCurrentField_of_step {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (h0 : ∀ z, IsZeroTotal (h z))
    (hstep : ∀ (u : Fin d → ℤ) (a : Terminal d n), h (u + a.step) a.opposite = -h u a) :
    IsCurrentField h := by
  refine ⟨h0, fun x => ?_⟩
  rw [W3.glueSum_eq]
  obtain ⟨u, i, s⟩ := x
  have h1 := hstep u (⟨i, true, s⟩ : Terminal d n)
  have e : u + (⟨i, true, s⟩ : Terminal d n).step =
      W3.nextCell ((u, ⟨i, s⟩) : Contact d n) := by
    simp [Terminal.step, W3.nextCell]
  rw [e] at h1
  change h u ⟨i, true, s⟩ + h (W3.nextCell ((u, ⟨i, s⟩) : Contact d n)) ⟨i, false, s⟩ = 0
  change h (W3.nextCell ((u, ⟨i, s⟩) : Contact d n)) ⟨i, false, s⟩ = -h u ⟨i, true, s⟩ at h1
  rw [h1, add_neg_cancel]

/-- The face currents of a smooth field without divergence form a current field. -/
theorem isCurrentField_faceFlux {V : Vec d → Vec d} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ y, divergence V y = 0) : IsCurrentField (n := n) (faceFlux V) := by
  refine isCurrentField_of_step (fun z => ?_) fun u a => CutCorrection.faceFlux_step V u a
  change ∑ a : Terminal d n, faceFlux V z a = 0
  rw [CutCorrection.sum_faceFlux hV z]
  simp [hdiv]

end X5

end HDHC
