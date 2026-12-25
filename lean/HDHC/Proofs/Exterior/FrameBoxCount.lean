module

public import HDHC.Defs.Linear
public import HDHC.Defs.Coefficient
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Counting the integer points of a box in an orthonormal frame of `ℝ⁴`

The integer points whose coordinates in the frame, seen from `y`, are at most `w i` in absolute value
form a finite set with at most `∏ 2 (w i + 1)` elements: the unit cubes around them are disjoint and
lie in the box enlarged by `1` on every side.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF

variable {e : Fin 4 → Vec 4} (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
include he

/-- A coordinate in the frame is at most the Euclidean length. -/
theorem abs_frame_le (i : Fin 4) (v : Vec 4) :
    |vecDot (e i) v| ≤ √(vecNormSq v) := by
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (e i) v
  have h1 : ∑ k, e i k ^ 2 = 1 := by
    simpa [vecDot, sq] using he i i
  rw [h1, one_mul] at h
  simpa [vecDot, vecNormSq, sq] using h

/-- A coordinate of a vector with all entries at most `r` in absolute value is at most `2 r`. -/
theorem abs_frame_le_two_mul (i : Fin 4) {v : Vec 4} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ k, |v k| ≤ r) : |vecDot (e i) v| ≤ 2 * r := by
  refine (abs_frame_le he i v).trans ?_
  rw [Real.sqrt_le_left (by linarith only [hr])]
  have h : ∀ k, v k * v k ≤ r ^ 2 := fun k => by
    rw [← sq]
    exact sq_le_sq' (abs_le.1 (hv k)).1 (abs_le.1 (hv k)).2
  calc vecNormSq v = ∑ k, v k * v k := rfl
    _ ≤ ∑ _k : Fin 4, r ^ 2 := Finset.sum_le_sum fun k _ => h k
    _ = (2 * r) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- The matrix with the rows `e i`. -/
private theorem frame_mul_transpose :
    Matrix.of e * (Matrix.of e)ᵀ = 1 := by
  ext i j
  rw [Matrix.one_apply, ← he i j]
  rfl

private theorem abs_det_frame : |(Matrix.of e).det| = 1 := by
  have h := congrArg Matrix.det (frame_mul_transpose he)
  rw [det_mul, det_transpose, det_one] at h
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1
    (by rw [sq_abs, sq]; exact h)

theorem finite_frameBox (y : Vec 4) (w : Fin 4 → ℝ) :
    {z : Fin 4 → ℤ | ∀ i, |vecDot (e i) (intVec z - y)| ≤ w i}.Finite := by
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of e with hE
  have hinv : Eᵀ * E = 1 := mul_eq_one_comm.1 (frame_mul_transpose he)
  set R : ℝ := ∑ i, |w i| with hR
  have hsub : {z : Fin 4 → ℤ | ∀ i, |vecDot (e i) (intVec z - y)| ≤ w i} ⊆
      Set.pi Set.univ fun k => Set.Icc ⌈y k - ∑ _i : Fin 4, R⌉ ⌊y k + ∑ _i : Fin 4, R⌋ := by
    intro z hz k _
    have hcoord : ∀ i, |(E *ᵥ (intVec z - y)) i| ≤ R := fun i =>
      (hz i).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have hback : intVec z - y = Eᵀ *ᵥ (E *ᵥ (intVec z - y)) := by
      rw [mulVec_mulVec, hinv, one_mulVec]
    have hentry : ∀ i, |E i k| ≤ 1 := fun i => by
      have h1 : ∑ l, E i l ^ 2 = 1 := by
        simpa [vecDot, sq, hE] using he i i
      have h2 : E i k ^ 2 ≤ 1 :=
        h1 ▸ Finset.single_le_sum (f := fun l => E i l ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)
      exact abs_le_of_sq_le_sq (by simpa using h2) zero_le_one
    have hk : |(z k : ℝ) - y k| ≤ ∑ _i : Fin 4, R := by
      have h : (z k : ℝ) - y k = ∑ i, E i k * (E *ᵥ (intVec z - y)) i :=
        congrFun hback k
      rw [h]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact (mul_le_mul (hentry i) (hcoord i) (abs_nonneg _) zero_le_one).trans_eq (one_mul R)
    rw [abs_le] at hk
    exact ⟨Int.ceil_le.2 (by linarith only [hk.1]), Int.le_floor.2 (by linarith only [hk.2])⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub

/-- The half open unit cube of an integer point. -/
private def unitCube (z : Fin 4 → ℤ) : Set (Vec 4) :=
  Set.pi Set.univ fun i => Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)

/-- The points of a box are counted by the volume of its unit neighborhood. -/
theorem card_frameBox_le (y : Vec 4) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    {s : Finset (Fin 4 → ℤ)} (hs : ∀ z ∈ s, ∀ i, |vecDot (e i) (intVec z - y)| ≤ w i) :
    (s.card : ℝ) ≤ ∏ i, 2 * (w i + 1) := by
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of e with hE
  set h : Fin 4 → ℝ := fun i => w i + 1 with hh
  set P : Set (Vec 4) := Set.Icc (fun i => (E *ᵥ y) i - h i) (fun i => (E *ᵥ y) i + h i) with hP
  have hdet : LinearMap.det (Matrix.toLin' E) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h'
    have := abs_det_frame he
    rw [← hE, h', abs_zero] at this
    exact zero_ne_one this
  have hsub : (⋃ z ∈ s, unitCube z) ⊆ Matrix.toLin' E ⁻¹' P := by
    refine Set.iUnion₂_subset fun z hz x hx => ?_
    have hz' := hs z hz
    have hx' : ∀ i, |vecDot (e i) (x - y)| ≤ h i := by
      intro i
      have h1 : |vecDot (e i) (x - intVec z)| ≤ 2 * (1 / 2) := by
        refine abs_frame_le_two_mul he i (by norm_num) fun k => ?_
        have hk := hx k (Set.mem_univ k)
        rw [Pi.sub_apply, abs_le]
        simp only [intVec]
        exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
      have h2 : vecDot (e i) (x - y) =
          vecDot (e i) (x - intVec z) + vecDot (e i) (intVec z - y) := by
        simp only [vecDot, ← Finset.sum_add_distrib, Pi.sub_apply]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      have := hz' i
      simp only [hh]
      linarith only [h1, this]
    have hco : ∀ i, (Matrix.toLin' E x) i - (E *ᵥ y) i = vecDot (e i) (x - y) := by
      intro i
      rw [Matrix.toLin'_apply, ← Pi.sub_apply, ← mulVec_sub]
      rfl
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have := abs_le.1 (hx' i)
      rw [← hco i] at this
      dsimp only
      linarith only [this.1, this.2]
  have hmeas : ∀ z ∈ s, MeasurableSet (unitCube z) := fun z _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdisj : (s : Set (Fin 4 → ℤ)).PairwiseDisjoint unitCube := by
    intro z _ z' _ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne (funext fun i => ?_)
    have h1 := hx i (Set.mem_univ i)
    have h2 := hx' i (Set.mem_univ i)
    have h3 : (z i : ℝ) < ((z' i + 1 : ℤ) : ℝ) := by
      push_cast
      linarith only [h1.1, h2.2]
    have h4 : (z' i : ℝ) < ((z i + 1 : ℤ) : ℝ) := by
      push_cast
      linarith only [h2.1, h1.2]
    rw [Int.cast_lt] at h3 h4
    omega
  have hone : ∀ z : Fin 4 → ℤ, volume (unitCube z) = 1 := by
    intro z
    rw [unitCube, Real.volume_pi_Ico]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (z i : ℝ) + 1 / 2 - ((z i : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one]
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj hmeas, Finset.sum_congr rfl fun z _ => hone z,
    Finset.sum_const, nsmul_eq_mul, mul_one,
    Measure.addHaar_preimage_linearMap volume hdet, LinearMap.det_toLin', abs_inv,
    abs_det_frame he, inv_one, ENNReal.ofReal_one, one_mul, hP, Real.volume_Icc_pi] at hvol
  have hlen : ∀ i, (E *ᵥ y) i + h i - ((E *ᵥ y) i - h i) = 2 * h i := fun i => by ring
  have hpos : ∀ i, 0 ≤ 2 * h i := fun i => by
    simp only [hh]
    linarith only [hw i]
  simp only [hlen] at hvol
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => hpos i, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => hpos i)] at hvol
  exact hvol

end HDHC.ExtF
