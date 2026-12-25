module

public import HDHC.Proofs.Exterior.NearRadius
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Walk.PairMass.Network

/-!
# Coordinates in the frame

For Proposition E41: a point with small coordinates along the eigenvectors of `M_F` is in a near
region, the terminals of a cell are near its center, and the rounding of `a v` changes the
coordinates by at most one.
-/

@[expose] public section

open Matrix

namespace HDHC.ExtF

variable {e : Fin 4 → Vec 4}

/-- The expansion of a vector in an orthonormal frame. -/
theorem sum_frame_smul (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) (v : Vec 4) :
    ∑ i, vecDot (e i) v • e i = v := by
  set Q : Mat 4 := Matrix.of fun a i => e i a with hQ
  have h1 : Qᵀ * Q = 1 := by
    ext i j
    rw [Matrix.one_apply, ← ho i j]
    rfl
  have h2 : Q * Qᵀ = 1 := mul_eq_one_comm.1 h1
  have h3 : Q *ᵥ (Qᵀ *ᵥ v) = v := by rw [mulVec_mulVec, h2, one_mulVec]
  refine Eq.trans ?_ h3
  funext a
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A coordinate is at most twice the maximum norm. -/
theorem abs_frame_le_two_mul_norm (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (i : Fin 4) (v : Vec 4) : |vecDot (e i) v| ≤ 2 * ‖v‖ := by
  have hee : vecNormSq (e i) = 1 := by
    rw [vecNormSq, ho i i, ite_eq_left rfl]
  have hv : vecNormSq v ≤ (2 * ‖v‖) ^ 2 := by
    have h1 : ∀ k : Fin 4, v k ^ 2 ≤ ‖v‖ ^ 2 := by
      intro k
      have h2 : |v k| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v k
      exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    calc vecNormSq v = ∑ k, v k ^ 2 := by simp [vecNormSq, vecDot, sq]
      _ ≤ ∑ _k : Fin 4, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ => h1 k
      _ = (2 * ‖v‖) ^ 2 := by simp; ring
  refine abs_le_of_sq_le_sq ((vecDot_sq_le _ _).trans ?_) (by positivity)
  rwa [hee, one_mul]

/-- The square root has the eigenvectors of the matrix. -/
theorem psdSqrt_mulVec_eigen {M : Mat 4} (hM : M.PosSemidef) {v : Vec 4} {l : ℝ} (hl : 0 < l)
    (h : M *ᵥ v = l • v) : psdSqrt M *ᵥ v = √l • v := by
  set A := psdSqrt M with hA
  set w : Vec 4 := A *ᵥ v - √l • v with hw
  have hAA : A * A = M := psdSqrt_mul_self hM
  have h1 : A *ᵥ w = -(√l) • w := by
    have h2 : √l * √l = l := Real.mul_self_sqrt hl.le
    rw [hw, mulVec_sub, mulVec_mulVec, hAA, h, mulVec_smul, smul_sub, smul_smul, neg_mul, h2,
      neg_smul, neg_smul]
    abel
  have h3 : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    have := (psdSqrt_posSemidef M).dotProduct_mulVec_nonneg w
    simpa using this
  rw [h1, dotProduct_smul, smul_eq_mul] at h3
  have h4 : w ⬝ᵥ w = 0 := by
    have h5 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h6 : 0 < √l := Real.sqrt_pos.2 hl
    nlinarith
  have h7 : w = 0 := dotProduct_self_eq_zero.1 h4
  rwa [hw, sub_eq_zero] at h7

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- A point with small coordinates is in the near region. -/
theorem mem_region_of_abs_frame_le (hM : D.F.M.PosSemidef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hl : ∀ i, 0 < D.eig i)
    (ht : 0 < D.timeLength) {r : ℝ} (hr : 0 < r) {x : Vec 4}
    (h : ∀ i, |vecDot (D.e i) (x - D.x₀)| ≤ r * (D.timeLength * √(D.eig i)) / 4) :
    x ∈ D.region r := by
  set c : Fin 4 → ℝ := fun i => vecDot (D.e i) (x - D.x₀) with hc
  set d : Fin 4 → ℝ := fun i => r * (D.timeLength * √(D.eig i)) with hd
  have hd0 : ∀ i, 0 < d i := fun i =>
    mul_pos hr (mul_pos ht (Real.sqrt_pos.2 (hl i)))
  set w : Vec 4 := ∑ i, (c i / d i) • D.e i with hw
  refine ⟨w, ?_, ?_⟩
  · have hww : vecNormSq w = ∑ i, (c i / d i) ^ 2 := by
      have h1 : ∀ i, vecDot (D.e i) w = c i / d i := fun i => by
        rw [vecDot_eq_dotProduct, hw, dotProduct_sum]
        simp only [dotProduct_smul, smul_eq_mul, ← vecDot_eq_dotProduct, ho, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [vecNormSq, vecDot_eq_dotProduct]
      nth_rewrite 2 [hw]
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, ← vecDot_eq_dotProduct, h1 i, sq]
    have h2 : ∀ i, (c i / d i) ^ 2 ≤ (1 / 4) ^ 2 := by
      intro i
      have h3 : |c i / d i| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos (hd0 i), div_le_iff₀ (hd0 i)]
        exact (h i).trans_eq (by rw [hd]; ring)
      exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
    calc vecNormSq w = ∑ i, (c i / d i) ^ 2 := hww
      _ ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => h2 i
      _ < 1 := by norm_num
  · have h1 : ((r * D.timeLength) • D.F.A) *ᵥ w = x - D.x₀ := by
      rw [hw, mulVec_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_frame_smul ho (x - D.x₀))
      have hA : D.F.A *ᵥ D.e i = √(D.eig i) • D.e i :=
        psdSqrt_mulVec_eigen hM (hl i) (he i)
      rw [mulVec_smul, smul_mulVec, hA, smul_smul, smul_smul]
      congr 1
      have h2 : r * D.timeLength * √(D.eig i) = d i := by rw [hd]; ring
      rw [mul_assoc (c i / d i), h2]
      exact div_mul_cancel₀ _ (hd0 i).ne'
    rw [h1, add_sub_cancel]

/-- The terminals of a cell have coordinates close to those of the cell. -/
theorem abs_frame_glue_sub_le (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    {n : ℕ} (z : Fin 4 → ℤ) (a : Terminal 4 n) (i : Fin 4) :
    |vecDot (e i) ((glue z a).point - intVec z)| ≤ 2 := by
  refine (abs_frame_le_two_mul_norm ho i _).trans ?_
  have h := WalkW5.norm_glue_point_sub_le z a
  linarith

/-- The integer point next to `a v`. -/
noncomputable def shiftVec (v : Vec 4) (a : ℕ) : Fin 4 → ℤ := fun i => round ((a : ℝ) * v i)

theorem abs_frame_shiftVec_sub_le (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (v : Vec 4) (a : ℕ) (i : Fin 4) :
    |vecDot (e i) (intVec (shiftVec v a) - (a : ℝ) • v)| ≤ 1 := by
  refine (abs_frame_le_two_mul_norm ho i _).trans ?_
  have h : ‖intVec (shiftVec v a) - (a : ℝ) • v‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_sub_comm]
    exact abs_sub_round _
  linarith

end HDHC.ExtF

end
