module

public import HDHC.Proofs.Exterior.NearRadius
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Walk.ObservationDifference.Summation

/-!
# Lengths in the frame of the eigenvectors of `M_U`

The data lie close to `x₀`, and a terminal outside `x₀ + 2 U^{2τ} 𝓑` belongs to a cell outside `x₀ +
(U^τ/2) 𝓑`.
-/

@[expose] public section

open Matrix

namespace HDHC.ExtG

variable {e : Fin 4 → Vec 4}

/-- An orthonormal family of four vectors is a basis: inner products are read in its
coordinates. -/
theorem frame_dot (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) (v w : Vec 4) :
    v ⬝ᵥ w = ∑ i, vecDot (e i) v * vecDot (e i) w := by
  set E : Mat 4 := Matrix.of e with hE
  have h1 : E * Eᵀ = 1 := by
    ext i j
    rw [one_apply]
    exact ho i j
  have h2 : Eᵀ * E = 1 := mul_eq_one_comm.1 h1
  have h3 : v ⬝ᵥ w = (E *ᵥ v) ⬝ᵥ (E *ᵥ w) := by
    rw [← vecMul_transpose E v, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec]
  rw [h3]
  rfl

/-- The quadratic form of a matrix with the eigenvectors `e i` is at least the least eigenvalue
times the squared length. -/
theorem le_form_of_frame (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) {M : Mat 4}
    (hM : Mᵀ = M) {ev : Fin 4 → ℝ} (he : ∀ i, M *ᵥ e i = ev i • e i) {L : ℝ} (hL : ∀ i, L ≤ ev i)
    (v : Vec 4) : L * vecNormSq v ≤ v ⬝ᵥ (M *ᵥ v) := by
  have hc : ∀ i, vecDot (e i) (M *ᵥ v) = ev i * vecDot (e i) v := fun i => by
    rw [vecDot_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose, hM, he i, smul_dotProduct,
      smul_eq_mul, ← vecDot_eq_dotProduct]
  rw [vecNormSq, vecDot_eq_dotProduct, frame_dot ho v v, frame_dot ho v (M *ᵥ v), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc i]
  nlinarith [mul_le_mul_of_nonneg_right (hL i) (mul_self_nonneg (vecDot (e i) v))]

/-- A vector with small coordinates in the frame is short. -/
theorem norm_le_of_frame (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) {v : Vec 4}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |vecDot (e i) v| ≤ B) : ‖v‖ ≤ 2 * B := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 : ∑ i, v i * v i ≤ (2 * B) ^ 2 := by
    change v ⬝ᵥ v ≤ _
    rw [frame_dot ho]
    refine (Finset.sum_le_sum (g := fun _ => B * B) fun i _ => ?_).trans_eq ?_
    · rw [← abs_mul_abs_self (vecDot (e i) v)]
      exact mul_le_mul (h i) (h i) (abs_nonneg _) hB
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have h2 : v j * v j ≤ ∑ i, v i * v i :=
    Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq (by rw [sq]; exact h2.trans h1) (by positivity)

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- If the cell of a terminal lies in `x₀ + (U^τ/2) 𝓑`, then the terminal lies in
`x₀ + 2 U^{2τ} 𝓑`. -/
theorem point_mem_region (hM : D.F.M.PosDef)
    (ho : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (he : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i) (hU : 1 ≤ D.F.U) {κ : ℝ} (hκ : 0 < κ)
    (heig : ∀ i, κ⁻¹ * √D.F.U ≤ D.timeLength * √(D.eig i)) (hκU : 8 * κ ^ 2 ≤ D.F.U)
    (x : Contact 4 n) (hz : intVec x.1 ∈ D.region (D.F.U ^ Exterior.tau / 2)) :
    x.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) := by
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU
  have hlow : 0 < κ⁻¹ * √D.F.U := mul_pos (inv_pos.2 hκ) (Real.sqrt_pos.2 hU0)
  have htl : 0 < D.timeLength :=
    pos_of_mul_pos_left (hlow.trans_le (heig 0)) (Real.sqrt_nonneg _)
  have hsym : (D.F.M)ᵀ = D.F.M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hquad : ∀ v : Vec 4, vecNormSq (D.F.A *ᵥ v) = v ⬝ᵥ (D.F.M *ᵥ v) := fun v =>
    CompactK1.vecNormSq_psdSqrt hM.posSemidef v
  have hinj : Function.Injective (D.F.A).mulVec := by
    intro v w h
    by_contra hne
    have h0 : D.F.A *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
    have h1 := hM.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [star_trivial, ← hquad, h0] at h1
    simp [vecNormSq, vecDot] at h1
  set a : Vec 4 := x.point - intVec x.1 with ha
  obtain ⟨w', hw'⟩ := mulVec_surjective_iff_isUnit.2 (mulVec_injective_iff_isUnit.1 hinj)
    (D.timeLength⁻¹ • a)
  have ha4 : vecNormSq a ≤ 4 := by
    have h1 := Change.norm_point_sub_le x
    have h2 : ∀ i, a i * a i ≤ 1 := fun i => by
      have h3 : |a i| ≤ 1 := (norm_le_pi_norm a i).trans h1
      rw [← abs_mul_abs_self]
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h3
    rw [vecNormSq, vecDot]
    refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
    simp
  have hw'n : vecNormSq w' ≤ 1 / 2 := by
    have hL : ∀ i, (κ⁻¹ * √D.F.U / D.timeLength) ^ 2 ≤ D.eig i := fun i => by
      have h1 : κ⁻¹ * √D.F.U / D.timeLength ≤ √(D.eig i) := by
        rw [div_le_iff₀ htl, mul_comm (√(D.eig i))]
        exact heig i
      have h2 : 0 < √(D.eig i) := (div_pos hlow htl).trans_le h1
      refine (pow_le_pow_left₀ (div_pos hlow htl).le h1 2).trans_eq ?_
      exact Real.sq_sqrt (Real.sqrt_pos.1 h2).le
    have h1 := le_form_of_frame ho hsym he hL w'
    have h2 : vecNormSq (D.F.A *ᵥ w') = (D.timeLength⁻¹) ^ 2 * vecNormSq a := by
      rw [hw']
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hquad, h2] at h1
    have h3 : (κ⁻¹ * √D.F.U / D.timeLength) ^ 2 = D.timeLength⁻¹ ^ 2 * (D.F.U / κ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hU0.le]
      field_simp
    rw [h3, mul_assoc] at h1
    have h4 := le_of_mul_le_mul_left h1 (pow_pos (inv_pos.2 htl) 2)
    have h5 : D.F.U * vecNormSq w' ≤ κ ^ 2 * vecNormSq a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hκ 2)] at h4
      linarith
    have h6 : D.F.U * vecNormSq w' ≤ D.F.U * (1 / 2) := by
      refine h5.trans ((mul_le_mul_of_nonneg_left ha4 (sq_nonneg _)).trans ?_)
      linarith
    exact le_of_mul_le_mul_left h6 hU0
  obtain ⟨w, hw, hxw⟩ := hz
  set T : ℝ := D.F.U ^ Exterior.tau with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hU (by norm_num [Exterior.tau, Exterior.alp])
  have hT2 : D.F.U ^ (2 * Exterior.tau) = T ^ 2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le, mul_comm]
    norm_num
  have hR : 0 < 2 * T ^ 2 := by positivity
  refine ⟨(2 * T ^ 2)⁻¹ • ((T / 2) • w + w'), ?_, ?_⟩
  · have h1 : vecNormSq ((T / 2) • w + w') ≤
        2 * ((T / 2) ^ 2 * vecNormSq w) + 2 * vecNormSq w' := by
      simp only [vecNormSq, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (T / 2 * w i - w' i)]
    have h2 : vecNormSq ((2 * T ^ 2)⁻¹ • ((T / 2) • w + w')) =
        vecNormSq ((T / 2) • w + w') / (2 * T ^ 2) ^ 2 := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, div_lt_one (pow_pos hR 2)]
    have h3 : (T / 2) ^ 2 * vecNormSq w ≤ (T / 2) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hw.le (sq_nonneg _)
    have h4 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
    nlinarith [h1, h3, hw'n, h4, mul_le_mul h4 h4 zero_le_one (sq_nonneg T)]
  · have h1 : D.timeLength • (D.F.A *ᵥ w') = a := by
      rw [hw', smul_smul, mul_inv_cancel₀ htl.ne', one_smul]
    have h2 : x.point = D.x₀ + ((T / 2 * D.timeLength) • D.F.A) *ᵥ w + a := by
      rw [← hxw, ha]
      abel
    have h3 : ((2 * D.F.U ^ (2 * Exterior.tau) * D.timeLength) • D.F.A) *ᵥ
        ((2 * T ^ 2)⁻¹ • ((T / 2) • w + w')) =
        D.timeLength • (D.F.A *ᵥ ((T / 2) • w + w')) := by
      rw [hT2, smul_mulVec, mulVec_smul, smul_smul]
      congr 1
      field_simp
    rw [h2, h3, mulVec_add, mulVec_smul, smul_add, h1, smul_mulVec, smul_smul, add_assoc,
      mul_comm D.timeLength]

end HDHC.ExtG
