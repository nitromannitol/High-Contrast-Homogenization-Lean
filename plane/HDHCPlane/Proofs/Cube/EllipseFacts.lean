import HDHC.Defs.SanityLinear
import HDHCPlane.Defs.Ellipse
import Homogenization.Geometry.ConvexDomain
import Mathlib.Analysis.Convex.PathConnected

/-!
# Elementary facts on the ellipses

Geometry of `E_r(y) = ellipse 𝐪 y r`, used by the dictionary with `HCPoly` (`Proofs/Dictionary`) and
by `DualEllipse.Stmt`. Nothing here refers to `HCPoly`.
-/

open MeasureTheory Matrix

namespace HDHC.Plane

noncomputable section

variable {s : Mat 2}

theorem P1.opNorm_inv_pos (hs : s.PosDef) : 0 < opNorm s⁻¹ := by
  have h : s⁻¹ ≠ 0 := by
    intro h0
    have h1 := hs.inv.diag_pos (i := 0)
    rw [h0] at h1
    simp at h1
  unfold opNorm
  exact norm_pos_iff.2 (by simpa using h)

theorem P1.isUnit_det_psdSqrt (hs : s.PosDef) : IsUnit (psdSqrt s).det := by
  have h : (psdSqrt s).det * (psdSqrt s).det = s.det := by
    rw [← det_mul, psdSqrt_mul_self hs.posSemidef]
  refine isUnit_iff_ne_zero.2 fun h0 => hs.det_pos.ne' ?_
  rw [← h, h0, mul_zero]

theorem P1.isUnit_det_shape (hs : s.PosDef) : IsUnit (shape s).det := by
  refine isUnit_iff_ne_zero.2 ?_
  rw [shape, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.2 (P1.opNorm_inv_pos hs)).ne')
    (P1.isUnit_det_psdSqrt hs).ne_zero

/-- `|𝐪⁻¹ x|² = x · s⁻¹ x / |s⁻¹|`. -/
theorem P1.gaugeSq_shape (hs : s.PosDef) (x : Vec 2) :
    gaugeSq (shape s) x = (opNorm s⁻¹)⁻¹ * vecDot x (matVecMul s⁻¹ x) := by
  have hc := P1.opNorm_inv_pos hs
  have hc' : √(opNorm s⁻¹) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  set S := psdSqrt s with hS
  have hSu : IsUnit S.det := P1.isUnit_det_psdSqrt hs
  have hq : (shape s)⁻¹ = (√(opNorm s⁻¹))⁻¹ • S⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [shape, ← hS, smul_mul_smul_comm, mul_nonsing_inv _ hSu, mul_inv_cancel₀ hc', one_smul]
  have hT : (S⁻¹)ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, hS, psdSqrt_transpose]
  have hSS : S⁻¹ * S⁻¹ = s⁻¹ := by
    rw [← Matrix.mul_inv_rev, hS, psdSqrt_mul_self hs.posSemidef]
  have h2 : (S⁻¹ *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ x) = x ⬝ᵥ (s⁻¹ *ᵥ x) := by
    rw [← hSS, ← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose, hT]
  have h3 : (√(opNorm s⁻¹))⁻¹ * (√(opNorm s⁻¹))⁻¹ = (opNorm s⁻¹)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le]
  rw [gaugeSq, hq]
  simp only [vecNormSq, vecDot_eq_dotProduct, matVecMul_eq_mulVec, smul_mulVec, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h2]
  rw [← mul_assoc, h3]

theorem P1.ellipse_shape_eq (hs : s.PosDef) (r : ℝ) :
    ellipse (shape s) 0 r = {x | vecDot x (matVecMul s⁻¹ x) < opNorm s⁻¹ * r ^ 2} := by
  ext x
  change gaugeSq (shape s) (x - 0) < r ^ 2 ↔ _
  rw [sub_zero, P1.gaugeSq_shape hs, inv_mul_lt_iff₀ (P1.opNorm_inv_pos hs)]
  rfl

theorem P1.symmPart_eq_of_posDef (hs : s.PosDef) : symmPart s = s := by
  ext i j
  have h : s j i = s i j := by simpa using hs.isHermitian.apply i j
  simp [symmPart, h]

/-! ## `E_r(y)` is an open convex set -/

theorem P1.isOpen_ellipse (q : Mat 2) (y : Vec 2) (r : ℝ) : IsOpen (ellipse q y r) := by
  have h : Continuous fun x : Vec 2 => gaugeSq q (x - y) := by
    unfold gaugeSq vecNormSq vecDot matVecMul
    fun_prop
  exact isOpen_lt h continuous_const

theorem P1.measurableSet_ellipse (q : Mat 2) (y : Vec 2) (r : ℝ) :
    MeasurableSet (ellipse q y r) :=
  (P1.isOpen_ellipse q y r).measurableSet

theorem P1.zero_mem_ellipse (q : Mat 2) {r : ℝ} (hr : 0 < r) : (0 : Vec 2) ∈ ellipse q 0 r := by
  change gaugeSq q (0 - 0) < r ^ 2
  simpa [gaugeSq, vecNormSq, vecDot, matVecMul] using pow_pos hr 2

/-- `|𝐪⁻¹ x|` is the Euclidean norm of `𝐪⁻¹ x`. -/
theorem P3.gaugeSq_eq_norm_sq (q : Mat 2) (x : Vec 2) :
    gaugeSq q x = ‖WithLp.toLp 2 (q⁻¹ *ᵥ x)‖ ^ 2 := by
  rw [norm_toLp_sq]
  rfl

theorem P3.mem_ellipse_iff (q : Mat 2) (y x : Vec 2) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ ellipse q y r ↔ ‖WithLp.toLp 2 (q⁻¹ *ᵥ (x - y))‖ < r := by
  change gaugeSq q (x - y) < r ^ 2 ↔ _
  rw [P3.gaugeSq_eq_norm_sq, pow_lt_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]

theorem P1.convex_ellipse (q : Mat 2) (r : ℝ) : Convex ℝ (ellipse q 0 r) := by
  let L : Vec 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Vec 2)).symm.toLinearMap ∘ₗ Matrix.mulVecLin q⁻¹
  have h : ellipse q 0 r = L ⁻¹' Metric.ball 0 |r| := by
    ext x
    rw [Set.mem_preimage, mem_ball_zero_iff]
    change gaugeSq q (x - 0) < r ^ 2 ↔ ‖WithLp.toLp 2 (q⁻¹ *ᵥ x)‖ < |r|
    rw [sub_zero, P3.gaugeSq_eq_norm_sq, ← sq_abs r,
      pow_lt_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero]
  rw [h]
  exact (convex_ball _ _).linear_preimage L

/-! ## Boundedness -/

/-- The coordinates of `x` are bounded by `|𝐪⁻¹ x|`, up to the entries of `𝐪`. -/
theorem P3.isBounded_ellipse_of_isUnit {q : Mat 2} (hq : IsUnit q.det) (y : Vec 2) (r : ℝ) :
    Bornology.IsBounded (ellipse q y r) := by
  have hb : Bornology.IsBounded ((fun z : Vec 2 => y + q *ᵥ z) '' Metric.closedBall 0 |r|) := by
    have hc : Continuous fun z : Vec 2 => y + q *ᵥ z := by
      unfold mulVec dotProduct
      fun_prop
    exact ((isCompact_closedBall (0 : Vec 2) |r|).image hc).isBounded
  refine hb.subset fun x hx => ⟨q⁻¹ *ᵥ (x - y), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
    intro i
    have h : vecNormSq (q⁻¹ *ᵥ (x - y)) < r ^ 2 := hx
    have hi : (q⁻¹ *ᵥ (x - y)) i ^ 2 ≤ vecNormSq (q⁻¹ *ᵥ (x - y)) := by
      rw [sq]
      exact Finset.single_le_sum (f := fun j => (q⁻¹ *ᵥ (x - y)) j * (q⁻¹ *ᵥ (x - y)) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact sq_le_sq.1 (hi.trans h.le)
  · change y + q *ᵥ (q⁻¹ *ᵥ (x - y)) = x
    rw [mulVec_mulVec, mul_nonsing_inv _ hq, one_mulVec, add_sub_cancel]

theorem P1.isBounded_ellipse (hs : s.PosDef) (r : ℝ) :
    Bornology.IsBounded (ellipse (shape s) 0 r) :=
  P3.isBounded_ellipse_of_isUnit (P1.isUnit_det_shape hs) 0 r

theorem P1.isOpenBoundedConvexDomain_ellipse (hs : s.PosDef) (r : ℝ) :
    Homogenization.IsOpenBoundedConvexDomain (ellipse (shape s) 0 r) :=
  ⟨P1.isOpen_ellipse _ _ _,
    Homogenization.Bornology.IsBounded.isBoundedDomain (P1.isBounded_ellipse hs r),
    P1.convex_ellipse _ _⟩

/-! ## Comparison with the discs, for `I ≤ 𝐪 ≤ Λ I` -/

theorem P3.isUnit_det_of_isShape {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) : IsUnit q.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h := hq.one_le (x - y)
  rw [matVecMul_eq_mulVec, mulVec_sub, sub_eq_zero.2 hxy, vecDot_eq_dotProduct,
    dotProduct_zero] at h
  exact sub_eq_zero.1 (vecNormSq_eq_zero.1 (le_antisymm h (vecNormSq_nonneg _)))

private theorem norm_le_norm_mulVec {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) (z : Vec 2) :
    ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 (q *ᵥ z)‖ := by
  have h1 : vecDot z (matVecMul q z) =
      inner ℝ (WithLp.toLp 2 z) (WithLp.toLp 2 (q *ᵥ z)) := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    rfl
  have h2 := hq.one_le z
  rw [← norm_toLp_sq, h1] at h2
  have h3 := h2.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (WithLp.toLp 2 z)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [sq] at h3
    exact le_of_mul_le_mul_left h3 h0

/-- `|𝐪⁻¹ x| ≤ |x|`. -/
theorem P3.norm_inv_mulVec_le {q : Mat 2} {Λ : ℝ} (hq : IsShape q Λ) (x : Vec 2) :
    ‖WithLp.toLp 2 (q⁻¹ *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  refine (norm_le_norm_mulVec hq _).trans (le_of_eq ?_)
  rw [mulVec_mulVec, mul_nonsing_inv _ (P3.isUnit_det_of_isShape hq), one_mulVec]

/-- `E_r(y)` with `I ≤ 𝐪 ≤ Λ I` lies in the square of side `2 Λ r` about `y`. -/
theorem P3.abs_sub_le_of_mem_ellipse {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hΛ : 0 ≤ Λ)
    (hr : 0 ≤ r) {y x : Vec 2} (hx : x ∈ ellipse q y r) (i : Fin 2) : |x i - y i| ≤ Λ * r := by
  set z := q⁻¹ *ᵥ (x - y) with hz
  have hz' : q *ᵥ z = x - y := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ (P3.isUnit_det_of_isShape hq), one_mulVec]
  have hsymm : ∀ v w : Vec 2, v ⬝ᵥ (q *ᵥ w) = w ⬝ᵥ (q *ᵥ v) := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hq.isSymm, dotProduct_comm]
  -- `|𝐪 z|² ≤ Λ² |z|²`, from the Cauchy-Schwarz inequality for the form `𝐪`
  have hkey : vecNormSq (q *ᵥ z) ≤ Λ ^ 2 * vecNormSq z := by
    set w := q *ᵥ z with hw
    have hpos : ∀ v : Vec 2, 0 ≤ v ⬝ᵥ (q *ᵥ v) := fun v =>
      (vecNormSq_nonneg v).trans (hq.one_le v)
    have hcs : ∀ t : ℝ, 0 ≤ (z ⬝ᵥ (q *ᵥ z)) * (t * t) + (2 * (w ⬝ᵥ (q *ᵥ z))) * t +
        w ⬝ᵥ (q *ᵥ w) := by
      intro t
      have h := hpos (w + t • z)
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hsymm z w] at h
      linarith
    have hd := discrim_le_zero hcs
    rw [discrim, ← hw] at hd
    have h1 : w ⬝ᵥ (q *ᵥ w) ≤ Λ * vecNormSq w := hq.le w
    have h2 : z ⬝ᵥ (q *ᵥ z) ≤ Λ * vecNormSq z := hq.le z
    have h3 : w ⬝ᵥ w = vecNormSq w := rfl
    rw [h3] at hd
    have h4 : vecNormSq w * vecNormSq w ≤ (Λ * vecNormSq z) * (Λ * vecNormSq w) := by
      have h5 := mul_le_mul h2 h1 (hpos w) (mul_nonneg hΛ (vecNormSq_nonneg z))
      nlinarith
    rcases (vecNormSq_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    · refine le_of_mul_le_mul_right ?_ h0
      linarith [h4, show (Λ * vecNormSq z) * (Λ * vecNormSq w) =
        Λ ^ 2 * vecNormSq z * vecNormSq w by ring]
  have hzr : vecNormSq z ≤ r ^ 2 := le_of_lt hx
  have hfin : vecNormSq (x - y) ≤ (Λ * r) ^ 2 := by
    rw [← hz', mul_pow]
    exact hkey.trans (mul_le_mul_of_nonneg_left hzr (sq_nonneg _))
  have hi : (x i - y i) ^ 2 ≤ vecNormSq (x - y) := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (hi.trans hfin) (mul_nonneg hΛ hr)

end

end HDHC.Plane
