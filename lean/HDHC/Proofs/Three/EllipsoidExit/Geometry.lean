module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.SanityLinear
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Boxes in an eigenbasis, the cells they meet, and the ellipsoids that contain them

Helpers of `HDHC.EllipsoidExit.Stmt`.
-/

public section

open Matrix
open scoped ENNReal

namespace HDHC.H4

variable {d : ℕ}

theorem vecNormSq_eq_sum_sq (x : Vec d) : vecNormSq x = ∑ i, x i ^ 2 := by
  simp [vecNormSq, vecDot, sq]

theorem sq_le_vecNormSq (x : Vec d) (i : Fin d) : x i ^ 2 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem abs_le_of_vecNormSq_le {x : Vec d} {r : ℝ} (hr : 0 ≤ r) (h : vecNormSq x ≤ r ^ 2)
    (i : Fin d) : |x i| ≤ r :=
  abs_le_of_sq_le_sq ((sq_le_vecNormSq x i).trans h) hr

/-- A vector whose entries are at most `r` in absolute value has square norm at most `d r²`. -/
theorem vecNormSq_le_of_abs_le {x : Vec d} {r : ℝ} (h : ∀ i, |x i| ≤ r) :
    vecNormSq x ≤ d * r ^ 2 := by
  rw [vecNormSq_eq_sum_sq]
  refine (Finset.sum_le_card_nsmul _ _ (r ^ 2) fun i _ => ?_).trans_eq (by simp)
  have h0 : 0 ≤ r := (abs_nonneg _).trans (h i)
  exact sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2

theorem vecNormSq_mulVec_of_orthogonal {O : Mat d} (hO : Oᵀ * O = 1) (v : Vec d) :
    vecNormSq (O *ᵥ v) = vecNormSq v := by
  change (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]

/-- A symmetric positive semidefinite matrix has an orthonormal eigenbasis, with eigenvalues that
are not negative. -/
theorem exists_eigenbasis {A : Mat d} (hA : A.PosSemidef) :
    ∃ (O : Mat d) (a : Fin d → ℝ), IsEigenbasis A O a ∧ ∀ i, 0 ≤ a i := by
  refine ⟨(hA.isHermitian.eigenvectorUnitary : Mat d), hA.isHermitian.eigenvalues, ⟨?_, ?_⟩,
    hA.eigenvalues_nonneg⟩
  · have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have h := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h

variable {A O : Mat d} {a : Fin d → ℝ}

theorem eig_mul_transpose (h : IsEigenbasis A O a) : O * Oᵀ = 1 :=
  mul_eq_one_comm.1 h.1

theorem eig_coords (h : IsEigenbasis A O a) (v : Vec d) :
    Oᵀ *ᵥ (A *ᵥ v) = fun i => a i * (Oᵀ *ᵥ v) i := by
  have e : Oᵀ * A = diagonal a * Oᵀ := by
    rw [h.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.1, Matrix.one_mul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec]
  funext i
  exact mulVec_diagonal _ _ _

/-- A lower bound for `S A` in all directions is one for every eigenvalue. -/
theorem eig_le_mul_of_radius (h : IsEigenbasis A O a) (ha : ∀ i, 0 ≤ a i) {S ρ : ℝ}
    (hS : 0 ≤ S) (hr : ∀ w : Vec d, ρ ^ 2 * vecNormSq w ≤ vecNormSq ((S • A) *ᵥ w))
    (i : Fin d) : ρ ≤ S * a i := by
  obtain ⟨w, hw⟩ : ∃ w : Vec d, w = O *ᵥ Pi.single i 1 := ⟨_, rfl⟩
  have h1 : vecNormSq w = 1 := by
    rw [hw, vecNormSq_mulVec_of_orthogonal h.1]
    simp [vecNormSq, vecDot, Pi.single_apply]
  have h2 : Oᵀ *ᵥ w = Pi.single i 1 := by rw [hw, mulVec_mulVec, h.1, one_mulVec]
  have hT : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose, eig_mul_transpose h]
  have h3 : vecNormSq ((S • A) *ᵥ w) = (S * a i) ^ 2 := by
    rw [← vecNormSq_mulVec_of_orthogonal hT, smul_mulVec, mulVec_smul, eig_coords h, h2,
      vecNormSq_eq_sum_sq, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have h4 := hr w
  rw [h1, h3, mul_one] at h4
  exact (abs_le_of_sq_le_sq' h4 (mul_nonneg hS (ha i))).2

/-- The norm of `X w` is at most `opNorm X` times the norm of `w`. -/
theorem vecNormSq_mulVec_le (X : Mat d) (w : Vec d) :
    vecNormSq (X *ᵥ w) ≤ opNorm X ^ 2 * vecNormSq w := by
  rw [← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) X).le_opNorm (WithLp.toLp 2 w)
  rwa [toEuclideanCLM_toLp] at h

/-- Every eigenvalue is at most `opNorm (S A) / S`. -/
theorem eig_mul_le_opNorm (h : IsEigenbasis A O a) (S : ℝ) (i : Fin d) :
    S * a i ≤ opNorm (S • A) := by
  obtain ⟨w, hw⟩ : ∃ w : Vec d, w = O *ᵥ Pi.single i 1 := ⟨_, rfl⟩
  have h1 : vecNormSq w = 1 := by
    rw [hw, vecNormSq_mulVec_of_orthogonal h.1]
    simp [vecNormSq, vecDot, Pi.single_apply]
  have h2 : Oᵀ *ᵥ w = Pi.single i 1 := by rw [hw, mulVec_mulVec, h.1, one_mulVec]
  have h3 : (Oᵀ *ᵥ ((S • A) *ᵥ w)) i = S * a i := by
    rw [smul_mulVec, mulVec_smul, eig_coords h, h2]
    simp
  have hT : Oᵀᵀ * Oᵀ = 1 := by rw [transpose_transpose, eig_mul_transpose h]
  have h4 := vecNormSq_mulVec_le (S • A) w
  rw [h1, mul_one, ← vecNormSq_mulVec_of_orthogonal hT] at h4
  have h5 := (sq_le_vecNormSq _ i).trans h4
  rw [h3] at h5
  exact (abs_le_of_sq_le_sq' h5 (opNorm_nonneg _)).2

/-- The point `y₀` of a box with `y₀` in the frame coordinates. -/
theorem mem_frameBox_zero {ρ : Fin d → ℝ} {y : Vec d} :
    y ∈ frameBox O 0 ρ ↔ ∀ i, |(Oᵀ *ᵥ y) i| ≤ ρ i := by
  simp [frameBox]

/-- The cells that meet a box with half-sides at most `R` are near the origin. -/
theorem cellsMeeting_frameBox_subset (hO : O * Oᵀ = 1) {ρ : Fin d → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hρ : ∀ i, ρ i ≤ R) {N : ℕ} (hN : d * R + 1 ≤ N) :
    cellsMeeting (frameBox O 0 ρ) ⊆ (latticeBox N (0 : Fin d → ℤ) : Set (Fin d → ℤ)) := by
  rintro z ⟨y, hy, hz⟩
  have hd : ∀ i : Fin d, |(intVec z + y) i| ≤ d * R := by
    intro i
    have h1 : vecNormSq (intVec z + y) ≤ (d * R) ^ 2 := by
      have h2 : vecNormSq (Oᵀ *ᵥ (intVec z + y)) ≤ d * R ^ 2 :=
        vecNormSq_le_of_abs_le fun j => (mem_frameBox_zero.1 hz j).trans (hρ j)
      rw [vecNormSq_mulVec_of_orthogonal (by rw [transpose_transpose]; exact hO)] at h2
      refine h2.trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
      exact_mod_cast Nat.le_self_pow two_ne_zero d
    exact abs_le_of_vecNormSq_le (by positivity) h1 i
  have hb : ∀ i, |z i| ≤ (N : ℤ) := by
    intro i
    have h1 := abs_le.1 (hd i)
    have h2 := abs_le.1 (hy i)
    simp only [Pi.add_apply, intVec] at h1
    have h3 : |(z i : ℝ)| ≤ N := abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    exact_mod_cast h3
  simp only [latticeBox, Finset.coe_Icc, Set.mem_Icc, Pi.le_def, Pi.zero_apply, zero_sub,
    zero_add]
  exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩

/-- A box with half-sides at most `R` lies in the ball of radius `P` if `d R² < P²`. -/
theorem frameBox_subset_ball (hO : O * Oᵀ = 1) {ρ : Fin d → ℝ} {R P : ℝ} (hP : 0 < P)
    (hρ : ∀ i, ρ i ≤ R) (hRP : d * R ^ 2 < P ^ 2) :
    frameBox O 0 ρ ⊆ ellipsoid 0 (P • (1 : Mat d)) := by
  intro y hy
  refine ⟨P⁻¹ • y, ?_, ?_⟩
  · have h1 : vecNormSq (Oᵀ *ᵥ y) ≤ d * R ^ 2 :=
      vecNormSq_le_of_abs_le fun j => (mem_frameBox_zero.1 hy j).trans (hρ j)
    rw [vecNormSq_mulVec_of_orthogonal (by rw [transpose_transpose]; exact hO)] at h1
    have h2 : vecNormSq (P⁻¹ • y) = vecNormSq y / P ^ 2 := by
      simp only [vecNormSq_eq_sum_sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, inv_mul_eq_div]
    rw [h2, div_lt_one (pow_pos hP 2)]
    exact h1.trans_lt hRP
  · rw [smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hP.ne', one_smul, zero_add]

/-- A point with frame coordinates small against `λ a` lies in the ellipsoid `x₀ + λ A B(0,1)`, if
also the frame coordinates of `x₀` are small. -/
theorem eig_mem_ellipsoid (h : IsEigenbasis A O a) {lam : ℝ} (hl : 0 < lam)
    (ha : ∀ i, 0 < a i) {x₀ p : Vec d} {c₁ c₂ : ℝ} (hc : d * (c₁ + c₂) ^ 2 < 1)
    (hp : ∀ i, |(Oᵀ *ᵥ p) i| ≤ c₁ * (lam * a i))
    (hx : ∀ i, |(Oᵀ *ᵥ x₀) i| ≤ c₂ * (lam * a i)) : p ∈ ellipsoid x₀ (lam • A) := by
  obtain ⟨v, hv⟩ : ∃ v : Vec d, v = fun i => (Oᵀ *ᵥ (p - x₀)) i / (lam * a i) := ⟨_, rfl⟩
  have hne : ∀ i, lam * a i ≠ 0 := fun i => (mul_pos hl (ha i)).ne'
  have hb : ∀ i, |v i| ≤ c₁ + c₂ := by
    intro i
    have h0 := mul_pos hl (ha i)
    rw [hv]
    dsimp only
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, mulVec_sub, Pi.sub_apply, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hp i) (hx i))
  refine ⟨O *ᵥ v, ?_, ?_⟩
  · rw [vecNormSq_mulVec_of_orthogonal h.1]
    exact (vecNormSq_le_of_abs_le hb).trans_lt hc
  · have e : (lam • A) *ᵥ (O *ᵥ v) = p - x₀ := by
      have h1 : Oᵀ *ᵥ ((lam • A) *ᵥ (O *ᵥ v)) = Oᵀ *ᵥ (p - x₀) := by
        rw [smul_mulVec, mulVec_smul, eig_coords h, mulVec_mulVec v, h.1,
          one_mulVec]
        funext i
        have h2 := hne i
        rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hv]
        exact mul_div_cancel₀ _ h2
      have h3 := congrArg (O *ᵥ ·) h1
      rwa [mulVec_mulVec _ O, mulVec_mulVec (p - x₀) O, eig_mul_transpose h, one_mulVec,
        one_mulVec] at h3
    rw [e, add_sub_cancel]

end HDHC.H4
