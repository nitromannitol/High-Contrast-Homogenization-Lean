module

public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Three.UnitTestVariance.Exit
public import HDHC.Defs.SanityLinear
public import HDHC.Defs.SanityField

/-!
# The data of a unit test as seen from the starts of the walk

Helpers for node AC18d(2). The cells of the data are near the centre, and the slope `p · (y - x₀)`
at a start is bounded: by the energy of the slope times the radius of the ellipsoid where the path
reaches the data without leaving the ellipsoid of its start, and by the distance of the cell in
general.
-/

public section

open Matrix
open scoped ENNReal

namespace HDHC.H5

open HDHC.CompactK2

variable {d n : ℕ}

private theorem nn (v : Vec d) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_eq_eLen_sq]
  positivity

theorem vecNormSq_le_of_abs_le (v : Vec d) {B : ℝ} (h : ∀ i, |v i| ≤ B) :
    vecNormSq v ≤ d * B ^ 2 := by
  have h1 : ∀ i ∈ Finset.univ, v i * v i ≤ B ^ 2 := fun i _ => by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem eLen_le_of_abs_le (hd : 1 ≤ d) (v : Vec d) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |v i| ≤ B) :
    eLen v ≤ d * B := by
  refine (eLen_le_iff (mul_nonneg (Nat.cast_nonneg d) hB)).2
    ((vecNormSq_le_of_abs_le v h).trans ?_)
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) (sq_nonneg _)

theorem eLen_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (v : Vec d) : eLen (r • v) = r * eLen v := by
  simp only [eLen, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hr]

theorem abs_point_sub_cell (y : Contact d n) (i : Fin d) :
    |y.point i - (y.1 i : ℝ)| ≤ 1 / 2 := by
  have h := (⟨y.2.1, true, y.2.2⟩ : Terminal d n).point_mem i
  refine le_of_eq_of_le (congrArg _ ?_) h
  simp [Contact.point, intVec]

/-- The bounds for the matrix of a level as bounds for lengths. -/
theorem eLen_level {A : Mat d} (hA : A.det ≠ 0) {κ U : ℝ} (hκ : 1 ≤ κ) (hU : 0 ≤ U)
    (h1 : ∀ a, vecNormSq a ≤ κ * vecNormSq (A *ᵥ a))
    (h2 : ∀ a, vecNormSq (A *ᵥ a) ≤ κ * U * vecNormSq a) :
    (∀ v : Vec d, eLen (A⁻¹ *ᵥ v) ≤ κ * eLen v) ∧
      ∀ v : Vec d, eLen (A *ᵥ v) ≤ κ * √U * eLen v := by
  have hκ0 : 0 ≤ κ := by linarith
  have hsq : κ ≤ κ ^ 2 := le_self_pow₀ hκ two_ne_zero
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine (eLen_le_iff (mul_nonneg hκ0 (eLen_nonneg v))).2 ?_
    have h := h1 (A⁻¹ *ᵥ v)
    rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec] at h
    rw [mul_pow, ← vecNormSq_eq_eLen_sq]
    refine h.trans (mul_le_mul_of_nonneg_right hsq ?_)
    rw [vecNormSq_eq_eLen_sq]
    positivity
  · refine (eLen_le_iff (mul_nonneg (mul_nonneg hκ0 (Real.sqrt_nonneg _))
      (eLen_nonneg v))).2 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hU, ← vecNormSq_eq_eLen_sq]
    refine (h2 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hU) ?_)
    rw [vecNormSq_eq_eLen_sq]
    positivity

/-- The cells with a nonzero weight are at distance at most the length from the centre. -/
theorem eLen_inv_le_of_weight_ne {A : Mat d} (hA : A.det ≠ 0) {l : ℝ} (hl : 0 < l)
    {χ : Vec d → ℝ} (hχ : tsupport χ ⊆ ellipsoid 0 1) {v : Vec d}
    (h : χ ((l • A)⁻¹ *ᵥ v) ≠ 0) : eLen (A⁻¹ *ᵥ v) ≤ l := by
  set w : Vec d := (l • A)⁻¹ *ᵥ v with hw
  have hdet : IsUnit (l • A).det := by
    rw [det_smul]
    exact (mul_ne_zero (pow_ne_zero _ hl.ne') hA).isUnit
  have h1 : (l • A) *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h2 : A⁻¹ *ᵥ v = l • w := by
    rw [← h1, smul_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hA.isUnit,
      one_mulVec]
  obtain ⟨u, hu, hwu⟩ := hχ (subset_tsupport _ h)
  have h3 : w = u := by rw [hwu, zero_add, one_mulVec]
  have h4 : eLen w ≤ 1 := by
    refine (eLen_le_iff zero_le_one).2 ?_
    rw [h3, one_pow]
    exact hu.le
  rw [h2, eLen_smul_of_nonneg hl.le]
  exact mul_le_of_le_one_right hl.le h4

/-- The cell of a point near the centre is near the cell of the centre. -/
theorem abs_cell_sub_floor_le {x₀ x : Vec d} {z : Fin d → ℤ} {B r : ℝ} (hx : eLen (x₀ - x) ≤ B)
    (hz : ∀ i, |x i - (z i : ℝ)| ≤ r) (i : Fin d) :
    (((z i - ⌊x₀ i⌋).natAbs : ℕ) : ℝ) ≤ B + r + 1 := by
  have h1 : |x₀ i - x i| ≤ B := (abs_apply_le_eLen (x₀ - x) i).trans hx
  have h2 : |x₀ i - (⌊x₀ i⌋ : ℝ)| ≤ 1 := by
    have h3 := Int.floor_le (x₀ i)
    have h4 := Int.lt_floor_add_one (x₀ i)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have h5 := abs_sub_le (z i : ℝ) (x i) (x₀ i)
  have h6 := abs_sub_le (z i : ℝ) (x₀ i) (⌊x₀ i⌋ : ℝ)
  rw [abs_sub_comm (z i : ℝ) (x i), abs_sub_comm (x i) (x₀ i)] at h5
  have h7 : |(z i : ℝ) - ⌊x₀ i⌋| ≤ B + r + 1 := by linarith [hz i]
  rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

theorem sq_slope_le (hd : 1 ≤ d) (p x₀ : Vec d) {M : ℝ} (hM : vecNormSq p ≤ M) (y : Contact d n) :
    vecDot p (y.point - x₀) ^ 2 ≤
      M * (2 * d) ^ 2 * (1 + (latticeSize (y.1 - fun i => ⌊x₀ i⌋) : ℝ)) ^ 2 := by
  set N : ℝ := (latticeSize (y.1 - fun i => ⌊x₀ i⌋) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := (nn _).trans hM
  have h1 : ∀ i, |(y.point - x₀) i| ≤ 2 * (1 + N) := fun i => by
    have h2 := abs_point_sub_cell y i
    have h3 : |(y.1 i : ℝ) - (⌊x₀ i⌋ : ℝ)| ≤ N := by
      have h4 : ((y.1 - fun i => ⌊x₀ i⌋) i).natAbs ≤ latticeSize (y.1 - fun i => ⌊x₀ i⌋) :=
        Finset.le_sup (f := fun i => ((y.1 - fun i => ⌊x₀ i⌋) i).natAbs) (Finset.mem_univ i)
      have h5 : ((((y.1 - fun i => ⌊x₀ i⌋) i).natAbs : ℕ) : ℝ) ≤ N := by
        rw [hN]
        exact_mod_cast h4
      rwa [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub] at h5
    have h6 : |x₀ i - (⌊x₀ i⌋ : ℝ)| ≤ 1 := by
      have h7 := Int.floor_le (x₀ i)
      have h8 := Int.lt_floor_add_one (x₀ i)
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have h9 := abs_sub_le (y.point i) (y.1 i : ℝ) (x₀ i)
    have h10 := abs_sub_le (y.1 i : ℝ) (⌊x₀ i⌋ : ℝ) (x₀ i)
    rw [abs_sub_comm (⌊x₀ i⌋ : ℝ)] at h10
    rw [Pi.sub_apply]
    linarith
  have h11 := vecNormSq_le_of_abs_le _ h1
  refine (vecDot_sq_le p _).trans ((mul_le_mul hM h11 (nn _) hM0).trans ?_)
  have h12 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h13 : (d : ℝ) * (2 * (1 + N)) ^ 2 ≤ (2 * d) ^ 2 * (1 + N) ^ 2 := by
    have h14 : (d : ℝ) ≤ d ^ 2 := le_self_pow₀ h12 two_ne_zero
    refine (mul_le_mul_of_nonneg_right h14 (sq_nonneg _)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left h13 hM0).trans_eq ?_
  ring

/-- A path that reaches the data without leaving the ellipsoid of radius `ρ` of its start: the start
is near the centre, and the slope there is at most the energy of the slope times the radius. -/
theorem sq_slope_inside (hd : 1 ≤ d) {A : Mat d} (hA : A.det ≠ 0) (hsym : Aᵀ = A) {κ U l ρ : ℝ}
    (hκ : 1 ≤ κ) (hρ : 1 ≤ ρ) (hlρ : l ≤ ρ)
    (hAinv : ∀ v : Vec d, eLen (A⁻¹ *ᵥ v) ≤ κ * eLen v)
    (hAv : ∀ v : Vec d, eLen (A *ᵥ v) ≤ κ * √U * eLen v)
    {Sp : Finset (Fin d → ℤ)} {x₀ : Vec d}
    (hSp : ∀ z ∈ Sp, eLen (A⁻¹ *ᵥ (x₀ - intVec z)) ≤ l) (p : Vec d) {M : ℝ}
    (hM : vecNormSq (A *ᵥ p) ≤ M) {y : Contact d n}
    {w : List (WalkStep (Fin d → ℤ) (Contact d n))} (hreach : Reaches Sp y w)
    (hstay : ¬Leaves (ρ • A) y w) :
    vecDot p (y.point - x₀) ^ 2 ≤ M * ((2 * d + 2) * κ * ρ) ^ 2 ∧
      eLen (y.point - x₀) ≤ κ * √U * ((2 * d + 2) * κ * ρ) := by
  obtain ⟨v, hv, z, hz, hvz⟩ := hreach
  have hin : Contact.point v ∈ ellipsoid (Contact.point y) (ρ • A) := by
    by_contra h
    exact hstay ⟨v, hv, h⟩
  have hρ0 : 0 ≤ ρ := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have h1 : eLen (A⁻¹ *ᵥ (v.point - y.point)) ≤ ρ := by
    obtain ⟨u, hu, huv⟩ := hin
    have h2 : A⁻¹ *ᵥ (v.point - y.point) = ρ • u := by
      rw [huv, add_sub_cancel_left, smul_mulVec, mulVec_smul, mulVec_mulVec,
        nonsing_inv_mul _ hA.isUnit, one_mulVec]
    have h3 : eLen u ≤ 1 := by
      refine (eLen_le_iff zero_le_one).2 ?_
      rw [one_pow]
      exact hu.le
    rw [h2, eLen_smul_of_nonneg hρ0]
    exact mul_le_of_le_one_right hρ0 h3
  have h5 : eLen (v.point - intVec z) ≤ d * (3 / 2) := by
    refine eLen_le_of_abs_le hd _ (by norm_num) fun i => ?_
    have h6 := abs_point_sub_cell v i
    have h7 : |(v.1 i : ℝ) - z i| ≤ 1 := by exact_mod_cast hvz i
    have h8 := abs_sub_le (v.point i) (v.1 i : ℝ) (z i : ℝ)
    change |v.point i - (z i : ℝ)| ≤ _
    linarith
  have h9 : eLen (A⁻¹ *ᵥ (y.point - x₀)) ≤ (2 * d + 2) * κ * ρ := by
    have h10 : A⁻¹ *ᵥ (y.point - x₀) = -(A⁻¹ *ᵥ (v.point - y.point)) +
        A⁻¹ *ᵥ (v.point - intVec z) + -(A⁻¹ *ᵥ (x₀ - intVec z)) := by
      simp only [mulVec_sub]
      abel
    have hneg : ∀ u : Vec d, eLen (-u) = eLen u := fun u => by
      simp only [eLen, WithLp.toLp_neg, norm_neg]
    rw [h10]
    refine (eLen_add_le _ _).trans ((add_le_add (eLen_add_le _ _) le_rfl).trans ?_)
    rw [hneg, hneg]
    have h11 := hSp z hz
    have h12 := (hAinv (v.point - intVec z)).trans (mul_le_mul_of_nonneg_left h5 hκ0)
    have h13 : ρ ≤ κ * ρ := le_mul_of_one_le_left hρ0 hκ
    have h14 : κ * (d * (3 / 2)) ≤ 2 * d * (κ * ρ) := by
      have h15 : 0 ≤ κ * (d : ℝ) := mul_nonneg hκ0 (Nat.cast_nonneg d)
      have h16 := mul_le_mul_of_nonneg_left hρ h15
      linarith
    have h18 : l ≤ κ * ρ := hlρ.trans h13
    have e : (2 * d + 2) * κ * ρ = κ * ρ + 2 * d * (κ * ρ) + κ * ρ := by ring
    rw [e]
    exact add_le_add (add_le_add (h1.trans h13) (h12.trans h14)) (h11.trans h18)
  refine ⟨?_, ?_⟩
  · have h1' : vecDot p (y.point - x₀) = vecDot (A *ᵥ p) (A⁻¹ *ᵥ (y.point - x₀)) := by
      have h := vecDot_mulVec_left A p (A⁻¹ *ᵥ (y.point - x₀))
      rw [hsym, mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec] at h
      exact h.symm
    rw [h1']
    refine (vecDot_sq_le _ _).trans ?_
    rw [vecNormSq_eq_eLen_sq (A⁻¹ *ᵥ (y.point - x₀))]
    exact mul_le_mul hM (pow_le_pow_left₀ (eLen_nonneg _) h9 2) (sq_nonneg _)
      ((nn _).trans hM)
  · have h := hAv (A⁻¹ *ᵥ (y.point - x₀))
    rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec] at h
    exact h.trans (mul_le_mul_of_nonneg_left h9 (mul_nonneg hκ0 (Real.sqrt_nonneg _)))

end HDHC.H5
