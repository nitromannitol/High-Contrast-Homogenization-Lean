module

public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Proofs.Compact.SmoothedGradient.Loads
public import HDHC.Proofs.Three.LongRecord.Constants
public import HDHC.Proofs.Three.UnitTestSize.Energy
public import HDHC.Proofs.Walk.FluxVariance.Far

/-!
# The starts near the data, at a middle distance and far away

Helpers for `UnitTestSize.Stmt`: the pointwise bound of `Σ_y m (p · (y - x₀))² ℙ_y(reach the data)`.
The near starts are counted by their mass, the middle ones by the probability to leave a small
ellipsoid, and the far ones by the moments of the range.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8 CompactK2 CompactK10

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The paths that leave the ellipsoid `y + M B(0,1)`. -/
def exitSet (M : Mat d) (y : Contact d n) :
    Set (List (WalkStep (Fin d → ℤ) (Contact d n))) :=
  {l | ∃ v ∈ WalkPath.positions y l, v.point ∉ ellipsoid y.point M}

open Classical in
/-- The cells whose centre is in `x₀ + L B(0,1)`. -/
noncomputable def cellsIn (x₀ : Vec d) (L : Mat d) : Finset (Fin d → ℤ) :=
  (LocalMin.finite_cellsMeeting x₀ L).toFinset.filter fun z => intVec z ∈ ellipsoid x₀ L

theorem mem_cellsIn {x₀ : Vec d} {L : Mat d} {z : Fin d → ℤ} :
    z ∈ cellsIn x₀ L ↔ intVec z ∈ ellipsoid x₀ L := by
  classical
  rw [cellsIn, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨And.right, fun h => ⟨⟨0, ?_, by rwa [add_zero]⟩, h⟩⟩
  intro i
  simp

/-- The data of the geometry: the matrix `A`, the length `r` of the test, the length `rt` of the
walk and the radius of the cells. -/
structure Frame (A : Mat d) (r rt : ℝ) : Prop where
  posDef : A.PosDef
  transpose : Aᵀ = A
  one_le : 1 ≤ r
  le_rt : r ≤ rt
  radius : HasRadiusGE (r • A) (10 * d)

namespace Frame

variable {A : Mat d} {r rt : ℝ} {x₀ : Vec d}

theorem r_pos (h : Frame A r rt) : 0 < r := one_pos.trans_le h.one_le

theorem rt_pos (h : Frame A r rt) : 0 < rt := h.r_pos.trans_le h.le_rt

theorem det_pos (h : Frame A r rt) : 0 < (r • A).det := (h.posDef.smul h.r_pos).det_pos

theorem det_rt_ne (h : Frame A r rt) : (rt • A).det ≠ 0 := (h.posDef.smul h.rt_pos).det_pos.ne'

theorem eLen_le (h : Frame A r rt) (v : Vec d) :
    eLen ((rt • A)⁻¹ *ᵥ v) ≤ eLen ((r • A)⁻¹ *ᵥ v) :=
  eLen_le_of_radius h.r_pos h.le_rt h.det_rt_ne h.det_pos.ne' v

theorem eLen_offset (h : Frame A r rt) (hd : 1 ≤ d) {v : Vec d} {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, |v i| ≤ a) : eLen ((r • A)⁻¹ *ᵥ v) ≤ a / 10 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := eLen_inv_mulVec_le_div (by positivity : (0 : ℝ) < 10 * d) h.radius h.det_pos.ne' v
  have h2 : eLen v ≤ a * d := by
    have h3 : vecNormSq v ≤ (a * d) ^ 2 := by
      have h4 : vecNormSq v ≤ ∑ _i : Fin d, a ^ 2 := by
        simp only [vecNormSq, vecDot]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq]
        exact sq_le_sq' (abs_le.1 (hv i)).1 (abs_le.1 (hv i)).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
      have h5 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg a)
      exact h4.trans (h6.trans_eq (by ring))
    rw [vecNormSq_eq_eLen_sq] at h3
    exact (pow_le_pow_iff_left₀ (eLen_nonneg _) (by positivity) two_ne_zero).1 h3
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact h2.trans_eq (by ring)

theorem eLen_cell (h : Frame A r rt) {z : Fin d → ℤ} (hz : z ∈ cellsIn x₀ (r • A)) :
    eLen ((r • A)⁻¹ *ᵥ (intVec z - x₀)) < 1 := by
  have h1 := mem_cellsIn.1 hz
  rw [← one_smul ℝ (r • A)] at h1
  exact (mem_ellipsoid_smul_iff h.det_pos.ne' one_pos x₀ _).1 h1

/-- A terminal within one cell of a cell of the data is in `x₀ + 2 r A B(0,1)`. -/
theorem eLen_visit (h : Frame A r rt) (hd : 1 ≤ d) {v : Contact d n} {z : Fin d → ℤ}
    (hz : z ∈ cellsIn x₀ (r • A)) (hvz : ∀ i, |v.1 i - z i| ≤ 1) :
    eLen ((r • A)⁻¹ *ᵥ (v.point - x₀)) < 2 := by
  have h1 : ∀ i, |(v.point - intVec z) i| ≤ 3 / 2 := by
    intro i
    have h2 : |v.point i - v.1 i| ≤ 1 / 2 := by
      have h3 := (norm_le_pi_norm (v.point - intVec v.1) i).trans
        (WalkW7.norm_point_sub_cell_le v)
      simpa [intVec, Real.norm_eq_abs] using h3
    have h4 : |(v.1 i : ℝ) - z i| ≤ 1 := by exact_mod_cast hvz i
    have h5 := abs_sub_le (v.point i) (v.1 i : ℝ) (z i : ℝ)
    change |v.point i - (z i : ℝ)| ≤ 3 / 2
    linarith
  have h2 := h.eLen_offset hd (by norm_num : (0 : ℝ) ≤ 3 / 2) h1
  have h3 := h.eLen_cell hz
  have h4 := eLen_add_le ((r • A)⁻¹ *ᵥ (v.point - intVec z)) ((r • A)⁻¹ *ᵥ (intVec z - x₀))
  rw [← mulVec_add, sub_add_sub_cancel] at h4
  linarith

/-- A near start has its cell in `x₀ + 4 τ rt A B(0,1)`. -/
theorem mem_near_cells (h : Frame A r rt) (hd : 1 ≤ d) {τ : ℝ} (hτ : 1 ≤ τ) {y : Contact d n}
    (hy : eLen ((rt • A)⁻¹ *ᵥ (y.point - x₀)) < 2 + τ) :
    y.1 ∈ cellsIn x₀ ((4 * τ * rt) • A) := by
  have hrt := h.rt_pos
  have hτ4 : (0 : ℝ) < 4 * τ := by linarith
  rw [mem_cellsIn, mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne hτ4]
  have h1 : ∀ i, |(intVec y.1 - y.point) i| ≤ 1 / 2 := by
    intro i
    have h3 := (norm_le_pi_norm (y.point - intVec y.1) i).trans
      (WalkW7.norm_point_sub_cell_le y)
    rw [Pi.sub_apply, abs_sub_comm]
    simpa [Real.norm_eq_abs] using h3
  have h2 := (h.eLen_le _).trans (h.eLen_offset hd (by norm_num : (0 : ℝ) ≤ 1 / 2) h1)
  have h4 := eLen_add_le ((rt • A)⁻¹ *ᵥ (intVec y.1 - y.point))
    ((rt • A)⁻¹ *ᵥ (y.point - x₀))
  rw [← mulVec_add, sub_add_sub_cancel] at h4
  linarith

/-- The squared slope of a near start. -/
theorem sq_slope_near (h : Frame A r rt) {τ : ℝ} (hτ : 1 ≤ τ) (p : Vec d) {y : Contact d n}
    (hy : eLen ((rt • A)⁻¹ *ᵥ (y.point - x₀)) < 2 + τ) :
    vecDot p (y.point - x₀) ^ 2 ≤ 9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p) := by
  set w := (rt • A)⁻¹ *ᵥ (y.point - x₀) with hw
  have h1 : y.point - x₀ = rt • (A *ᵥ w) := by
    rw [hw, ← smul_mulVec, mulVec_mulVec, mul_nonsing_inv _ h.det_rt_ne.isUnit, one_mulVec]
  have h2 : vecDot p (A *ᵥ w) = vecDot (A *ᵥ p) w := by
    have h3 : p ⬝ᵥ A *ᵥ w = (A *ᵥ p) ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h.transpose]
    exact h3
  have h3 : vecDot p (y.point - x₀) = rt * vecDot (A *ᵥ p) w := by
    rw [h1, ← h2]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : vecDot (A *ᵥ p) w ^ 2 ≤ vecNormSq (A *ᵥ p) * vecNormSq w := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A *ᵥ p) w
    simpa only [vecDot, vecNormSq, sq] using this
  have h5 : vecNormSq w ≤ 9 * τ ^ 2 := by
    rw [vecNormSq_eq_eLen_sq]
    have h6 : eLen w ≤ 3 * τ := by linarith
    exact (pow_le_pow_left₀ (eLen_nonneg _) h6 2).trans_eq (by ring)
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (vecNormSq_nonneg _))
  rw [h3, mul_pow]
  exact (mul_le_mul_of_nonneg_left h6 (sq_nonneg rt)).trans_eq (by ring)

/-- A path from a start that is not near reaches the data only if it leaves the ellipsoid of
radius `τ`. -/
theorem visitSet_subset_exitSet (h : Frame A r rt) (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {y : Contact d n} (hy : 2 + τ ≤ eLen ((rt • A)⁻¹ *ᵥ (y.point - x₀))) :
    visitSet (cellsIn x₀ (r • A)) y ⊆ exitSet ((τ * rt) • A) y := by
  rintro l ⟨v, hv, z, hz, hvz⟩
  refine ⟨v, hv, fun hmem => ?_⟩
  rw [mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne hτ] at hmem
  have h1 := (h.eLen_le _).trans_lt (h.eLen_visit hd hz hvz)
  have h2 := eLen_add_le ((rt • A)⁻¹ *ᵥ (y.point - v.point)) ((rt • A)⁻¹ *ᵥ (v.point - x₀))
  rw [← mulVec_add, sub_add_sub_cancel] at h2
  have h3 : eLen ((rt • A)⁻¹ *ᵥ (y.point - v.point)) =
      eLen ((rt • A)⁻¹ *ᵥ (v.point - y.point)) := by
    rw [← neg_sub v.point, mulVec_neg, eLen_neg]
  linarith

/-- The cells of the data are within the operator norm of `x₀`. -/
theorem abs_cell_le (h : Frame A r rt) {z : Fin d → ℤ} (hz : z ∈ cellsIn x₀ (r • A))
    (i : Fin d) : |(z i : ℝ) - x₀ i| ≤ opNorm (r • A) := by
  have h1 := h.eLen_cell hz
  set w := (r • A)⁻¹ *ᵥ (intVec z - x₀) with hw
  have h2 : (r • A) *ᵥ w = intVec z - x₀ := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have h3 : vecNormSq w < 1 := by
    rw [vecNormSq_eq_eLen_sq]
    exact pow_lt_one₀ (eLen_nonneg _) h1 two_ne_zero
  have h4 := LongRecord.abs_mulVec_le (r • A) w h3 i
  rw [h2] at h4
  exact h4

end Frame

/-- The weight of the cell `z` seen from the cell `z₀`. -/
noncomputable def farCellWeight (z₀ z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + (latticeSize (z - z₀) : ℝ)) ^ (2 * d))⁻¹)

theorem tsum_farCellWeight_le (z₀ : Fin d → ℤ) : ∑' z, farCellWeight z₀ z ≤ latticeSum d := by
  refine le_trans (le_of_eq ?_) (tsum_inv_latticeSize_le d)
  exact (Equiv.subRight z₀).tsum_eq
    fun z => ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹)

/-- The bound of `massTerm` for one sample: near, middle and far starts. -/
theorem massTerm_le {E : WalkEnv d n S} {t : ℝ} (hd : 1 ≤ d) {A : Mat d} {r rt τ R cR : ℝ}
    (h : Frame A r rt) (hτ : 1 ≤ τ) (hR : 2 ≤ R) (hop : 2 * opNorm (r • A) ≤ R) (hcR : 0 ≤ cR)
    (ht : 0 ≤ t) {x : Sample d S} (hm0 : ∀ y, 0 ≤ E.mass x y)
    (hadm : (E.transpose.walk t x).IsAdmissible) (p x₀ : Vec d) {z₀ : Fin d → ℤ}
    (hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ R / 2)
    (hrange : ∀ y, (E.transpose.walk t x).lexpect y (fun l =>
      ENNReal.ofReal (rangeSize y l ^ (2 * d + 4))) ≤ ENNReal.ofReal (cR * t ^ (2 * d + 4))) :
    massTerm E t p x₀ (cellsIn x₀ (r • A)) x ≤
      ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p)) *
          ∑ w ∈ cellsIn x₀ ((4 * τ * rt) • A), ENNReal.ofReal (faceSum w (E.mass x)) +
      ENNReal.ofReal (vecNormSq p * ((d : ℝ) * R ^ 2)) *
          ∑ w ∈ Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R), ∑ q : FacePlace d n,
            ENNReal.ofReal (E.mass x (w, q)) *
              (E.transpose.walk t x).prob (w, q) (exitSet ((τ * rt) • A) (w, q)) +
      ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4) * cR * t ^ (2 * d + 4) *
          (R ^ 2)⁻¹ * 3 ^ (2 * d)) *
        ∑' w, farCellWeight z₀ w * ENNReal.ofReal (faceSum w (E.mass x)) := by
  classical
  set W := E.transpose.walk t x with hW
  set N := cellsIn x₀ ((4 * τ * rt) • A) with hN
  set Q := Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R) with hQ
  set j : ℕ := 2 * d + 4 with hj
  set c₁ : ℝ := 9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p) with hc₁
  set c₂ : ℝ := vecNormSq p * ((d : ℝ) * R ^ 2) with hc₂
  set c₃ : ℝ := vecNormSq p * (d : ℝ) * 2 ^ j * cR * t ^ j * (R ^ 2)⁻¹ * 3 ^ (2 * d) with hc₃
  have hpn := vecNormSq_nonneg p
  have hR0 : 0 < R := by linarith
  have hc₁0 : 0 ≤ c₁ := by
    have := vecNormSq_nonneg (A *ᵥ p)
    positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₃0 : 0 ≤ c₃ := by positivity
  have hprob1 : ∀ y s, W.prob y s ≤ 1 := by
    intro y s
    rw [← KilledWalk.tsum_pathWeight hadm y]
    refine ENNReal.tsum_le_tsum fun l => ?_
    refine mul_le_of_le_one_right zero_le ?_
    change (if l ∈ s then (1 : ℝ≥0∞) else 0) ≤ 1
    split_ifs
    exacts [le_rfl, zero_le]
  have hmono : ∀ y s s', s ⊆ s' → W.prob y s ≤ W.prob y s' := by
    intro y s s' hss
    refine ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_
    change (if l ∈ s then (1 : ℝ≥0∞) else 0) ≤ if l ∈ s' then 1 else 0
    by_cases hl : l ∈ s
    · rw [ite_eq_left hl, ite_eq_left (hss hl)]
    · rw [ite_eq_right hl]
      exact zero_le
  -- the three bounds for one start
  set t₁ : Contact d n → ℝ≥0∞ := fun y =>
    if y.1 ∈ N then ENNReal.ofReal c₁ * ENNReal.ofReal (E.mass x y) else 0 with ht₁
  set t₂ : Contact d n → ℝ≥0∞ := fun y =>
    if y.1 ∈ Q then ENNReal.ofReal c₂ *
      (ENNReal.ofReal (E.mass x y) * W.prob y (exitSet ((τ * rt) • A) y)) else 0 with ht₂
  set t₃ : Contact d n → ℝ≥0∞ := fun y =>
    ENNReal.ofReal c₃ * (farCellWeight z₀ y.1 * ENNReal.ofReal (E.mass x y)) with ht₃
  have hpt : ∀ y, ENNReal.ofReal (E.mass x y * vecDot p (y.point - x₀) ^ 2) *
      W.prob y (visitSet (cellsIn x₀ (r • A)) y) ≤ t₁ y + t₂ y + t₃ y := by
    intro y
    by_cases hnear : eLen ((rt • A)⁻¹ *ᵥ (y.point - x₀)) < 2 + τ
    · refine le_trans ?_ ((le_add_right le_rfl).trans (le_add_right le_rfl))
      have h1 : y.1 ∈ N := h.mem_near_cells hd hτ hnear
      rw [ht₁]
      simp only [ite_eq_left h1]
      refine (mul_le_mul' le_rfl (hprob1 _ _)).trans ?_
      rw [mul_one, ← ENNReal.ofReal_mul hc₁0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm c₁]
      exact mul_le_mul_of_nonneg_left (h.sq_slope_near hτ p hnear) (hm0 y)
    have hnear' := not_lt.1 hnear
    have hslope : vecDot p (y.point - x₀) ^ 2 ≤
        vecNormSq p * ((d : ℝ) * ‖y.point - x₀‖ ^ 2) := sq_vecDot_le _ _
    by_cases hmid : ‖y.point - x₀‖ ≤ R
    · refine le_trans ?_ ((le_add_left le_rfl).trans (le_add_right le_rfl))
      have h1 : y.1 ∈ Q := mem_cellBox hmid
      rw [ht₂]
      simp only [ite_eq_left h1]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc₂0]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
        (hmono _ _ _ (h.visitSet_subset_exitSet hd (one_pos.trans_le hτ) hnear'))
      rw [mul_comm c₂]
      refine mul_le_mul_of_nonneg_left (hslope.trans ?_) (hm0 y)
      rw [hc₂]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hmid 2) (Nat.cast_nonneg d)) hpn
    refine le_trans ?_ (le_add_left le_rfl)
    have hfar : R < ‖y.point - x₀‖ := not_le.1 hmid
    set D : ℝ := ‖y.point - x₀‖ with hD
    have hD0 : 0 < D := hR0.trans hfar
    have hP : W.prob y (visitSet (cellsIn x₀ (r • A)) y) ≤
        ENNReal.ofReal ((2 / D) ^ j * (cR * t ^ j)) := by
      have h1 : ∀ l, (if l ∈ visitSet (cellsIn x₀ (r • A)) y then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal ((2 / D) ^ j) * ENNReal.ofReal (rangeSize y l ^ j) := by
        intro l
        split_ifs with hl
        · obtain ⟨v, hv, z, hz, hvz⟩ := hl
          have h2 := le_rangeSize_of_near hd hv hR
            (fun i => (h.abs_cell_le hz i).trans (by linarith)) hvz hfar
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          refine ENNReal.one_le_ofReal.2 (one_le_pow₀ ?_)
          rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
          linarith
        · exact zero_le
      have h2 : W.prob y (visitSet (cellsIn x₀ (r • A)) y) ≤ ENNReal.ofReal ((2 / D) ^ j) *
          W.lexpect y (fun l => ENNReal.ofReal (rangeSize y l ^ j)) := by
        rw [KilledWalk.prob, KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [mul_left_comm]
        exact mul_le_mul' le_rfl (h1 l)
      refine h2.trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl (hrange y)
    have hw : (D ^ (2 + 2 * d))⁻¹ ≤ (R ^ 2)⁻¹ * (3 ^ (2 * d) *
        ((1 + (latticeSize (y.1 - z₀) : ℝ)) ^ (2 * d))⁻¹) :=
      inv_pow_far_le hR0 hfar.le (by positivity) (one_add_latticeSize_le hR hz₀ hfar)
    have hreal : vecDot p (y.point - x₀) ^ 2 * ((2 / D) ^ j * (cR * t ^ j)) ≤
        c₃ * ((1 + (latticeSize (y.1 - z₀) : ℝ)) ^ (2 * d))⁻¹ := by
      have h1 : D ^ 2 * (2 / D) ^ j = 2 ^ j * (D ^ (2 + 2 * d))⁻¹ := by
        have h2 : D ^ j = D ^ 2 * D ^ (2 + 2 * d) := by
          rw [← pow_add]
          congr 1
          omega
        rw [div_pow, h2]
        field_simp
      have h3 : vecDot p (y.point - x₀) ^ 2 * ((2 / D) ^ j * (cR * t ^ j)) ≤
          vecNormSq p * ((d : ℝ) * D ^ 2) * ((2 / D) ^ j * (cR * t ^ j)) :=
        mul_le_mul_of_nonneg_right hslope (by positivity)
      have h4 : vecNormSq p * ((d : ℝ) * D ^ 2) * ((2 / D) ^ j * (cR * t ^ j)) =
          vecNormSq p * (d : ℝ) * 2 ^ j * cR * t ^ j * (D ^ (2 + 2 * d))⁻¹ := by
        linear_combination (vecNormSq p * (d : ℝ) * cR * t ^ j) * h1
      refine (h3.trans_eq h4).trans ?_
      refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
      rw [hc₃]
      ring
    rw [ht₃]
    refine (mul_le_mul' le_rfl hP).trans ?_
    have e1 : farCellWeight z₀ y.1 =
        ENNReal.ofReal (((1 + (latticeSize (y.1 - z₀) : ℝ)) ^ (2 * d))⁻¹) := rfl
    change _ ≤ ENNReal.ofReal c₃ * (farCellWeight z₀ y.1 * ENNReal.ofReal (E.mass x y))
    rw [e1, ← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)), ← ENNReal.ofReal_mul hc₃0,
      ← ENNReal.ofReal_mul (mul_nonneg (hm0 y) (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_eq_of_le (mul_assoc _ _ _) ?_
    refine (mul_le_mul_of_nonneg_left hreal (hm0 y)).trans_eq ?_
    ring
  -- the sums
  have hsplit : ∀ f : Contact d n → ℝ≥0∞, ∑' y, f y = ∑' w, ∑ q : FacePlace d n, f (w, q) := by
    intro f
    rw [ENNReal.tsum_prod' (f := f)]
    exact tsum_congr fun w => tsum_fintype _
  have hface : ∀ w, ∑ q : FacePlace d n, ENNReal.ofReal (E.mass x (w, q)) =
      ENNReal.ofReal (faceSum w (E.mass x)) := fun w => by
    rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hm0 _]
  have hsum : ∀ (A' : Finset (Fin d → ℤ)) (c : ℝ≥0∞) (g : Contact d n → ℝ≥0∞),
      ∑' y : Contact d n, (if y.1 ∈ A' then c * g y else 0) =
        c * ∑ w ∈ A', ∑ q : FacePlace d n, g (w, q) := by
    intro A' c g
    rw [hsplit, tsum_eq_sum (s := A') fun w hw => Finset.sum_eq_zero fun q _ => by
      rw [ite_eq_right hw], Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [ite_eq_left hw]
  have h1 : ∑' y, t₁ y =
      ENNReal.ofReal c₁ * ∑ w ∈ N, ENNReal.ofReal (faceSum w (E.mass x)) := by
    rw [ht₁, hsum N (ENNReal.ofReal c₁) fun y => ENNReal.ofReal (E.mass x y)]
    exact congrArg _ (Finset.sum_congr rfl fun w _ => hface w)
  have h2 : ∑' y, t₂ y = ENNReal.ofReal c₂ * ∑ w ∈ Q, ∑ q : FacePlace d n,
      ENNReal.ofReal (E.mass x (w, q)) * W.prob (w, q) (exitSet ((τ * rt) • A) (w, q)) := by
    rw [ht₂]
    exact hsum Q (ENNReal.ofReal c₂) fun y =>
      ENNReal.ofReal (E.mass x y) * W.prob y (exitSet ((τ * rt) • A) y)
  have h3 : ∑' y, t₃ y = ENNReal.ofReal c₃ *
      ∑' w, farCellWeight z₀ w * ENNReal.ofReal (faceSum w (E.mass x)) := by
    rw [ht₃, ENNReal.tsum_mul_left, hsplit]
    refine congrArg _ (tsum_congr fun w => ?_)
    rw [← hface w, Finset.mul_sum]
  calc massTerm E t p x₀ (cellsIn x₀ (r • A)) x
      ≤ ∑' y, (t₁ y + t₂ y + t₃ y) := ENNReal.tsum_le_tsum hpt
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_add, h1, h2, h3]

end HDHC.H7
