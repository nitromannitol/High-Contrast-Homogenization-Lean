module

public import HDHC.Proofs.Three.GridHitting.Trial
public import HDHC.Proofs.Compact.LocalMinimum.Region

/-!
# The cells of the region of a box

Helpers for `GridHitting.Stmt`: the cells within `5 r A_Z` of a box, their number, and the position
of the cells of the patches that meet the annulus of the cutoff.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace HDHC.GridHit

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {G : Level d n S} {c κ r : ℝ}

/-- The cells that meet `x₀ + 5 r A B(0,1)`. -/
noncomputable def cnt (A : Mat d) (r : ℝ) (x₀ : Vec d) : Finset (Fin d → ℤ) :=
  (LocalMin.finite_cellsMeeting x₀ ((5 * r) • A)).toFinset

theorem mem_cnt {A : Mat d} {r : ℝ} {x₀ : Vec d} {z : Fin d → ℤ} :
    z ∈ cnt A r x₀ ↔ z ∈ cellsMeeting (ellipsoid x₀ ((5 * r) • A)) := by
  rw [cnt, Set.Finite.mem_toFinset]

/-- The coordinates `r⁻¹ A⁻¹ (u - x₀)`. -/
@[expose] noncomputable def wc (A : Mat d) (r : ℝ) (x₀ u : Vec d) : Vec d :=
  (r⁻¹ • A⁻¹) *ᵥ (u - x₀)

/-- A point with `|w| < s` is in `x₀ + s r A B(0,1)`. -/
theorem mem_ellipsoid_of_wc {A : Mat d} (hA : IsUnit A.det) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {x₀ u : Vec d} (h : ν (wc A r x₀ u) < s) : u ∈ ellipsoid x₀ ((s * r) • A) := by
  refine ⟨s⁻¹ • wc A r x₀ u, ?_, ?_⟩
  · rw [← ν_sq, ν_smul, abs_of_pos (inv_pos.2 hs), sq_lt_one_iff₀
      (mul_nonneg (inv_nonneg.2 hs.le) (ν_nonneg _)), inv_mul_lt_iff₀ hs, mul_one]
    exact h
  · have e : ((s * r) • A) *ᵥ (s⁻¹ • wc A r x₀ u) = u - x₀ := by
      rw [wc, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec,
        mul_nonsing_inv _ hA, one_mulVec, smul_smul, smul_smul]
      have : s * r * s⁻¹ * r⁻¹ = 1 := by field_simp
      rw [this, one_smul]
    rw [e, add_sub_cancel]

omit [MeasurableSpace S] in
/-- Two points of one cell are close in the coordinates `w`. -/
theorem wc_cell (hinv : ∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ κ * vecNormSq u)
    (hκ : 0 ≤ κ) (hr : 0 < r) (hsmall : 16 * κ * d ≤ r ^ 2) (x₀ : Vec d) {z : Fin d → ℤ}
    {p q : Vec d} (hp : p ∈ closedCell d) (hq : q ∈ closedCell d) :
    ν (wc G.A r x₀ (intVec z + p) - wc G.A r x₀ (intVec z + q)) ≤ 1 / 4 := by
  have e : wc G.A r x₀ (intVec z + p) - wc G.A r x₀ (intVec z + q) =
      (r⁻¹ • G.A⁻¹) *ᵥ (p - q) := by
    rw [wc, wc, ← mulVec_sub]
    congr 1
    abel
  rw [e]
  refine ν_le (by norm_num) ((vecNormSq_M_le hinv _).trans ?_)
  have h1 : vecNormSq (p - q) ≤ d * 1 ^ 2 := vecNormSq_le_of_abs fun i => by
    have h := abs_sub (p i) (q i)
    have h2 := hp i
    have h3 := hq i
    change |p i - q i| ≤ 1
    linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 hκ).trans ?_
  linarith

/-- The cells of a patch region that meets the annulus: they belong to `cnt`, and `|w| > 1` on
them. -/
theorem patch_cells (hinv : ∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ κ * vecNormSq u)
    (hG : IsLevel V c G) (hκ : 0 ≤ κ) (hr : 0 < r) (hsmall : 16 * κ * d ≤ r ^ 2) (x₀ : Vec d)
    {R Γ : ℝ} (hR : 0 ≤ R) (hΓ : 0 ≤ Γ) (hRr : 4 * R * (Γ + 2) ≤ r) {k z : Fin d → ℤ}
    (hk : ¬ Disjoint (patch (R • G.A) k) (annulus (r⁻¹ • G.A⁻¹) x₀))
    (hz : z ∈ patchCells (R • G.A) Γ k) :
    z ∈ cnt G.A r x₀ ∧ ∀ q ∈ closedCell d, 1 < ν (wc G.A r x₀ (intVec z + q)) := by
  have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
  obtain ⟨u', hu', ha⟩ := Set.not_disjoint_iff.1 hk
  obtain ⟨w2, hw2, e2⟩ := hu'
  obtain ⟨p, hp, w1, hw1, e1⟩ := hz
  set x_k := patchCenter (R • G.A) k
  have h1 : ν w1 ≤ 1 := ν_le zero_le_one (by linarith)
  have h2 : ν w2 ≤ 1 := ν_le zero_le_one (by linarith)
  have e : wc G.A r x₀ (intVec z + p) - wc G.A r x₀ u' =
      (R / r) • (Γ • w1 - (2 : ℝ) • w2) := by
    have h : intVec z + p - u' = (R • G.A) *ᵥ (Γ • w1 - (2 : ℝ) • w2) := by
      rw [e1, e2, mulVec_sub, mulVec_smul, mulVec_smul, smul_mulVec Γ, smul_mulVec (2 : ℝ)]
      abel
    rw [wc, wc, ← mulVec_sub, sub_sub_sub_cancel_right, h, mulVec_mulVec,
      inv_smul_A_mul hG, smul_mulVec, one_mulVec]
  have h3 : ν (wc G.A r x₀ (intVec z + p) - wc G.A r x₀ u') ≤ 1 / 4 := by
    have h4 : ν (Γ • w1 - (2 : ℝ) • w2) ≤ Γ + 2 := by
      refine (ν_sub _ _).trans ?_
      rw [ν_smul, ν_smul, abs_of_nonneg hΓ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (mul_le_of_le_one_right hΓ h1) (by linarith)
    rw [e, ν_smul, abs_of_nonneg (div_nonneg hR hr.le)]
    refine (mul_le_mul_of_nonneg_left h4 (div_nonneg hR hr.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  have h5 : 2 ≤ ν (wc G.A r x₀ u') := by
    have h := (mem_annulus.1 ha).1
    rw [← wc, ← ν_sq] at h
    exact (sq_le_sq₀ (by norm_num) (ν_nonneg _)).1 (by linarith)
  have h6 : ν (wc G.A r x₀ u') ≤ 3 := by
    have h := (mem_annulus.1 ha).2
    rw [← wc] at h
    exact ν_le (by norm_num) (by linarith)
  have tri : ∀ a b : Vec d, ν a ≤ ν b + ν (a - b) ∧ ν b ≤ ν a + ν (a - b) := by
    intro a b
    constructor
    · have h := ν_add b (a - b)
      rwa [add_sub_cancel] at h
    · have h := ν_sub a (a - b)
      rwa [sub_sub_cancel] at h
  have h7 := tri (wc G.A r x₀ (intVec z + p)) (wc G.A r x₀ u')
  constructor
  · rw [mem_cnt]
    exact ⟨p, hp, mem_ellipsoid_of_wc hA hr (by norm_num) (by linarith [h7.1])⟩
  · intro q hq
    have h8 := wc_cell hinv hκ hr hsmall x₀ (z := z) hp hq
    have h9 := tri (wc G.A r x₀ (intVec z + p)) (wc G.A r x₀ (intVec z + q))
    linarith [h7.2, h9.1]

/-- A terminal of a cell outside `cnt` has `|w| ≥ 5`. -/
theorem five_le_of_notMem (hG : IsLevel V c G) (hr : 0 < r) (x₀ : Vec d) (y : Contact d n)
    (hy : y.1 ∉ cnt G.A r x₀) : 5 ≤ ν (wc G.A r x₀ y.point) := by
  have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
  by_contra h
  rw [not_le] at h
  refine hy (mem_cnt.2 ⟨(W3.posTerm y).point, fun i => AdjointObservation.abs_point_le _ i, ?_⟩)
  rw [← glue_point, W3.glue_posTerm]
  exact mem_ellipsoid_of_wc hA hr (by norm_num) h

/-- The number of cells of `cnt`. -/
theorem card_cnt_le (hinv : ∀ u : Vec d, vecNormSq (G.A⁻¹ *ᵥ u) ≤ κ * vecNormSq u)
    (hG : IsLevel V c G) (hκ : 0 ≤ κ) (hr : 0 < r) (hsmall : 16 * κ * d ≤ r ^ 2) (x₀ : Vec d) :
    ((cnt G.A r x₀).card : ℝ) ≤ (6 * r) ^ d * G.A.det * (volume (eucBall d)).toReal := by
  have hA : IsUnit G.A.det := (isUnit_iff_isUnit_det _).1 hG.posDef_A.isUnit
  have hdet : 0 < G.A.det := hG.posDef_A.det_pos
  set Q : (Fin d → ℤ) → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2) with hQ
  have hvol : ∀ z, volume (Q z) = 1 := by
    intro z
    rw [hQ]
    change volume (Set.univ.pi fun i => Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)) = 1
    rw [volume_pi_pi]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Real.volume_Ico]
    ring_nf
    exact ENNReal.ofReal_one
  have hdisj : ((cnt G.A r x₀ : Finset _) : Set (Fin d → ℤ)).PairwiseDisjoint Q := by
    intro z _ z' _ hzz
    refine Set.disjoint_left.2 fun u hu hu' => hzz ?_
    funext i
    have h1 := hu i (Set.mem_univ i)
    have h2 := hu' i (Set.mem_univ i)
    have h3 : (z i : ℝ) < (z' i : ℝ) + 1 := by linarith [h1.1, h2.2]
    have h4 : (z' i : ℝ) < (z i : ℝ) + 1 := by linarith [h2.1, h1.2]
    have h5 : z i < z' i + 1 := by exact_mod_cast h3
    have h6 : z' i < z i + 1 := by exact_mod_cast h4
    omega
  have hsub : ⋃ z ∈ cnt G.A r x₀, Q z ⊆ ellipsoid x₀ ((6 * r) • G.A) := by
    intro u hu
    simp only [Set.mem_iUnion, exists_prop] at hu
    obtain ⟨z, hz, hu⟩ := hu
    obtain ⟨p, hp, w, hw, e⟩ := mem_cnt.1 hz
    have h1 : ν (wc G.A r x₀ (intVec z + p)) ≤ 5 := by
      have e' : wc G.A r x₀ (intVec z + p) = (5 : ℝ) • w := by
        rw [wc, e, add_sub_cancel_left, smul_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec,
          nonsing_inv_mul _ hA, one_mulVec, smul_smul]
        congr 1
        field_simp
      rw [e', ν_smul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      have := ν_le zero_le_one (v := w) (by linarith)
      linarith
    have hq : u - intVec z ∈ closedCell d := by
      intro i
      have h := hu i (Set.mem_univ i)
      rw [abs_le]
      simp only [Pi.sub_apply, intVec]
      constructor <;> linarith [h.1, h.2]
    have h2 := wc_cell hinv hκ hr hsmall x₀ (z := z) hq hp
    rw [add_sub_cancel] at h2
    refine mem_ellipsoid_of_wc hA hr (by norm_num) ?_
    have h3 := ν_add (wc G.A r x₀ (intVec z + p))
      (wc G.A r x₀ u - wc G.A r x₀ (intVec z + p))
    rw [add_sub_cancel] at h3
    linarith
  have h1 : ((cnt G.A r x₀).card : ℝ≥0∞) ≤ volume (ellipsoid x₀ ((6 * r) • G.A)) := by
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset hdisj fun z _ =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ico]
    simp [hvol]
  rw [volume_ellipsoid, det_smul, Fintype.card_fin,
    abs_of_nonneg (mul_nonneg (by positivity) hdet.le)] at h1
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_eucBall_lt_top.ne) h1
  rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hdet.le)] at h2

end HDHC.GridHit
