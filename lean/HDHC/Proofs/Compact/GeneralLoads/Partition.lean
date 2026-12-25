module

public import HDHC.Defs.Compact.Patches
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Compact.RadiusCovering.Partition

/-!
# The partition of unity and the plateau for the smooth loads

Helper of `GeneralLoads.Stmt`. The bump `loadBump` has support in the ball of radius `3/8`, and its
translates on the lattice `ϱ ℤ^d`, `ϱ = 1 / (4 √d)`, add up to one. It is made from the partition of
radius `1/2` of `RadiusCovering/Partition.lean` by halving the variable and adding the `2^d` shifts.
The plateau `loadPlateau` equals one on the support of `loadBump` and has support in the ball of
radius `1/2`.
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace HDHC.LoadK6

variable {d : ℕ}

theorem contDiff_vecNormSq : ContDiff ℝ ∞ (vecNormSq : Vec d → ℝ) := by
  unfold vecNormSq vecDot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

theorem sq_norm_le_vecNormSq (ξ : Vec d) : ‖ξ‖ ^ 2 ≤ vecNormSq ξ := by
  have h0 : 0 ≤ vecNormSq ξ := vecNormSq_nonneg ξ
  have h : ‖ξ‖ ≤ √(vecNormSq ξ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun j => ξ j * ξ j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt h0, norm_nonneg ξ]

/-- The shift `ϱ r`, `r ∈ {0,1}^d`. -/
noncomputable def corner (r : Fin d → Fin 2) : Vec d :=
  patchMesh d • intVec fun i => ((r i : ℕ) : ℤ)

/-- The member of the partition of unity at the origin. -/
noncomputable def loadBump (ξ : Vec d) : ℝ :=
  ∑ r : Fin d → Fin 2, CompactK2.latChi ((2 : ℝ) • ξ + corner r)

/-- The plateau on the support of `loadBump`. -/
noncomputable def loadPlateau (ξ : Vec d) : ℝ :=
  Real.smoothTransition ((13 - 64 * vecNormSq ξ) / 4)

theorem contDiff_loadBump (hd : 1 ≤ d) : ContDiff ℝ ∞ (loadBump : Vec d → ℝ) :=
  ContDiff.sum fun _ _ => (CompactK2.contDiff_latChi hd).comp
    ((contDiff_id.const_smul (2 : ℝ)).add contDiff_const)

theorem contDiff_loadPlateau : ContDiff ℝ ∞ (loadPlateau : Vec d → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul contDiff_vecNormSq)).div_const _)

private theorem latChi_nonneg (η : Vec d) : 0 ≤ CompactK2.latChi η :=
  div_nonneg (expNegInvGlue.nonneg _) (tsum_nonneg fun _ => expNegInvGlue.nonneg _)

theorem loadBump_nonneg (ξ : Vec d) : 0 ≤ loadBump ξ :=
  Finset.sum_nonneg fun _ _ => latChi_nonneg _

theorem loadPlateau_nonneg (ξ : Vec d) : 0 ≤ loadPlateau ξ := Real.smoothTransition.nonneg _

theorem loadPlateau_le_one (ξ : Vec d) : loadPlateau ξ ≤ 1 := Real.smoothTransition.le_one _

private theorem norm_corner_le (hd : 1 ≤ d) (r : Fin d → Fin 2) :
    ‖WithLp.toLp 2 (corner r)‖ ≤ 1 / 4 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hϱ : 0 ≤ patchMesh d := by
    unfold patchMesh
    positivity
  have h1 : vecNormSq (corner r) ≤ d * patchMesh d ^ 2 := by
    have h : ∀ i, corner r i * corner r i ≤ patchMesh d ^ 2 := by
      intro i
      have h0 : (0 : ℝ) ≤ ((r i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : ((r i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Fin.is_le (r i)
      have h3 : corner r i = patchMesh d * ((r i : ℕ) : ℝ) := by
        simp [corner, intVec]
      rw [h3, ← sq]
      exact pow_le_pow_left₀ (mul_nonneg hϱ h0) (mul_le_of_le_one_right hϱ h2) 2
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
    simpa [vecNormSq, vecDot] using this
  have h2 : (d : ℝ) * patchMesh d ^ 2 = (1 / 4) ^ 2 := by
    rw [patchMesh, inv_pow, mul_pow, Real.sq_sqrt hd0.le]
    field_simp
  rw [← norm_toLp_sq, h2] at h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h1

theorem vecNormSq_le_of_loadBump_ne_zero (hd : 1 ≤ d) {ξ : Vec d} (h : loadBump ξ ≠ 0) :
    vecNormSq ξ ≤ 9 / 64 := by
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := CompactK2.vecNormSq_lt_of_latChi_ne_zero hr
  rw [← norm_toLp_sq] at h1
  have h2 : ‖WithLp.toLp 2 ((2 : ℝ) • ξ + corner r)‖ < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h1.trans_eq (by norm_num))
  have h3 := norm_sub_le (WithLp.toLp 2 ((2 : ℝ) • ξ + corner r)) (WithLp.toLp 2 (corner r))
  rw [← WithLp.toLp_sub, add_sub_cancel_right, WithLp.toLp_smul, norm_smul,
    Real.norm_two] at h3
  have h4 := norm_corner_le hd r
  have h5 : ‖WithLp.toLp 2 ξ‖ ≤ 3 / 8 := by linarith
  rw [← norm_toLp_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans_eq (by norm_num)

theorem norm_le_of_loadBump_ne_zero (hd : 1 ≤ d) {ξ : Vec d} (h : loadBump ξ ≠ 0) :
    ‖ξ‖ ≤ 3 / 8 := by
  have h1 := (sq_norm_le_vecNormSq ξ).trans (vecNormSq_le_of_loadBump_ne_zero hd h)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (h1.trans_eq (by norm_num))

theorem loadPlateau_eq_one {ξ : Vec d} (h : vecNormSq ξ ≤ 9 / 64) : loadPlateau ξ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem vecNormSq_lt_of_loadPlateau_ne_zero {ξ : Vec d} (h : loadPlateau ξ ≠ 0) :
    vecNormSq ξ < 13 / 64 := by
  by_contra hc
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem loadPlateau_mul_loadBump (hd : 1 ≤ d) (ξ : Vec d) :
    loadPlateau ξ * loadBump ξ = loadBump ξ := by
  by_cases h : loadBump ξ = 0
  · rw [h, mul_zero]
  · rw [loadPlateau_eq_one (vecNormSq_le_of_loadBump_ne_zero hd h), one_mul]

theorem tsupport_loadPlateau_subset :
    tsupport (loadPlateau : Vec d → ℝ) ⊆ {ξ | vecNormSq ξ ≤ 13 / 64} :=
  closure_minimal (fun _ hx => (vecNormSq_lt_of_loadPlateau_ne_zero hx).le)
    (isClosed_le contDiff_vecNormSq.continuous continuous_const)

/-- `m ↦ (k, r)` with `m = 2 k - r`. -/
private def parityEquiv : (Fin d → ℤ) × (Fin d → Fin 2) ≃ (Fin d → ℤ) where
  toFun p i := 2 * p.1 i - (p.2 i : ℕ)
  invFun m := (fun i => (m i + m i % 2) / 2, fun i => ⟨(m i % 2).toNat, by omega⟩)
  left_inv p := by
    have h : ∀ i, (p.2 i : ℕ) < 2 := fun i => (p.2 i).isLt
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.ext ?_)
    · have := h i
      dsimp only
      omega
    · have := h i
      dsimp only
      omega
  right_inv m := by
    funext i
    dsimp only
    omega

/-- The translates of `loadBump` on the lattice `ϱ ℤ^d` add up to one. -/
theorem hasSum_loadBump (hd : 1 ≤ d) (ξ : Vec d) :
    HasSum (fun k : Fin d → ℤ => loadBump (ξ - patchMesh d • intVec k)) 1 := by
  set η : Vec d := (2 : ℝ) • ξ with hη
  set F : (Fin d → ℤ) → ℝ := fun m => CompactK2.latChi (η - CompactK2.latPoint m) with hF
  have hlat : ∀ m : Fin d → ℤ, CompactK2.latPoint m = patchMesh d • intVec m := fun _ => rfl
  have hfin : (Function.support F).Finite := by
    have hϱ : 0 < patchMesh d := CompactK2.latMesh_pos hd
    refine Set.Finite.subset (s := Set.pi Set.univ fun i =>
      Set.Icc ⌈(η i - 1) / patchMesh d⌉ ⌊(η i + 1) / patchMesh d⌋)
      (Set.Finite.pi fun _ => Set.finite_Icc _ _) fun m hm i _ => ?_
    have h1 := CompactK2.vecNormSq_lt_of_latChi_ne_zero hm
    have h2 : ‖η - CompactK2.latPoint m‖ ≤ 1 := by
      have := (sq_norm_le_vecNormSq _).trans h1.le
      nlinarith [norm_nonneg (η - CompactK2.latPoint m)]
    have h3 := (norm_le_pi_norm _ i).trans h2
    rw [hlat, Real.norm_eq_abs, abs_le] at h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec] at h3
    constructor
    · rw [Int.ceil_le, div_le_iff₀ hϱ]
      linarith [h3.2]
    · rw [Int.le_floor, le_div_iff₀ hϱ]
      linarith [h3.1]
  have hsum : HasSum F 1 := by
    have h1 : HasSum F (∑ m ∈ hfin.toFinset, F m) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by simpa using hm
    rwa [CompactK2.sum_latChi hd η hfin.toFinset fun m hm => by simpa [hF] using hm] at h1
  have h2 := (parityEquiv (d := d)).hasSum_iff.2 hsum
  have h3 : ∀ k : Fin d → ℤ, HasSum (fun r => (F ∘ parityEquiv) (k, r))
      (loadBump (ξ - patchMesh d • intVec k)) := by
    intro k
    have : loadBump (ξ - patchMesh d • intVec k) = ∑ r, (F ∘ parityEquiv) (k, r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Function.comp_apply, hF]
      congr 1
      funext i
      simp [parityEquiv, hlat, corner, intVec, hη]
      ring
    rw [this]
    exact hasSum_fintype _
  exact h2.prod_fiberwise h3

end HDHC.LoadK6
