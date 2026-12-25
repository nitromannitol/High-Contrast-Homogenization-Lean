module

public import HDHC.Defs.Coefficient
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A partition of unity from translates of one bump

Helper of `RadiusCovering.Stmt`. The translates of one bump, supported in the Euclidean ball of
radius `1/2`, on the lattice `ϱ ℤ^d`, `ϱ = 1 / (4 √d)`, divided by their sum. The derivatives of a
product with one translate are bounded in terms of `d` and the order only.
-/

@[expose] public section

open scoped ContDiff

namespace HDHC.CompactK2

variable {d : ℕ}

/-- The point `ϱ k` of the lattice `ϱ ℤ^d`, `ϱ = 1 / (4 √d)`. -/
noncomputable def latPoint (k : Fin d → ℤ) : Vec d := (4 * √d)⁻¹ • intVec k

/-- The mesh `ϱ` is positive. -/
theorem latMesh_pos (hd : 1 ≤ d) : 0 < (4 * √d)⁻¹ := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

noncomputable def latBump (η : Vec d) : ℝ := expNegInvGlue (1 / 4 - vecNormSq η)

private theorem contDiff_vecNormSq : ContDiff ℝ ∞ (vecNormSq : Vec d → ℝ) := by
  unfold vecNormSq vecDot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

private theorem contDiff_latBump : ContDiff ℝ ∞ (latBump : Vec d → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_vecNormSq)

private theorem sq_le_vecNormSq (η : Vec d) (i : Fin d) : η i ^ 2 ≤ vecNormSq η := by
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => η j * η j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem vecNormSq_lt_of_bump_ne_zero {η : Vec d} (h : latBump η ≠ 0) :
    vecNormSq η < 1 / 4 := by
  by_contra hc
  exact h (expNegInvGlue.zero_of_nonpos (by linarith))

private theorem abs_lt_of_bump_ne_zero {η : Vec d} (h : latBump η ≠ 0) (i : Fin d) :
    |η i| < 1 / 2 := by
  have h1 := (sq_le_vecNormSq η i).trans_lt (vecNormSq_lt_of_bump_ne_zero h)
  exact abs_lt_of_sq_lt_sq (by norm_num; linarith) (by norm_num)

/-- Only finitely many translates are nonzero on a bounded set. -/
private theorem exists_box (hd : 1 ≤ d) (R : ℝ) : ∃ T : Finset (Fin d → ℤ),
    ∀ η : Vec d, (∀ i, |η i| ≤ R) → ∀ k ∉ T, latBump (η - latPoint k) = 0 := by
  have hϱ := latMesh_pos hd
  set ϱ := (4 * √d)⁻¹ with hϱdef
  set M : ℤ := ⌈(R + 1 / 2) / ϱ⌉ with hM
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-M) M, fun η hη k hk => ?_⟩
  by_contra hne
  refine hk (Fintype.mem_piFinset.2 fun i => ?_)
  have h1 := abs_lt_of_bump_ne_zero hne i
  have h2 : |ϱ * (k i : ℝ)| ≤ R + 1 / 2 := by
    have h3 : |η i - ϱ * (k i : ℝ)| < 1 / 2 := by
      simpa [latPoint, intVec, ← hϱdef] using h1
    have h4 := abs_sub_abs_le_abs_sub (ϱ * (k i : ℝ)) (η i)
    rw [abs_sub_comm] at h4
    linarith [hη i]
  rw [abs_mul, abs_of_pos hϱ, mul_comm, ← le_div_iff₀ hϱ] at h2
  have h5 : |(k i : ℝ)| ≤ (M : ℝ) := h2.trans (Int.le_ceil _)
  have h6 : |k i| ≤ M := by exact_mod_cast h5
  exact Finset.mem_Icc.2 (abs_le.1 h6)

noncomputable def latSum (η : Vec d) : ℝ := ∑' k : Fin d → ℤ, latBump (η - latPoint k)

private theorem latSum_sub_latPoint (η : Vec d) (k₀ : Fin d → ℤ) :
    latSum (η - latPoint k₀) = latSum η := by
  unfold latSum
  rw [← (Equiv.addLeft k₀).tsum_eq fun k => latBump (η - latPoint k)]
  refine tsum_congr fun k => ?_
  have h : latPoint (k₀ + k) = latPoint k₀ + latPoint k := by
    funext i
    simp [latPoint, intVec, mul_add]
  rw [Equiv.coe_addLeft, h, sub_sub]

private theorem summable_latSum (hd : 1 ≤ d) (η : Vec d) :
    Summable fun k : Fin d → ℤ => latBump (η - latPoint k) := by
  obtain ⟨T, hT⟩ := exists_box hd ‖η‖
  exact summable_of_ne_finset_zero (s := T) fun k hk => hT η (fun i => norm_le_pi_norm η i) k hk

private theorem latSum_pos (hd : 1 ≤ d) (η : Vec d) : 0 < latSum η := by
  have hϱ := latMesh_pos hd
  set ϱ := (4 * √d)⁻¹ with hϱdef
  set k : Fin d → ℤ := fun i => round (η i / ϱ) with hk
  refine (summable_latSum hd η).tsum_pos (fun _ => expNegInvGlue.nonneg _) k
    (expNegInvGlue.pos_of_pos ?_)
  have h1 : ∀ i, (η - latPoint k) i * (η - latPoint k) i ≤ (ϱ / 2) ^ 2 := by
    intro i
    have h2 : (η - latPoint k) i = ϱ * (η i / ϱ - round (η i / ϱ)) := by
      simp only [latPoint, intVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hϱdef, hk]
      field_simp
    have h3 := abs_sub_round (η i / ϱ)
    have h4 : |(η - latPoint k) i| ≤ ϱ / 2 := by
      rw [h2, abs_mul, abs_of_pos hϱ]
      nlinarith
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h5 : vecNormSq (η - latPoint k) ≤ d * (ϱ / 2) ^ 2 := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    simpa [vecNormSq, vecDot] using h
  have h6 : (d : ℝ) * (ϱ / 2) ^ 2 = 1 / 64 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have h7 : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0.le
    rw [hϱdef, div_pow, inv_pow, mul_pow, h7]
    field_simp
    norm_num
  linarith

private theorem contDiff_latSum (hd : 1 ≤ d) : ContDiff ℝ ∞ (latSum : Vec d → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro η₀
  obtain ⟨T, hT⟩ := exists_box hd (‖η₀‖ + 1)
  have h1 : ContDiff ℝ ∞ fun η : Vec d => ∑ k ∈ T, latBump (η - latPoint k) :=
    ContDiff.sum fun k _ => contDiff_latBump.comp (contDiff_id.sub contDiff_const)
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds η₀ one_pos] with η hη
  refine tsum_eq_sum fun k hk => hT η (fun i => (norm_le_pi_norm η i).trans ?_) k hk
  have h2 := norm_le_norm_add_norm_sub' η η₀
  rw [Metric.mem_ball, dist_eq_norm] at hη
  linarith

/-- The member of the partition of unity at the origin. -/
noncomputable def latChi (η : Vec d) : ℝ := latBump η / latSum η

theorem contDiff_latChi (hd : 1 ≤ d) : ContDiff ℝ ∞ (latChi : Vec d → ℝ) :=
  contDiff_latBump.div (contDiff_latSum hd) fun η => (latSum_pos hd η).ne'

/-- The support of the member at the origin lies in the ball of radius `1/2`. -/
theorem vecNormSq_le_of_mem_tsupport_latChi {η : Vec d} (h : η ∈ tsupport (latChi : Vec d → ℝ)) :
    vecNormSq η ≤ 1 / 4 := by
  have hc : IsClosed {x : Vec d | vecNormSq x ≤ 1 / 4} :=
    isClosed_le contDiff_vecNormSq.continuous continuous_const
  refine closure_minimal (fun x hx => ?_) hc h
  have hb : latBump x ≠ 0 := fun hb => hx (by simp [latChi, hb])
  exact (vecNormSq_lt_of_bump_ne_zero hb).le

theorem vecNormSq_lt_of_latChi_ne_zero {η : Vec d} (h : latChi η ≠ 0) : vecNormSq η < 1 / 4 :=
  vecNormSq_lt_of_bump_ne_zero fun hb => h (by simp [latChi, hb])

private theorem hasCompactSupport_latChi : HasCompactSupport (latChi : Vec d → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 1) fun η hη => ?_
  by_contra hne
  refine hη ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hb : latBump η ≠ 0 := fun hb => hne (by simp [latChi, hb])
  exact (abs_lt_of_bump_ne_zero hb i).le.trans (by norm_num)

/-- The translates add up to one, over any finite set that contains the nonzero ones. -/
theorem sum_latChi (hd : 1 ≤ d) (η : Vec d) (T : Finset (Fin d → ℤ))
    (hT : ∀ k, latChi (η - latPoint k) ≠ 0 → k ∈ T) :
    ∑ k ∈ T, latChi (η - latPoint k) = 1 := by
  have h1 : latSum η = ∑ k ∈ T, latBump (η - latPoint k) := by
    refine tsum_eq_sum fun k hk => ?_
    by_contra hne
    exact hk (hT k (div_ne_zero hne (latSum_pos hd _).ne'))
  simp only [latChi, latSum_sub_latPoint]
  rw [← Finset.sum_div, ← h1, div_self (latSum_pos hd η).ne']

/-- A multilinear form on `ℝ^d` with entries at most one has norm at most `d^k`. -/
private theorem norm_le_of_basis {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec d) ℝ)
    (h : ∀ j : Fin k → Fin d, |M fun i => Pi.single (j i) 1| ≤ 1) : ‖M‖ ≤ (d : ℝ) ^ k := by
  refine M.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun i => ∑ a, v i a • (Pi.single a 1 : Vec d) := by
    funext i b
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : M v = ∑ j : Fin k → Fin d,
      (∏ i, v i (j i)) * M fun i => Pi.single (j i) 1 := by
    conv_lhs => rw [hv]
    have h2 := M.toMultilinearMap.map_sum fun i a => v i a • (Pi.single a 1 : Vec d)
    simp only [ContinuousMultilinearMap.coe_coe] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := M.toMultilinearMap.map_smul_univ (fun i => v i (j i))
      fun i => (Pi.single (j i) 1 : Vec d)
    simpa [smul_eq_mul] using h3
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have h4 : ∀ j : Fin k → Fin d,
      ‖(∏ i, v i (j i)) * M fun i => Pi.single (j i) 1‖ ≤ ∏ i, ‖v i‖ := by
    intro j
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) (h j)).trans ?_
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (v i) (j i)
  refine (Finset.sum_le_sum fun j _ => h4 j).trans ?_
  simp

/-- **The derivative bound.** If the derivatives of `g` at zero through order `m` have entries at
most one, the same holds for `χ(η + ·) g` with a constant that depends on `d` and `m` only. -/
theorem exists_latChi_mul_bound (hd : 1 ≤ d) (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (η : Vec d) (g : Vec d → ℝ), ContDiff ℝ ∞ g →
      (∀ k ≤ m, ∀ j : Fin k → Fin d, |iteratedFDeriv ℝ k g 0 fun i => Pi.single (j i) 1| ≤ 1) →
      ∀ k ≤ m, ∀ j : Fin k → Fin d,
        |iteratedFDeriv ℝ k (fun w => latChi (η + w) * g w) 0 fun i => Pi.single (j i) 1| ≤ C := by
  have hb : ∀ i : ℕ, ∃ B : ℝ, ∀ η : Vec d, ‖iteratedFDeriv ℝ i latChi η‖ ≤ B := fun i =>
    ((contDiff_latChi hd).continuous_iteratedFDeriv (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hasCompactSupport_latChi.iteratedFDeriv i)
  choose B hB using hb
  have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0)
  set C : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (d : ℝ) ^ (k - i) with hC
  have hC0 : ∀ k, 0 ≤ C k := fun k => Finset.sum_nonneg fun i _ => by
    have := hB0 i; positivity
  refine ⟨1 + ∑ k ∈ Finset.range (m + 1), C k, ?_, fun η g hg hgb k hk j => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hC0 k)
  have hf : ContDiff ℝ ∞ fun w : Vec d => latChi (η + w) :=
    (contDiff_latChi hd).comp (contDiff_const.add contDiff_id)
  have h1 := norm_iteratedFDeriv_mul_le (N := ∞) hf hg (0 : Vec d) (n := k)
    (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ k (fun w => latChi (η + w) * g w) 0‖ ≤ C k := by
    refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
    have h3 : iteratedFDeriv ℝ i (fun w : Vec d => latChi (η + w)) 0 =
        iteratedFDeriv ℝ i latChi η := by
      rw [iteratedFDeriv_comp_add_left, add_zero]
    have h4 := norm_le_of_basis _ (hgb (k - i) ((Nat.sub_le _ _).trans hk))
    rw [h3]
    gcongr
    · exact mul_nonneg (by positivity) (hB0 i)
    · exact hB i η
  have h5 := (iteratedFDeriv ℝ k (fun w => latChi (η + w) * g w) 0).le_opNorm
    fun i => Pi.single (j i) 1
  have h6 : ∏ i : Fin k, ‖(Pi.single (j i) 1 : Vec d)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.norm_single, norm_one]
  rw [h6, mul_one, Real.norm_eq_abs] at h5
  refine h5.trans (h2.trans ?_)
  have h7 : C k ≤ ∑ i ∈ Finset.range (m + 1), C i :=
    Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (by omega))
  linarith

end HDHC.CompactK2
