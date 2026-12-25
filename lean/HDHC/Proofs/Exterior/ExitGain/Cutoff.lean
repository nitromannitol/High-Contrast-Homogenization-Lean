module

public import HDHC.Defs.Exterior.ThinBox
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A smooth cutoff that is one on a set of cells

For every finite set `B` of cells of `ℤ⁴` there is a function `χ : ℝ⁴ → [0, 1]` that is one on the
closed cells of `B`, vanishes at distance two from their centers, and has its first derivative
bounded and Lipschitz with a constant that does not depend on `B`. It is the sum of a smooth
partition of unity over the cells of `B` and their neighbours.

Lemma E36 (the cutoff of the hypotheses).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace HDHC.ExtF

/-- The smooth bump on `(-1, 1)` whose integer translates add to one. -/
private noncomputable def bump (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) - Real.smoothTransition t

private theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith only))

private theorem abs_lt_one_of_bump_ne_zero {t : ℝ} (h : bump t ≠ 0) : |t| < 1 := by
  rw [abs_lt]
  constructor
  · by_contra h'
    push Not at h'
    refine h ?_
    rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith only [h']),
      Real.smoothTransition.zero_of_nonpos (by linarith only [h']), sub_zero]
  · by_contra h'
    refine h ?_
    rw [bump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

/-- The bump of the cell `z`. -/
private noncomputable def cellBump (z : Fin 4 → ℤ) (x : Vec 4) : ℝ := ∏ i, bump (x i - z i)

private theorem cellBump_nonneg (z : Fin 4 → ℤ) (x : Vec 4) : 0 ≤ cellBump z x :=
  Finset.prod_nonneg fun _ _ => bump_nonneg _

private theorem abs_lt_one_of_cellBump_ne_zero {z : Fin 4 → ℤ} {x : Vec 4}
    (h : cellBump z x ≠ 0) (i : Fin 4) : |x i - z i| < 1 :=
  abs_lt_one_of_bump_ne_zero (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))

private theorem contDiff_cellBump (z : Fin 4 → ℤ) : ContDiff ℝ ∞ (cellBump z) :=
  contDiff_prod fun i _ =>
    contDiff_bump.comp ((contDiff_apply ℝ ℝ i).sub contDiff_const)

private theorem cellBump_add (z k : Fin 4 → ℤ) (x : Vec 4) :
    cellBump (z + k) x = cellBump z (x - intVec k) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp only [Pi.add_apply, Int.cast_add, Pi.sub_apply, intVec]
  ring

/-- The translates of the bump over consecutive integers telescope. -/
private theorem sum_bump (t : ℝ) (a : ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, bump (t - (a + j : ℤ)) =
      Real.smoothTransition (t - a + 1) - Real.smoothTransition (t - a + 1 - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e1 : t - ((a + N : ℤ) : ℝ) + 1 = t - a + 1 - N := by push_cast; ring
    have e2 : t - ((a + N : ℤ) : ℝ) = t - a + 1 - ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [Finset.sum_range_succ, ih, bump, e1, e2]
    ring

private theorem sum_bump_Ico (t : ℝ) (a : ℤ) (N : ℕ) :
    ∑ m ∈ Finset.Ico a (a + N), bump (t - m) =
      Real.smoothTransition (t - a + 1) - Real.smoothTransition (t - a + 1 - N) := by
  rw [← sum_bump t a N]
  symm
  refine Finset.sum_bij (fun j _ => a + j) (fun j hj => ?_) (fun j _ k _ h => ?_)
    (fun m hm => ?_) fun _ _ => rfl
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico]
    omega
  · omega
  · rw [Finset.mem_Ico] at hm
    exact ⟨(m - a).toNat, Finset.mem_range.2 (by omega), by omega⟩

/-- The bumps of any finite set of cells add to at most one. -/
private theorem sum_cellBump_le (N : Finset (Fin 4 → ℤ)) (x : Vec 4) :
    ∑ z ∈ N, cellBump z x ≤ 1 := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z ∈ N, ∀ i, -(M : ℤ) ≤ z i ∧ z i < -(M : ℤ) + (2 * M + 1 : ℕ) := by
    refine ⟨N.sup fun z => Finset.univ.sup fun i => (z i).natAbs, fun z hz i => ?_⟩
    have h : (z i).natAbs ≤ N.sup fun z => Finset.univ.sup fun i => (z i).natAbs :=
      (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun z : Fin 4 → ℤ => Finset.univ.sup fun i => (z i).natAbs) hz)
    omega
  have hsub : N ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Finset.Ico (-(M : ℤ)) (-(M : ℤ) + (2 * M + 1 : ℕ)) := fun z hz =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 (hM z hz i)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => cellBump_nonneg z x).trans ?_
  unfold cellBump
  rw [← Finset.prod_univ_sum (fun _ : Fin 4 => Finset.Ico (-(M : ℤ)) (-(M : ℤ) + (2 * M + 1 : ℕ)))
    fun i m => bump (x i - m)]
  refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun _ _ => bump_nonneg _) fun i _ => ?_
  rw [sum_bump_Ico]
  linarith only [Real.smoothTransition.le_one (x i - (-(M : ℤ) : ℤ) + 1),
    Real.smoothTransition.nonneg (x i - (-(M : ℤ) : ℤ) + 1 - (2 * M + 1 : ℕ))]

/-- At a point of the closed cell `z₀` the bumps of `z₀` and its neighbours add to one. -/
private theorem sum_cellBump_neighbours {z₀ : Fin 4 → ℤ} {x : Vec 4}
    (hx : ∀ i, |x i - z₀ i| ≤ 1 / 2) :
    ∑ z ∈ Fintype.piFinset fun i => Finset.Ico (z₀ i - 1) (z₀ i - 1 + (3 : ℕ)), cellBump z x = 1 := by
  unfold cellBump
  rw [← Finset.prod_univ_sum (fun i : Fin 4 => Finset.Ico (z₀ i - 1) (z₀ i - 1 + (3 : ℕ)))
    fun i m => bump (x i - m)]
  refine Finset.prod_eq_one fun i _ => ?_
  have h := abs_le.1 (hx i)
  rw [sum_bump_Ico, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos,
    sub_zero]
  · push_cast
    linarith only [h.2]
  · push_cast
    linarith only [h.1]

/-- The sum of the bumps of a fixed finite set has bounded first and second derivatives. -/
private theorem exists_bound (S : Finset (Fin 4 → ℤ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖fderiv ℝ (fun y => ∑ z ∈ S, cellBump z y) x‖ ≤ K ∧
      ‖fderiv ℝ (fderiv ℝ fun y => ∑ z ∈ S, cellBump z y) x‖ ≤ K := by
  set f : Vec 4 → ℝ := fun y => ∑ z ∈ S, cellBump z y with hf
  have hsmooth : ContDiff ℝ ∞ f := ContDiff.sum fun z _ => contDiff_cellBump z
  have hcpt : HasCompactSupport f := by
    refine HasCompactSupport.intro (K := ⋃ z ∈ S, Metric.closedBall (intVec z) 1)
      (S.finite_toSet.isCompact_biUnion fun z _ => isCompact_closedBall _ _) fun x hx => ?_
    refine Finset.sum_eq_zero fun z hz => ?_
    by_contra h
    refine hx (Set.mem_biUnion hz ?_)
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    rw [Real.dist_eq]
    exact (abs_lt_one_of_cellBump_ne_zero h i).le
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hsmooth.fderiv_right (mod_cast le_top)
  obtain ⟨K1, hK1⟩ := h1.continuous.bounded_above_of_compact_support (hcpt.fderiv ℝ)
  obtain ⟨K2, hK2⟩ := (h1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hcpt.fderiv ℝ).fderiv ℝ)
  refine ⟨max 0 (max K1 K2), le_max_left _ _, fun x => ⟨?_, ?_⟩⟩
  · exact (hK1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hK2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The cutoff of a finite set of cells: one on the closed cells of `B`, zero at distance two from
their centers, with one constant for the derivative and its Lipschitz bound. -/
theorem exists_cellCutoff : ∃ K : NNReal, ∀ B : Set (Fin 4 → ℤ), B.Finite →
    ∃ χ : Vec 4 → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ Differentiable ℝ χ ∧ LipschitzWith K χ ∧
      LipschitzWith K (fderiv ℝ χ) ∧
      (∀ z ∈ B, ∀ x : Vec 4, (∀ i, |x i - z i| ≤ 1 / 2) → χ x = 1) ∧
      ∀ x, χ x ≠ 0 → ∃ z ∈ B, ∀ i, |x i - z i| < 2 := by
  classical
  set box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-3) 3 with hbox
  choose K hK0 hK using exists_bound
  obtain ⟨K₀, hK₀0, hK₀⟩ : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ S ∈ box.powerset, K S ≤ K₀ :=
    ⟨∑ S ∈ box.powerset, K S, Finset.sum_nonneg fun S _ => hK0 S,
      fun S hS => Finset.single_le_sum (f := K) (fun S _ => hK0 S) hS⟩
  refine ⟨⟨K₀, hK₀0⟩, fun B hB => ?_⟩
  set near : Set (Fin 4 → ℤ) := {z | ∃ z' ∈ B, ∀ i, |z i - z' i| ≤ 1} with hnear
  have hnf : near.Finite := by
    refine (hB.biUnion fun z' _ => (Set.Finite.pi fun i => Set.finite_Icc (z' i - 1) (z' i + 1))
      ).subset fun z ⟨z', hz', h⟩ => Set.mem_biUnion hz' fun i _ => ?_
    have := abs_le.1 (h i)
    exact ⟨by omega, by omega⟩
  set N := hnf.toFinset with hN
  set χ : Vec 4 → ℝ := fun x => ∑ z ∈ N, cellBump z x with hχ
  have hsmooth : ContDiff ℝ ∞ χ := ContDiff.sum fun z _ => contDiff_cellBump z
  have h1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hsmooth.fderiv_right (mod_cast le_top)
  -- near a point only the cells around it contribute
  have hlocal : ∀ x : Vec 4, ‖fderiv ℝ χ x‖ ≤ K₀ ∧ ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ K₀ := by
    intro x
    set k : Fin 4 → ℤ := fun i => ⌊x i⌋ with hk
    set S : Finset (Fin 4 → ℤ) := box.filter fun e => e + k ∈ N with hS
    set f : Vec 4 → ℝ := fun y => ∑ z ∈ S, cellBump z y with hf
    have heq : χ =ᶠ[nhds x] fun y => f (y - intVec k) := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      have hsum : f (y - intVec k) = ∑ z ∈ S.image (· + k), cellBump z y := by
        rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
        exact Finset.sum_congr rfl fun e _ => (cellBump_add e k y).symm
      rw [hsum]
      symm
      refine Finset.sum_subset (fun z hz => ?_) fun z hz hz' => ?_
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 he).2
      · by_contra hne
        refine hz' (Finset.mem_image.2 ⟨z - k, Finset.mem_filter.2 ⟨?_, ?_⟩, sub_add_cancel z k⟩)
        · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
          have h2 := abs_lt.1 (abs_lt_one_of_cellBump_ne_zero hne i)
          have h3 : |y i - x i| < 1 / 2 := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist y x i).trans_lt hy
          rw [abs_lt] at h3
          have h4 := Int.floor_le (x i)
          have h5 := Int.lt_floor_add_one (x i)
          have h6 : (-3 : ℝ) < ((z i - k i : ℤ) : ℝ) := by
            push_cast; simp only [hk]; linarith only [h2.2, h3.1, h4]
          have h7 : ((z i - k i : ℤ) : ℝ) < 3 := by
            push_cast; simp only [hk]; linarith only [h2.1, h3.2, h5]
          rw [Pi.sub_apply]
          exact ⟨by exact_mod_cast h6.le, by exact_mod_cast h7.le⟩
        · rw [sub_add_cancel]
          exact hz
    have hSbox : S ∈ box.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    have hKS : K S ≤ K₀ := hK₀ S hSbox
    have hd1 : fderiv ℝ χ =ᶠ[nhds x] fun y => fderiv ℝ f (y - intVec k) := by
      refine heq.fderiv.trans (Filter.Eventually.of_forall fun y => ?_)
      exact fderiv_comp_sub (𝕜 := ℝ) (f := f) (intVec k)
    have hd2 : fderiv ℝ (fderiv ℝ χ) x = fderiv ℝ (fderiv ℝ f) (x - intVec k) := by
      rw [hd1.fderiv_eq]
      exact fderiv_comp_sub (𝕜 := ℝ) (f := fderiv ℝ f) (intVec k)
    refine ⟨?_, ?_⟩
    · rw [hd1.self_of_nhds]
      exact ((hK S _).1).trans hKS
    · rw [hd2]
      exact ((hK S _).2).trans hKS
  have hdiff : Differentiable ℝ χ := hsmooth.differentiable (by simp)
  refine ⟨χ, fun x => ⟨Finset.sum_nonneg fun z _ => cellBump_nonneg z x, sum_cellBump_le N x⟩,
    hdiff, ?_, ?_, fun z₀ hz₀ x hx => ?_, fun x hx => ?_⟩
  · exact lipschitzWith_of_nnnorm_fderiv_le hdiff fun x => (hlocal x).1
  · exact lipschitzWith_of_nnnorm_fderiv_le (h1.differentiable (by simp)) fun x => (hlocal x).2
  · refine le_antisymm (sum_cellBump_le N x) ?_
    rw [← sum_cellBump_neighbours hx]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => cellBump_nonneg z x
    refine hnf.mem_toFinset.2 ⟨z₀, hz₀, fun i => ?_⟩
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hz i)
    rw [abs_le]
    omega
  · obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨z', hz', h⟩ := hnf.mem_toFinset.1 hz
    refine ⟨z', hz', fun i => ?_⟩
    have h2 := abs_lt_one_of_cellBump_ne_zero hne i
    have h3 : |(z i : ℝ) - z' i| ≤ 1 := by exact_mod_cast h i
    calc |x i - z' i| ≤ |x i - z i| + |(z i : ℝ) - z' i| := abs_sub_le _ _ _
      _ < 2 := by linarith only [h2, h3]

end HDHC.ExtF
