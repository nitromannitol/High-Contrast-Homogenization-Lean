module

public import HDHC.Statements.Exterior.RampExistence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# `RampExistence.Stmt`: ramps with constants that depend on the dimension only

The ramp of the cube is the product over the `2d` faces of `smoothTransition (dist / a - 1)`. In the
coordinates `u = w / a` it is a product of `2d` one-dimensional functions, each a translate of
`smoothTransition` composed with a coordinate or with its negative, so the derivatives of order `k`
are bounded by a number that depends on `k` and `d` only.
-/

public section

open scoped ContDiff

namespace HDHC

namespace X5

/-- Every derivative of `smoothTransition` is bounded. -/
theorem exists_bound_iteratedDeriv_smoothTransition (k : ℕ) :
    ∃ B : ℝ, ∀ x, |iteratedDeriv k Real.smoothTransition x| ≤ B := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun x => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  have hc : Continuous (iteratedDeriv k Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv k (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  have h0 : iteratedDeriv k Real.smoothTransition x = 0 := by
    have hcst : ∃ c : ℝ, Real.smoothTransition =ᶠ[nhds x] fun _ => c := by
      rcases not_and_or.1 hx with h | h
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      · refine ⟨1, ?_⟩
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    obtain ⟨c, hcst⟩ := hcst
    rw [hcst.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hk.ne']
  rw [h0, abs_zero]
  exact le_max_right _ _

/-- A translate of `smoothTransition` composed with a linear form of norm at most one. -/
theorem norm_iteratedFDeriv_smoothTransition_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (c : ℝ) {k : ℕ} {B : ℝ}
    (hB : ∀ x, |iteratedDeriv k Real.smoothTransition x| ≤ B) (u : E) :
    ‖iteratedFDeriv ℝ k (fun v => Real.smoothTransition (c + ℓ v)) u‖ ≤ B := by
  have hg : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (c + x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have e : (fun v => Real.smoothTransition (c + ℓ v)) =
      (fun x : ℝ => Real.smoothTransition (c + x)) ∘ ℓ := rfl
  rw [e, ℓ.iteratedFDeriv_comp_right hg u (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ k (fun x : ℝ => Real.smoothTransition (c + x)) (ℓ u)‖ ≤ B := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_add,
      Real.norm_eq_abs]
    exact hB _
  have h2 : ∏ _i : Fin k, ‖ℓ‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hℓ
  have h3 := (norm_nonneg _).trans h1
  exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) h3).trans_eq (mul_one B)

/-- The product of `smoothTransition (c s + ℓ_s u)` over a finite set of linear forms `ℓ_s` of
norm at most one has derivatives bounded by a number that does not depend on the translations. -/
theorem norm_iteratedFDeriv_prod_smoothTransition_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : ι → E →L[ℝ] ℝ) (hℓ : ∀ s, ‖ℓ s‖ ≤ 1)
    (c : ι → ℝ) {B : ℕ → ℝ} (hB : ∀ k x, |iteratedDeriv k Real.smoothTransition x| ≤ B k)
    (k : ℕ) (u : E) :
    ‖iteratedFDeriv ℝ k (fun v => ∏ s, Real.smoothTransition (c s + ℓ s v)) u‖ ≤
      ∑ p ∈ (Finset.univ : Finset ι).sym k,
        ((p : Multiset ι).countPerms : ℝ) * ∏ s, B (Multiset.count s (p : Multiset ι)) := by
  have hs : ∀ s ∈ (Finset.univ : Finset ι),
      ContDiff ℝ ∞ fun v => Real.smoothTransition (c s + ℓ s v) := fun s _ =>
    Real.smoothTransition.contDiff.comp (contDiff_const.add (ℓ s).contDiff)
  refine (norm_iteratedFDeriv_prod_le hs (x := u) (n := k) (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
    norm_iteratedFDeriv_smoothTransition_comp (ℓ s) (hℓ s) (c s) (hB _) u

end X5

open X5

/-- X4. -/
theorem RampExistence.proof : RampExistence.Stmt := by
  intro d _
  choose B hB using exists_bound_iteratedDeriv_smoothTransition
  set M : ℕ → ℝ := fun k => ∑ p ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)).sym k,
    ((p : Multiset (Fin d ⊕ Fin d)).countPerms : ℝ) *
      ∏ s, B (Multiset.count s (p : Multiset (Fin d ⊕ Fin d))) with hM
  refine ⟨M, fun z₀ L a ha => ?_⟩
  -- the `2d` faces: the linear forms and the translations
  set ℓ : Fin d ⊕ Fin d → Vec d →L[ℝ] ℝ :=
    Sum.elim (fun i => ContinuousLinearMap.proj i) fun i => -ContinuousLinearMap.proj i with hℓdef
  set c : Vec d → Fin d ⊕ Fin d → ℝ := fun y =>
    Sum.elim (fun i => (y i - (z₀ i - 1 / 2)) / a - 1)
      fun i => (z₀ i + L - 1 / 2 - y i) / a - 1 with hcdef
  set R : Vec d → Vec d → ℝ := fun y v => ∏ s, Real.smoothTransition (c y s + ℓ s v) with hR
  have hℓ : ∀ s, ‖ℓ s‖ ≤ 1 := by
    have h : ∀ i : Fin d, ‖(ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)‖ ≤ 1 := fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]; exact norm_le_pi_norm v i
    rintro (i | i)
    · exact h i
    · simpa only [hℓdef, Sum.elim_inr, norm_neg] using h i
  have hRs : ∀ y, ContDiff ℝ ∞ (R y) := fun y => contDiff_prod fun s _ =>
    Real.smoothTransition.contDiff.comp (contDiff_const.add (ℓ s).contDiff)
  -- the translation from `y` to `y + v`
  have hshift : ∀ (y v : Vec d), R (y + a • v) 0 = R y v := by
    intro y v
    refine Finset.prod_congr rfl fun s _ => congrArg _ ?_
    rcases s with i | i
    · simp only [hcdef, hℓdef, Sum.elim_inl, map_zero, add_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ContinuousLinearMap.proj_apply]
      field_simp
      ring
    · simp only [hcdef, hℓdef, Sum.elim_inr, map_zero, add_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, _root_.neg_apply, ContinuousLinearMap.proj_apply]
      field_simp
      ring
  set r : Vec d → ℝ := fun y => R y 0 with hr
  have hrs : ContDiff ℝ ∞ r := by
    have e : r = fun y => R 0 (a⁻¹ • y) := by
      funext y
      have h := hshift 0 (a⁻¹ • y)
      rwa [zero_add, smul_inv_smul₀ ha.ne'] at h
    rw [e]
    exact (hRs 0).comp (contDiff_const_smul _)
  have hfac : ∀ y s, c y s + ℓ s (0 : Vec d) = c y s := fun y s => by rw [map_zero, add_zero]
  have hzero : ∀ y ∉ innerBox z₀ L a, r y = 0 := by
    intro y hy
    obtain ⟨i, hi⟩ : ∃ i, ¬(z₀ i - 1 / 2 + a ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 - a) := by
      by_contra h
      exact hy fun i => by_contra fun hi => h ⟨i, hi⟩
    rcases not_and_or.1 hi with h | h
    · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i))
        (Real.smoothTransition.zero_of_nonpos ?_)
      rw [hfac]
      simp only [hcdef, Sum.elim_inl]
      rw [sub_nonpos, div_le_one ha]
      linarith [not_le.1 h]
    · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i))
        (Real.smoothTransition.zero_of_nonpos ?_)
      rw [hfac]
      simp only [hcdef, Sum.elim_inr]
      rw [sub_nonpos, div_le_one ha]
      linarith [not_le.1 h]
  have hone : ∀ y ∈ innerBox z₀ L (2 * a), r y = 1 := by
    intro y hy
    refine Finset.prod_eq_one fun s _ => Real.smoothTransition.one_of_one_le ?_
    rw [hfac]
    rcases s with i | i
    · simp only [hcdef, Sum.elim_inl]
      rw [le_sub_iff_add_le, le_div_iff₀ ha]
      linarith [(hy i).1]
    · simp only [hcdef, Sum.elim_inr]
      rw [le_sub_iff_add_le, le_div_iff₀ ha]
      linarith [(hy i).2]
  refine ⟨r, hrs, fun y => Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    fun y => Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
      fun _ _ => Real.smoothTransition.le_one _, hzero, hone, fun t ht hta k j y => ?_⟩
  set e : Vec d →L[ℝ] Vec d := (t / a) • ContinuousLinearMap.id ℝ (Vec d) with he
  have hcomp : (fun w : Vec d => r (y + (t • (1 : Mat d)).mulVec w)) = R y ∘ e := by
    funext w
    have h1 : (t • (1 : Mat d)).mulVec w = a • e w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, he, _root_.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, mul_div_cancel₀ _ ha.ne']
    rw [h1]
    exact hshift y (e w)
  have hnorm : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht ha.le)]
    refine (mul_le_mul ((div_le_one ha).2 hta) ContinuousLinearMap.norm_id_le (norm_nonneg _)
      zero_le_one).trans_eq (mul_one _)
  have hsingle : ∀ i : Fin k, ‖(Pi.single (j i) 1 : Vec d)‖ = 1 := fun i => by
    rw [Pi.norm_single, norm_one]
  unfold coordDeriv
  rw [hcomp, e.iteratedFDeriv_comp_right (hRs y) 0 (by exact_mod_cast le_top), map_zero,
    ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [Finset.prod_congr rfl fun i _ => hsingle i, Finset.prod_const_one, mul_one]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖iteratedFDeriv ℝ k (R y) 0‖ ≤ M k :=
    norm_iteratedFDeriv_prod_smoothTransition_le ℓ hℓ (c y) hB k 0
  have h2 : ∏ _i : Fin k, ‖e‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hnorm
  have h3 := (norm_nonneg _).trans h1
  exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) h3).trans_eq (mul_one _)

end HDHC
