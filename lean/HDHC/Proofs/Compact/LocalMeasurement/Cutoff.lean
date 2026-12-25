module

public import HDHC.Defs.Compact.Oscillation
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The product cutoff in an orthonormal frame

Helper of `LocalMeasurement.Stmt`. The cutoff is a product of ridge functions `smoothTransition (c +
λ y)` with linear `λ`, so every derivative is bounded by a power of `‖λ‖` after any linear change of
variables.
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace HDHC.K11

variable {d : ℕ}

/-! ## The one-dimensional profile -/

theorem exists_bound_smoothTransition_succ (k : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (k + 1) Real.smoothTransition x‖ ≤ B := by
  have hsupp : Function.support (iteratedFDeriv ℝ (k + 1) Real.smoothTransition) ⊆
      Set.Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra hn
    apply hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have h1 : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [(h1.iteratedFDeriv ℝ (k + 1)).eq_of_nhds, iteratedFDeriv_const_of_ne (by lia),
        Pi.zero_apply]
    · have h1 : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [(h1.iteratedFDeriv ℝ (k + 1)).eq_of_nhds, iteratedFDeriv_const_of_ne (by lia),
        Pi.zero_apply]
  have hcont : Continuous (iteratedFDeriv ℝ (k + 1) Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)
  have hc : HasCompactSupport (iteratedFDeriv ℝ (k + 1) Real.smoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hcont
  exact ⟨B, hB⟩

/-- All derivatives of the profile up to order `n` are bounded by one number `B ≥ 1`. -/
theorem exists_bound_smoothTransition (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ B := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun k hk x => ?_⟩
    obtain rfl : k = 0 := by lia
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  | succ n ih =>
    obtain ⟨B, hB1, hB⟩ := ih
    obtain ⟨B', hB'⟩ := exists_bound_smoothTransition_succ n
    refine ⟨max B B', hB1.trans (le_max_left _ _), fun k hk x => ?_⟩
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (hB k (by lia) x).trans (le_max_left _ _)
    · obtain rfl : k = n + 1 := by lia
      exact (hB' x).trans (le_max_right _ _)

/-! ## Products of ridge functions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDeriv_comp_clm_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F)
    (k : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ k (fun v => f (L v)) w‖ ≤ ‖iteratedFDeriv ℝ k f (L w)‖ * ‖L‖ ^ k := by
  have h := L.iteratedFDeriv_comp_right (f := f) hf w (i := k) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ k (f ∘ L) w‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem contDiff_ridge (c : ℝ) (L : E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ fun w => Real.smoothTransition (c + L w) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add L.contDiff)

theorem norm_iteratedFDeriv_ridge_le {B Λ : ℝ} {n : ℕ}
    (hB : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ B)
    (c : ℝ) (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ Λ) {k : ℕ} (hk : k ≤ n) (w : E) :
    ‖iteratedFDeriv ℝ k (fun w => Real.smoothTransition (c + L w)) w‖ ≤ B * Λ ^ k := by
  have hg : ContDiff ℝ ∞ fun x => Real.smoothTransition (c + x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have h := norm_iteratedFDeriv_comp_clm_le hg L k w
  have h2 : ‖iteratedFDeriv ℝ k (fun x => Real.smoothTransition (c + x)) (L w)‖ ≤ B := by
    rw [iteratedFDeriv_comp_add_left]
    exact hB k hk _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h2
  refine h.trans (mul_le_mul h2 ?_ (by positivity) hB0)
  exact pow_le_pow_left₀ (norm_nonneg _) hL k

theorem norm_iteratedFDeriv_prod_ridge_le {ι : Type*} {B Λ : ℝ} {n : ℕ} (hB1 : 1 ≤ B)
    (hΛ : 0 ≤ Λ) (hB : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ B)
    (c : ι → ℝ) (L : ι → E →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ Λ) (s : Finset ι) :
    ∀ k ≤ n, ∀ w : E,
      ‖iteratedFDeriv ℝ k (fun w => ∏ i ∈ s, Real.smoothTransition (c i + L i w)) w‖ ≤
        B ^ s.card * (s.card * Λ) ^ k := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k _ w
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.cast_zero, zero_mul, one_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [norm_iteratedFDeriv_zero, norm_one, pow_zero]
    · rw [iteratedFDeriv_const_of_ne hk0.ne', Pi.zero_apply, norm_zero, zero_pow hk0.ne']
  | insert a s ha ih =>
    intro k hk w
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (contDiff_ridge (c a) (L a))
      (contDiff_prod (t := s) fun i _ => contDiff_ridge (c i) (L i)) w (n := k)
      (by exact_mod_cast le_top)
    refine h1.trans ?_
    have h2 : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y => Real.smoothTransition (c a + L a y)) w‖ *
            ‖iteratedFDeriv ℝ (k - i)
              (fun y => ∏ j ∈ s, Real.smoothTransition (c j + L j y)) w‖ ≤
          B ^ (s.card + 1) * (Λ ^ i * (s.card * Λ) ^ (k - i) * k.choose i) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h3 := norm_iteratedFDeriv_ridge_le hB (c a) (L a) (hL a) (hik.trans hk) w
      have h4 := ih (k - i) ((Nat.sub_le k i).trans hk) w
      have h5 := mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (k.choose i))
      rw [mul_assoc]
      refine h6.trans_eq ?_
      rw [pow_succ]
      ring
    refine (Finset.sum_le_sum h2).trans_eq ?_
    rw [← Finset.mul_sum, ← add_pow]
    congr 2
    push_cast
    ring

/-! ## The cutoff -/

/-- The linear part of the factor `p` of the cutoff. -/
noncomputable def ridgeSlope (w : Fin d → ℝ) (p : Fin d × Bool) : ℝ :=
  (if p.2 then -3 else 3) / w p.1

/-- The product cutoff about `y₁` in the frame `O`, equal to one for the half-sides `r i + w i / 3`
and zero outside the half-sides `r i + 2 w i / 3`. -/
noncomputable def boxCutoff (O : Mat d) (y₁ : Vec d) (r w : Fin d → ℝ) (y : Vec d) : ℝ :=
  ∏ p : Fin d × Bool,
    Real.smoothTransition (2 + 3 * r p.1 / w p.1 + ridgeSlope w p * (Oᵀ *ᵥ (y - y₁)) p.1)

variable {O : Mat d} {y₁ : Vec d} {r w : Fin d → ℝ}

theorem contDiff_boxCutoff (O : Mat d) (y₁ : Vec d) (r w : Fin d → ℝ) :
    ContDiff ℝ ∞ (boxCutoff O y₁ r w) := by
  refine contDiff_prod fun p _ => Real.smoothTransition.contDiff.comp ?_
  refine contDiff_const.add (contDiff_const.mul ?_)
  simp only [mulVec, dotProduct, Pi.sub_apply]
  exact ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_apply ℝ ℝ j).sub contDiff_const)

theorem boxCutoff_nonneg (y : Vec d) : 0 ≤ boxCutoff O y₁ r w y :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem boxCutoff_le_one (y : Vec d) : boxCutoff O y₁ r w y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    fun _ _ => Real.smoothTransition.le_one _

theorem boxCutoff_eq_one (hw : ∀ i, 0 < w i) {y : Vec d}
    (hy : ∀ i, |(Oᵀ *ᵥ (y - y₁)) i| ≤ r i + w i / 3) : boxCutoff O y₁ r w y = 1 := by
  refine Finset.prod_eq_one fun p _ => Real.smoothTransition.one_of_one_le ?_
  have hwp := hw p.1
  have h := abs_le.1 (hy p.1)
  set s := (Oᵀ *ᵥ (y - y₁)) p.1 with hs
  have key : 2 + 3 * r p.1 / w p.1 + ridgeSlope w p * s =
      1 + 3 * (r p.1 + w p.1 / 3 + (if p.2 then -s else s)) / w p.1 := by
    unfold ridgeSlope
    split_ifs <;> field_simp <;> ring
  rw [key]
  refine le_add_of_nonneg_right (div_nonneg ?_ hwp.le)
  split_ifs <;> linarith [h.1, h.2]

theorem abs_le_of_boxCutoff_ne_zero (hw : ∀ i, 0 < w i) {y : Vec d}
    (hy : boxCutoff O y₁ r w y ≠ 0) (i : Fin d) :
    |(Oᵀ *ᵥ (y - y₁)) i| ≤ r i + 2 * w i / 3 := by
  have hwi := hw i
  have h : ∀ b : Bool,
      0 < 2 + 3 * r i / w i + ridgeSlope w (i, b) * (Oᵀ *ᵥ (y - y₁)) i := by
    intro b
    by_contra hn
    exact hy (Finset.prod_eq_zero (Finset.mem_univ (i, b))
      (Real.smoothTransition.zero_of_nonpos (not_lt.1 hn)))
  set s := (Oᵀ *ᵥ (y - y₁)) i with hs
  have h1 := h true
  have h2 := h false
  unfold ridgeSlope at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  have e1 : 2 + 3 * r i / w i + -3 / w i * s = (2 * w i + 3 * r i - 3 * s) / w i := by
    field_simp
    ring
  have e2 : 2 + 3 * r i / w i + 3 / w i * s = (2 * w i + 3 * r i + 3 * s) / w i := by
    field_simp
  rw [e1] at h1
  rw [e2] at h2
  have h3 := (div_pos_iff_of_pos_right hwi).1 h1
  have h4 := (div_pos_iff_of_pos_right hwi).1 h2
  rw [abs_le]
  constructor <;> linarith

/-- Every derivative of the cutoff after a linear change of variables `v ↦ y + T v` with
`|(Oᵀ T v)_i| ≤ σ w_i ‖v‖` is bounded by a power of `σ`. -/
theorem norm_iteratedFDeriv_boxCutoff_le {B : ℝ} {n : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k Real.smoothTransition x‖ ≤ B)
    (hw : ∀ i, 0 < w i) (T : E →L[ℝ] Vec d) {σ : ℝ} (hσ : 0 ≤ σ)
    (hT : ∀ v i, |(Oᵀ *ᵥ T v) i| ≤ σ * w i * ‖v‖) (y : Vec d) {k : ℕ} (hk : k ≤ n) (v : E) :
    ‖iteratedFDeriv ℝ k (fun v => boxCutoff O y₁ r w (y + T v)) v‖ ≤
      B ^ (2 * d) * (6 * d * σ) ^ k := by
  set Φ : Fin d → Vec d →L[ℝ] ℝ := fun i =>
    ∑ j, Oᵀ i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j with hΦ
  have hΦa : ∀ (i : Fin d) (u : Vec d), Φ i u = (Oᵀ *ᵥ u) i := by
    intro i u
    simp only [hΦ, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, mulVec, dotProduct]
  set L : Fin d × Bool → E →L[ℝ] ℝ := fun p => ridgeSlope w p • (Φ p.1).comp T with hL
  set c : Fin d × Bool → ℝ := fun p =>
    2 + 3 * r p.1 / w p.1 + ridgeSlope w p * (Oᵀ *ᵥ (y - y₁)) p.1 with hc
  have h1 : (fun v => boxCutoff O y₁ r w (y + T v)) =
      fun v => ∏ p : Fin d × Bool, Real.smoothTransition (c p + L p v) := by
    funext v
    refine Finset.prod_congr rfl fun p _ => ?_
    congr 1
    have h2 : y + T v - y₁ = (y - y₁) + T v := by abel
    rw [h2, mulVec_add]
    simp only [hc, hL, _root_.smul_apply, ContinuousLinearMap.comp_apply, hΦa,
      smul_eq_mul, Pi.add_apply]
    ring
  have hLn : ∀ p, ‖L p‖ ≤ 3 * σ := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hwp := hw p.1
    have h3 : |ridgeSlope w p| = 3 / w p.1 := by
      unfold ridgeSlope
      split_ifs <;> rw [abs_div, abs_of_pos hwp] <;> norm_num
    simp only [hL, _root_.smul_apply, ContinuousLinearMap.comp_apply, hΦa,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, h3]
    refine (mul_le_mul_of_nonneg_left (hT v p.1) (by positivity)).trans_eq ?_
    field_simp
  rw [h1]
  have h4 := norm_iteratedFDeriv_prod_ridge_le hB1 (by positivity : (0 : ℝ) ≤ 3 * σ) hB c L hLn
    Finset.univ k hk v
  have h5 : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [h5] at h4
  refine h4.trans_eq ?_
  push_cast
  ring

end HDHC.K11
