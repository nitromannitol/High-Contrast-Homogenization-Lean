module

public import HDHC.Proofs.Walk.InterpolationBounds.Facts
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Summation over cells and over terminals

Helpers for node (6.10): sums over the terminals `𝒳` against sums over the cells, and the absolute
convergence of `Σ_C ⟨𝖠_C v, h⟩` for `v` of linear growth and `h` with all polynomial moments.
-/

@[expose] public section

open Matrix

namespace HDHC.Change

variable {d n : ℕ}

/-- `1 + |z|`. -/
noncomputable def rho (z : Fin d → ℤ) : ℝ := 1 + ‖intVec z‖

theorem one_le_rho (z : Fin d → ℤ) : 1 ≤ rho z := le_add_of_nonneg_right (norm_nonneg _)

theorem rho_pos (z : Fin d → ℤ) : 0 < rho z := zero_lt_one.trans_le (one_le_rho z)

theorem rho_le_of_mem {k : ℕ} {z w : Fin d → ℤ} (h : w ∈ latticeBox k z) :
    rho w ≤ (1 + k) * rho z := by
  have h1 : ‖intVec w‖ ≤ ‖intVec z‖ + k := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) k.cast_nonneg)).2 fun i => ?_
    have h2 := Interp.mem_latticeBox.1 h i
    have h3 : |(w i : ℝ) - z i| ≤ k := by
      have h4 : |w i - z i| ≤ (k : ℤ) := abs_le.2 (by omega)
      exact_mod_cast h4
    have h5 : ‖intVec z i‖ ≤ ‖intVec z‖ := norm_le_pi_norm _ i
    have h6 := norm_le_norm_add_norm_sub' (intVec w i) (intVec z i)
    have h7 : ‖intVec w i - intVec z i‖ ≤ k := h3
    exact h6.trans (add_le_add h5 h7)
  have h8 : (0 : ℝ) ≤ k * ‖intVec z‖ := mul_nonneg k.cast_nonneg (norm_nonneg _)
  unfold rho
  nlinarith

theorem rho_glue_le (z : Fin d → ℤ) (a : Terminal d n) : rho (glue z a).1 ≤ 2 * rho z := by
  have h := rho_le_of_mem (Interp.glue_fst_mem (Interp.self_mem_latticeBox 0 z) a)
  norm_num at h
  exact h

theorem le_rho_glue (z : Fin d → ℤ) (a : Terminal d n) : rho z ≤ 2 * rho (glue z a).1 := by
  have h : z ∈ latticeBox 1 (glue z a).1 := Interp.mem_latticeBox.2 fun i => by
    have h1 := Interp.mem_latticeBox.1
      (Interp.glue_fst_mem (Interp.self_mem_latticeBox 0 z) a) i
    push_cast at h1 ⊢
    omega
  have h2 := rho_le_of_mem h
  norm_num at h2
  exact h2

theorem norm_point_sub_le (x : Contact d n) : ‖x.point - intVec x.1‖ ≤ 1 := by
  have h : x = glue x.1 ⟨x.2.1, true, x.2.2⟩ := by simp [glue]
  have h2 : x.point = intVec x.1 + (⟨x.2.1, true, x.2.2⟩ : Terminal d n).point := rfl
  rw [h2, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  exact (Terminal.point_mem _ i).trans (by norm_num)

theorem rho_le_point (x : Contact d n) : rho x.1 ≤ 2 * (1 + ‖x.point‖) := by
  have h := norm_le_norm_add_norm_sub' (intVec x.1) x.point
  rw [norm_sub_rev] at h
  have h2 := norm_point_sub_le x
  have h3 := norm_nonneg x.point
  unfold rho; linarith

theorem point_le_rho (x : Contact d n) : 1 + ‖x.point‖ ≤ 2 * rho x.1 := by
  have h := norm_le_norm_add_norm_sub' x.point (intVec x.1)
  have h2 := norm_point_sub_le x
  have h3 := norm_nonneg (intVec x.1)
  unfold rho; linarith

/-! ## Sums over cells -/

theorem summable_glue_apply {g : Contact d n → ℝ} (hg : Summable g) (a : Terminal d n) :
    Summable fun z => g (glue z a) := by
  refine hg.comp_injective (i := fun z => glue z a) fun z z' h => ?_
  have h1 := congrArg Prod.fst h
  simp only [glue] at h1
  split_ifs at h1
  · exact h1
  · exact sub_left_injective h1

theorem summable_sum_glue {g : Contact d n → ℝ} (hg : Summable g) :
    Summable fun z => ∑ a, g (glue z a) :=
  summable_sum fun a _ => summable_glue_apply hg a

theorem summable_prod_face {g : Contact d n → ℝ} (hg : Summable g) :
    Summable (fun z => faceSum z g) ∧ ∑' z, faceSum z g = ∑' x, g x := by
  have h1 : ∀ z, HasSum (fun s => g (z, s)) (faceSum z g) := fun z => hasSum_fintype _
  have h2 := hg.hasSum.prod_fiberwise h1
  exact ⟨h2.summable, h2.tsum_eq⟩

/-- `Σ_x v(x) (Σ_{C ∋ x} f_C(x)) = Σ_C ⟨f_C, v⟩` if the double sum converges absolutely. -/
theorem tsum_mul_glueSum (f : (Fin d → ℤ) → Terminal d n → ℝ) (v : Contact d n → ℝ)
    (h : Summable fun z => ∑ a, |f z a * v (glue z a)|) :
    Summable (fun z => f z ⬝ᵥ cellVolt v z) ∧
      Summable (fun x => v x * glueSum f x) ∧
      ∑' x, v x * glueSum f x = ∑' z, f z ⬝ᵥ cellVolt v z := by
  classical
  set F : (Fin d → ℤ) × Terminal d n → ℝ := fun p => v (glue p.1 p.2) * f p.1 p.2 with hF
  have hFs : Summable F := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun _ => Summable.of_finite, ?_⟩
    refine h.congr fun z => ?_
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, mul_comm]
  have hcell : ∀ z, HasSum (fun a => F (z, a)) (f z ⬝ᵥ cellVolt v z) := fun z => by
    have e : f z ⬝ᵥ cellVolt v z = ∑ a, F (z, a) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [e]; exact hasSum_fintype _
  have h1 := hFs.hasSum.prod_fiberwise hcell
  have h2 := hFs.hasSum.tsum_fiberwise fun p => glue p.1 p.2
  have h3 : ∀ x, (∑' p : (fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2) ⁻¹' {x}, F p) =
      v x * glueSum f x := by
    intro x
    set S := (fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2) ⁻¹' {x} with hS
    set G : (Fin d → ℤ) × Terminal d n → ℝ :=
      fun p => if glue p.1 p.2 = x then f p.1 p.2 else 0 with hG
    have hfin : G.support.Finite := by
      refine Set.Finite.subset (Finset.finite_toSet
        (Finset.univ.image fun a : Terminal d n =>
          ((if a.positive then x.1 else x.1 + Pi.single a.dir 1 : Fin d → ℤ), a))) fun p hp => ?_
      have hp' : glue p.1 p.2 = x := by
        by_contra hc
        exact hp (ite_eq_right hc)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, ?_⟩)
      have h4 := congrArg Prod.fst hp'
      simp only [glue] at h4
      refine Prod.ext ?_ rfl
      dsimp only
      rw [← h4]
      split_ifs
      · rfl
      · rw [sub_add_cancel]
    have hGs : Summable G := summable_of_hasFiniteSupport hfin
    have e1 : (∑' p : S, F p) = ∑' p, S.indicator (fun p => v x * G p) p := by
      rw [← tsum_subtype]
      refine tsum_congr fun p => ?_
      have hp : glue (p : (Fin d → ℤ) × Terminal d n).1 (p : (Fin d → ℤ) × Terminal d n).2 = x :=
        p.2
      simp only [hF, hG, hp, ite_true]
    have e2 : S.indicator (fun p => v x * G p) = fun p => v x * G p := by
      refine Set.indicator_eq_self.2 fun p hp => ?_
      by_contra hc
      have hc' : ¬glue p.1 p.2 = x := hc
      exact hp (by simp only [hG, ite_eq_right hc', mul_zero])
    rw [e1, e2, tsum_mul_left, hGs.tsum_prod]
    exact congrArg _ (tsum_congr fun z => by rw [tsum_fintype])
  simp only [h3] at h2
  exact ⟨h1.summable, h2.summable, h2.tsum_eq.trans h1.tsum_eq.symm⟩

/-! ## Growth and decay -/

/-- `v` grows at most linearly. -/
def IsLinGrowth (v : Contact d n → ℝ) : Prop := ∃ C : ℝ, ∀ x, |v x| ≤ C * rho x.1

/-- All polynomial moments of `h` in `ℓ¹(m)` are finite. -/
def IsRapid (m h : Contact d n → ℝ) : Prop :=
  ∀ q : ℕ, Summable fun x => m x * rho x.1 ^ q * |h x|

theorem IsLinGrowth.of_bounded {v : Contact d n → ℝ} {M : ℝ} (h : ∀ x, |v x| ≤ M) :
    IsLinGrowth v :=
  ⟨M, fun x => (h x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h x)) (one_le_rho _))⟩

theorem IsLinGrowth.add {u v : Contact d n → ℝ} (hu : IsLinGrowth u) (hv : IsLinGrowth v) :
    IsLinGrowth fun x => u x + v x := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  refine ⟨C + D, fun x => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC x) (hD x)

theorem IsLinGrowth.sub {u v : Contact d n → ℝ} (hu : IsLinGrowth u) (hv : IsLinGrowth v) :
    IsLinGrowth fun x => u x - v x := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  refine ⟨C + D, fun x => (abs_sub _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC x) (hD x)

theorem isLinGrowth_linear (p : Vec d) :
    IsLinGrowth fun x : Contact d n => vecDot p x.point := by
  refine ⟨2 * ∑ i, |p i|, fun x => ?_⟩
  have h1 : |vecDot p x.point| ≤ (∑ i, |p i|) * ‖x.point‖ := by
    rw [vecDot, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x.point i) (abs_nonneg _)
  have h2 := point_le_rho x
  have h3 : 0 ≤ ∑ i, |p i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) h3

variable {m h : Contact d n → ℝ}

theorem IsRapid.summable_mul (hm : ∀ x, 0 ≤ m x) (hh : IsRapid m h) {v : Contact d n → ℝ}
    (hv : IsLinGrowth v) : Summable fun x => m x * v x * h x := by
  obtain ⟨C, hC⟩ := hv
  refine Summable.of_norm_bounded ((hh 1).mul_left C) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hm x), pow_one]
  calc m x * |v x| * |h x| ≤ m x * (C * rho x.1) * |h x| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x) (hm x)) (abs_nonneg _)
    _ = C * (m x * rho x.1 * |h x|) := by ring

/-! ## Cell maps -/

theorem entry_le {A : CellMap d n} (hA : IsNetwork A) {κ₀ : ℝ}
    (hr : ∀ a, A a a ≤ κ₀ * contactArea d n) (a b : Terminal d n) :
    |A a b| ≤ κ₀ * contactArea d n := by
  classical
  have h1 : A a a = ∑ c ∈ Finset.univ.erase a, -A a c := by
    have h := Finset.add_sum_erase Finset.univ (fun c => A a c) (Finset.mem_univ a)
    rw [hA.row_sum] at h
    rw [Finset.sum_neg_distrib]; linarith
  have h2 : ∀ c ∈ Finset.univ.erase a, 0 ≤ -A a c := fun c hc =>
    neg_nonneg.2 (hA.offDiag_nonpos a c (Finset.ne_of_mem_erase hc).symm)
  have h3 : 0 ≤ A a a := h1 ▸ Finset.sum_nonneg h2
  by_cases hab : a = b
  · subst hab; rw [abs_of_nonneg h3]; exact hr a
  · rw [abs_of_nonpos (hA.offDiag_nonpos a b hab)]
    refine le_trans ?_ (hr a)
    rw [h1]
    exact Finset.single_le_sum h2 (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩)

/-- `Σ_C Σ_{x, y ∈ ∂C} ω |v(x)| |h(y)|` converges. -/
theorem summable_cross {v : Contact d n → ℝ} (hm : ∀ x, contactArea d n ≤ m x)
    (hh : IsRapid m h) (hv : IsLinGrowth v) :
    Summable fun z => ∑ a, ∑ b,
      contactArea d n * |v (glue z a)| * |h (glue z b)| := by
  obtain ⟨C, hC⟩ := hv
  have hω := contactArea_pos d n
  have hm0 : ∀ x, 0 ≤ m x := fun x => hω.le.trans (hm x)
  have h1 := (summable_sum_glue (hh 1)).mul_left
    (4 * |C| * Fintype.card (Terminal d n))
  refine Summable.of_nonneg_of_le (fun z => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => by positivity) (fun z => ?_) h1
  have e : 4 * |C| * Fintype.card (Terminal d n) *
        (∑ b, m (glue z b) * rho (glue z b).1 ^ 1 * |h (glue z b)|) =
      ∑ _a : Terminal d n, ∑ b,
        4 * |C| * (m (glue z b) * rho (glue z b).1 * |h (glue z b)|) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, pow_one]
    ring
  rw [e]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h2 : |v (glue z a)| ≤ 4 * |C| * rho (glue z b).1 := by
    refine (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (rho_pos _).le).trans ?_)
    have h3 := rho_glue_le z a
    have h4 := le_rho_glue z b
    calc |C| * rho (glue z a).1 ≤ |C| * (4 * rho (glue z b).1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = 4 * |C| * rho (glue z b).1 := by ring
  calc contactArea d n * |v (glue z a)| * |h (glue z b)|
      ≤ m (glue z b) * (4 * |C| * rho (glue z b).1) * |h (glue z b)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hm _) h2 (abs_nonneg _) (hm0 _)) (abs_nonneg _)
    _ = 4 * |C| * (m (glue z b) * rho (glue z b).1 * |h (glue z b)|) := by ring

/-- The absolute convergence of `Σ_C ⟨𝖠_C v, h⟩` and of `Σ_C ⟨𝖠_C^T h, v⟩`. -/
theorem summable_cellMap {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {κ₀ : ℝ}
    (hr : ∀ z a, A z a a ≤ κ₀ * contactArea d n) {v : Contact d n → ℝ}
    (hm : ∀ x, contactArea d n ≤ m x) (hh : IsRapid m h) (hv : IsLinGrowth v) :
    (Summable fun z => ∑ a, |(A z *ᵥ cellVolt v z) a * h (glue z a)|) ∧
      Summable fun z => ∑ a, |((A z)ᵀ *ᵥ cellVolt h z) a * v (glue z a)| := by
  have hs := (summable_cross hm hh hv).mul_left |κ₀|
  have hω := contactArea_pos d n
  have hbound : ∀ (z) (a b : Terminal d n), |A z a b| ≤ |κ₀| * contactArea d n := fun z a b =>
    (entry_le (hA z) (hr z) a b).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hω.le)
  constructor
  · refine Summable.of_nonneg_of_le (fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun z => ?_) hs
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, mulVec, dotProduct, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound z a b)
      (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    simp only [cellVolt]; ring
  · refine Summable.of_nonneg_of_le (fun z => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun z => ?_) hs
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, mulVec, dotProduct, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul, transpose_apply]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound z b a)
      (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    simp only [cellVolt]; ring

end HDHC.Change
