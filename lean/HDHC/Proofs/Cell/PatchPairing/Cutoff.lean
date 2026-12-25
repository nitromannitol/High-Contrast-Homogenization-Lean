module

public import HDHC.Proofs.Cell.PatchPairing.Geometry
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A patch function, extended to a Lipschitz function on `ℝ^d`

A patch function is continuous on the closed cell and `C²` on every closed cube of side `r`. It is
Lipschitz on the closed cell with constant `κ / r`; composed with the projection on the cell it is
Lipschitz on `ℝ^d`.
-/

public section

open MeasureTheory Set Filter Topology

namespace HDHC.C6

variable {d : ℕ}

/-- The projection of `ℝ^d` on the closed unit cell, coordinate by coordinate. -/
noncomputable def clamp (z : Fin d → ℤ) (x : Vec d) : Vec d :=
  fun j => max (base z j) (min (x j) (base z j + 1))

theorem lipschitz_clamp (z : Fin d → ℤ) : LipschitzWith 1 (clamp z) :=
  LipschitzWith.mk_one fun x y => by
    refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    have h := ((LipschitzWith.id.min_const (base z j + 1)).const_max (base z j)).dist_le_mul
      (x j) (y j)
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans (dist_le_pi_dist x y j)

theorem clamp_mem (z : Fin d → ℤ) (x : Vec d) : clamp z x ∈ (unitCell z).toBox.closedSet := by
  intro j
  rw [cell_lo, cell_hi]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clamp_of_mem {z : Fin d → ℤ} {x : Vec d} (hx : x ∈ (unitCell z).toBox.closedSet) :
    clamp z x = x := by
  funext j
  have h := hx j
  rw [cell_lo, cell_hi] at h
  unfold clamp
  rw [min_eq_left h.2, max_eq_right h.1]

/-- A function continuous on a convex set and Lipschitz on each of finitely many closed sets
that cover it is Lipschitz between the ends. -/
theorem abs_sub_le_of_cover {ι : Type*} [Finite ι] {f : Vec d → ℝ} {S : Set (Vec d)}
    (hS : Convex ℝ S) (hf : ContinuousOn f S) {C : ι → Set (Vec d)}
    (hC : ∀ i, IsClosed (C i)) (hcov : S ⊆ ⋃ i, C i) {K : ℝ}
    (hK : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, |f y - f x| ≤ K * ‖y - x‖) {a b : Vec d}
    (ha : a ∈ S) (hb : b ∈ S) : |f b - f a| ≤ K * ‖b - a‖ := by
  set γ : ℝ → Vec d := fun t => a + t • (b - a) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγS : MapsTo γ (Icc 0 1) S := fun t ht => hS.add_smul_sub_mem ha hb ht
  have hgc : ContinuousOn (fun t => |f (γ t) - f a|) (Icc 0 1) :=
    ((hf.comp hγc.continuousOn hγS).sub continuousOn_const).abs
  have hclosed : IsClosed ({t : ℝ | |f (γ t) - f a| ≤ K * ‖b - a‖ * t} ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hgc (by fun_prop)
  have key : Icc (0 : ℝ) 1 ⊆ {t : ℝ | |f (γ t) - f a| ≤ K * ‖b - a‖ * t} := by
    refine hclosed.Icc_subset_of_forall_exists_gt (by simp [hγ]) fun t ht u hu => ?_
    obtain ⟨htS, ht0, ht1⟩ := ht
    have hnear : ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t (min u 1) :=
      Ioc_mem_nhdsGT (lt_min hu ht1)
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ s in 𝓝[>] t, γ s ∈ C i := by
      by_contra h
      push Not at h
      obtain ⟨s, hs, hsC⟩ := (hnear.and (eventually_all.2 h)).exists
      have hsS : γ s ∈ S := hγS ⟨ht0.trans hs.1.le, hs.2.trans (min_le_right _ _)⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hsS)
      exact hsC i hi
    have htC : γ t ∈ C i :=
      (hC i).mem_of_frequently_of_tendsto hi (hγc.continuousWithinAt.tendsto)
    obtain ⟨s, hsC, hs⟩ := (hi.and_eventually hnear).exists
    refine ⟨s, ?_, hs.1, hs.2.trans (min_le_left _ _)⟩
    have h1 := hK i _ htC _ hsC
    have h2 : ‖γ s - γ t‖ = (s - t) * ‖b - a‖ := by
      have : γ s - γ t = (s - t) • (b - a) := by
        simp only [hγ, sub_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.1.le)]
    rw [h2] at h1
    change |f (γ s) - f a| ≤ K * ‖b - a‖ * s
    have h3 := abs_sub_le (f (γ s)) (f (γ t)) (f a)
    have h4 : |f (γ t) - f a| ≤ K * ‖b - a‖ * t := htS
    calc |f (γ s) - f a| ≤ K * ((s - t) * ‖b - a‖) + K * ‖b - a‖ * t := by
          linarith only [h1, h3, h4]
      _ = K * ‖b - a‖ * s := by ring
  have h := key (right_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = b := by simp [hγ]
  simpa [h1] using h

/-- The data of a patch function after the extension: `χ` agrees with `ψ` on the closed cell, is
bounded by `κ`, is `κ / r`-Lipschitz on `ℝ^d`, and on every cube of side `r` it has the derivative
of a `C²` function whose derivative is `κ / r²`-Lipschitz there. -/
structure IsCutoff (z : Fin d → ℤ) (κ : ℝ) (k : ℕ) (χ : Vec d → ℝ) : Prop where
  bound : ∀ x, |χ x| ≤ κ
  lip : LipschitzWith (κ / mesh k).toNNReal χ
  piece : ∀ m : Fin d → Fin (3 ^ k), ∃ φ : Vec d → ℝ,
    (∀ x ∈ (sub z k m).toSet, fderiv ℝ χ x = fderiv ℝ φ x) ∧
    (∀ x ∈ (sub z k m).toBox.closedSet, ‖fderiv ℝ φ x‖ ≤ κ / mesh k) ∧
    ∀ x ∈ (sub z k m).toBox.closedSet, ∀ y ∈ (sub z k m).toBox.closedSet,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ κ / mesh k ^ 2 * ‖x - y‖

theorem convex_closedSet (O : Box d) : Convex ℝ O.closedSet := by
  rw [O.closedSet_eq_Icc]; exact convex_Icc _ _

theorem exists_cutoff {z : Fin d → ℤ} {κ : ℝ} (hκ : 0 ≤ κ) {k : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsPatchFunction (unitCell z) κ (mesh k) ψ) :
    ∃ χ : Vec d → ℝ, (∀ x ∈ (unitCell z).toBox.closedSet, χ x = ψ x) ∧ IsCutoff z κ k χ := by
  have hr := mesh_pos k
  choose φ hφ hφψ using fun m : Fin d → Fin (3 ^ k) =>
    hψ.smooth (sub z k m) (descendant_sub z k m) rfl
  have hfd : ∀ m, ∀ x ∈ (sub z k m).toBox.closedSet, ‖fderiv ℝ (φ m) x‖ ≤ κ / mesh k := by
    intro m x hx
    have h := (hφψ m x hx).2 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one, pow_one] at h
  have hlipC : ∀ m, ∀ x ∈ (sub z k m).toBox.closedSet, ∀ y ∈ (sub z k m).toBox.closedSet,
      |ψ y - ψ x| ≤ κ / mesh k * ‖y - x‖ := by
    intro m x hx y hy
    rw [(hφψ m x hx).1, (hφψ m y hy).1, ← Real.norm_eq_abs]
    exact (convex_closedSet _).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => ((hφ m).differentiable (by norm_num)) w) (hfd m) hx hy
  have hcov : (unitCell z).toBox.closedSet ⊆ ⋃ m, (sub z k m).toBox.closedSet := fun x hx =>
    mem_iUnion.2 (exists_mem_closed_sub k hx)
  have hlipQ : ∀ x ∈ (unitCell z).toBox.closedSet, ∀ y ∈ (unitCell z).toBox.closedSet,
      |ψ y - ψ x| ≤ κ / mesh k * ‖y - x‖ := fun x hx y hy =>
    abs_sub_le_of_cover (convex_closedSet _) hψ.continuousOn
      (fun m => (sub z k m).toBox.isCompact_closedSet.isClosed)
      hcov hlipC hx hy
  refine ⟨ψ ∘ clamp z, fun x hx => by simp [clamp_of_mem hx], fun x => ?_, ?_, fun m => ?_⟩
  · have hx := clamp_mem z x
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hcov hx)
    have h := (hφψ m _ hm).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, pow_zero, div_one, Real.norm_eq_abs] at h
    rwa [Function.comp_apply, (hφψ m _ hm).1]
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hK : 0 ≤ κ / mesh k := div_nonneg hκ hr.le
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, dist_eq_norm]
    refine (hlipQ _ (clamp_mem z y) _ (clamp_mem z x)).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    have h := (lipschitz_clamp z).dist_le_mul x y
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
  · refine ⟨φ m, fun x hx => ?_, hfd m, fun x hx y hy => ?_⟩
    · refine EventuallyEq.fderiv_eq ?_
      filter_upwards [(sub z k m).toBox.isOpen_toSet.mem_nhds hx] with w hw
      have hw' := (sub z k m).toBox.toSet_subset_closedSet hw
      have hwQ := cube_closedSet_subset_cell (z := z) m hw'
      rw [Function.comp_apply, clamp_of_mem hwQ, (hφψ m w hw').1]
    · have hd : Differentiable ℝ (fderiv ℝ (φ m)) :=
        ((hφ m).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      have hbd : ∀ w ∈ (sub z k m).toBox.closedSet,
          ‖fderiv ℝ (fderiv ℝ (φ m)) w‖ ≤ κ / mesh k ^ 2 := by
        intro w hw
        have h := (hφψ m w hw).2 2 le_rfl
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
      exact (convex_closedSet _).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hd w) hbd hy hx

end HDHC.C6
