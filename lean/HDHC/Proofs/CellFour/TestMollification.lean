module

public import HDHC.Proofs.CellFour.TestMollification.Averages
public import HDHC.Statements.CellFour.TestMollification

/-!
# Smoothing of tests

Each voltage gradient is extended by its value at the nearest point of the cell and convolved in
space and voltage with a mollifier of small radius.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution

namespace HDHC

namespace CellD.TestMollification

variable {d m : ℕ}

/-- The point of a node lies in the cell. -/
theorem point_mem {b N : ℕ} (p : InnerNode d b N) : p.point ∈ closedCell d := by
  intro i
  have hm : 0 < mesh (b * p.depth) := by unfold mesh; positivity
  have h1 : ((p.idx i : ℕ) : ℝ) + 1 ≤ 3 ^ (b * p.depth) := by
    exact_mod_cast Nat.succ_le_of_lt (p.idx i).isLt
  have h2 : (3 : ℝ) ^ (b * p.depth) * mesh (b * p.depth) = 1 :=
    mul_inv_cancel₀ (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h1 hm.le
  rw [h2] at h3
  have h4 : 0 ≤ (((p.idx i : ℕ) : ℝ) + 1 / 2) * mesh (b * p.depth) :=
    mul_nonneg (by positivity) hm.le
  refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [InnerNode.point] <;> linarith

/-- The numerical inequality of the node bound. -/
theorem node_arith {A B Z M η h e r : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hη : 0 ≤ η) (hh : 0 ≤ h)
    (he : 0 ≤ e) (h1 : 2 * e ≤ η) (h2 : r + 2 * e * (M + Z + r) ≤ η * h) (hB : B ≤ A + r)
    {T : ℝ} (hT : T ≤ A + Z + r) :
    2 * e * (M + T) + B + h * M ≤ (1 + η) * (A + h * (M + η)) := by
  have h3 : 2 * e * (M + T) ≤ 2 * e * (M + A + Z + r) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : 2 * e * A ≤ η * A := mul_le_mul_of_nonneg_right h1 hA
  have h5 : 0 ≤ h * η * (η + M) := mul_nonneg (mul_nonneg hh hη) (add_nonneg hη hM)
  nlinarith

end CellD.TestMollification

open CellD.TestMollification in
theorem TestMollification.proof : TestMollification.Stmt := by
  intro d b N m β L M ζ u hβ hL hM hu η r hη
  set Z := ∑ p : InnerNode d b N, ‖ζ p‖ with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmesh : ∀ n, 0 < mesh n := fun n => by unfold mesh; positivity
  set D₁ := 1 + 2 * √d * (M + Z + 1) with hD₁
  set D₂ := 1 + L + β * 2 ^ N * √d * (M + |r|) with hD₂
  have hD₁0 : 0 < D₁ := by
    have : 0 ≤ 2 * √d * (M + Z + 1) := by positivity
    linarith
  have hspace : 0 ≤ β * 2 ^ N * √d * (M + |r|) := by positivity
  have hD₂0 : 0 < D₂ := by linarith
  set ρ := min 1 (min (η * mesh (b * N) / D₁) (η / D₂)) with hρ
  have hρ0 : 0 < ρ :=
    lt_min one_pos (lt_min (div_pos (mul_pos hη (hmesh _)) hD₁0) (div_pos hη hD₂0))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρ₁ : ρ * D₁ ≤ η * mesh (b * N) :=
    (le_div_iff₀ hD₁0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₂ : ρ * D₂ ≤ η := (le_div_iff₀ hD₂0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hmesh1 : mesh (b * N) ≤ 1 := by
    unfold mesh
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hρη : ρ ≤ η := by
    have h1 : ρ * 1 ≤ ρ * D₂ := mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    linarith
  have h2ρ : 2 * (√d * ρ) ≤ η := by
    have h1 : 2 * √d * 1 ≤ D₁ := by
      have : 2 * √d * 1 ≤ 2 * √d * (M + Z + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hρ0.le
    have h3 := mul_le_mul_of_nonneg_left hmesh1 hη.le
    linarith
  let φ : ContDiffBump (0 : Vec d × Volt m) := ⟨ρ / 2, ρ, half_pos hρ0, half_lt_self hρ0⟩
  have hφ : φ.rOut = ρ := rfl
  have hκ : ∀ j : ℕ, 0 ≤ β * 2 ^ j := fun j => by positivity
  have htest := hu.isTest
  have hc : ∀ j ≤ N, Continuous (ext (u j)) := fun j hj => continuous_ext (htest j hj) (hκ j) hM
  refine ⟨fun j x a => av φ (ext (u j)) (x, a), fun j hj => contDiff_av φ (hc j hj),
    ⟨fun j hj => ?_, fun p a => ?_⟩, fun j hj x hx a ha => ?_⟩
  · refine isTestFunction_av φ (htest j hj) (hκ j) hL hM ?_ (hφ.trans_le hρη)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hβ (by linarith)) (by positivity)
  · have hj : p.depth ≤ N := p.gen.isLt
    have hj1 : p.depth - 1 ≤ N := (Nat.sub_le _ _).trans hj
    have h0 : 0 ≤ (1 + η) * β * 2 ^ p.depth := by
      have : 0 ≤ 1 + η := by linarith
      positivity
    refine norm_av_sub_le φ (hc _ hj) (hc _ hj1) fun s hs => ?_
    rw [hφ] at hs
    have hs1 : ‖s.1‖ ≤ ρ := (norm_fst_le s).trans hs
    have hs2 : ‖s.2‖ ≤ ρ := (norm_snd_le s).trans hs
    set y := clamp (p.point - s.1) with hy
    set a' := a - s.2 with ha'
    set e := √d * ρ with he
    have hye : eucDist y p.point ≤ e := by
      have h1 := eucDist_clamp (p.point - s.1) p.point
      rw [clamp_of_mem (point_mem p)] at h1
      exact h1.trans ((eucDist_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)))
    have hye' : eucDist p.point y ≤ e := by
      have h1 : eucDist p.point y = eucDist y p.point := by
        unfold eucDist vecNormSq vecDot
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      rwa [h1]
    have hspat : ∀ j ≤ N, ∀ x ∈ closedCell d, ∀ x' ∈ closedCell d, eucDist x x' ≤ e →
        ‖u j x a' - u j x' a'‖ ≤ β * 2 ^ j * e * (M + ‖a'‖) := fun j hj x hx x' hx' hd =>
      ((htest j hj).spatial x hx x' hx' a').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (hκ j)) (add_nonneg hM (norm_nonneg _)))
    have h1 := hspat _ hj y (clamp_mem _) p.point (point_mem p) hye
    have h2 := hu.node p a'
    have h3 := hspat _ hj1 p.point (point_mem p) y (clamp_mem _) hye'
    have h4 : β * 2 ^ (p.depth - 1) * e * (M + ‖a'‖) ≤ β * 2 ^ p.depth * e * (M + ‖a'‖) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hβ) (by positivity)) (add_nonneg hM (norm_nonneg _))
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h5 : ‖ext (u p.depth) ((p.point, a) - s) - ext (u (p.depth - 1)) ((p.point, a) - s)‖ ≤
        β * 2 ^ p.depth * (2 * e * (M + ‖a'‖) + ‖a' - ζ p‖ + mesh (b * p.depth) * M) := by
      change ‖u p.depth y a' - u (p.depth - 1) y a'‖ ≤ _
      have h6 := norm_sub_le_norm_sub_add_norm_sub (u p.depth y a') (u p.depth p.point a')
        (u (p.depth - 1) y a')
      have h7 := norm_sub_le_norm_sub_add_norm_sub (u p.depth p.point a')
        (u (p.depth - 1) p.point a') (u (p.depth - 1) y a')
      linarith
    have hmeshp : mesh (b * N) ≤ mesh (b * p.depth) := by
      unfold mesh
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hj))
    have hζ : ‖ζ p‖ ≤ Z :=
      Finset.single_le_sum (f := fun q => ‖ζ q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)
    have h8 : ρ + 2 * e * (M + Z + ρ) ≤ η * mesh (b * p.depth) := by
      have h9 : 2 * e * (M + Z + ρ) ≤ 2 * e * (M + Z + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h10 : ρ + 2 * e * (M + Z + 1) = ρ * D₁ := by
        rw [he, hD₁]
        ring
      have h11 := mul_le_mul_of_nonneg_left hmeshp hη.le
      linarith
    have h12 : ‖a' - ζ p‖ ≤ ‖a - ζ p‖ + ρ := by
      rw [ha', sub_right_comm]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hs2)
    have h13 : ‖a'‖ ≤ ‖a - ζ p‖ + Z + ρ := by
      have h14 := norm_le_norm_add_norm_sub' a' (ζ p)
      linarith
    refine h5.trans ?_
    have h15 := node_arith (norm_nonneg (a - ζ p)) hM hη.le (hmesh (b * p.depth)).le
      (by positivity : (0 : ℝ) ≤ e) h2ρ h8 h12 h13
    refine (mul_le_mul_of_nonneg_left h15 (hκ _)).trans_eq ?_
    ring
  · have h1 : ext (u j) (x, a) = u j x a := by
      simp only [ext, clamp_of_mem hx]
    rw [← h1]
    refine norm_av_sub_const_le φ (hc j hj) fun s hs => ?_
    rw [hφ] at hs
    have hs1 : ‖s.1‖ ≤ ρ := (norm_fst_le s).trans hs
    have hs2 : ‖s.2‖ ≤ ρ := (norm_snd_le s).trans hs
    have h2 := ext_lipschitz (htest j hj) (x - s.1) (a - s.2) a
    rw [sub_sub_cancel_left, norm_neg] at h2
    have h3 := ext_spatial (htest j hj) (hκ j) hM (x - s.1) x a
    have h4 : β * 2 ^ j * eucDist (x - s.1) x * (M + ‖a‖) ≤
        β * 2 ^ N * (√d * ρ) * (M + |r|) := by
      refine mul_le_mul (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (hκ N)) ?_
        (add_nonneg hM (norm_nonneg _)) (mul_nonneg (hκ N) (by positivity))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hβ
      · exact (eucDist_sub_le _ _).trans (mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _))
      · exact add_le_add le_rfl (ha.trans (le_abs_self r))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ext (u j) (x - s.1, a)) _).trans ?_
    have h5 : L * ‖s.2‖ ≤ L * ρ := mul_le_mul_of_nonneg_left hs2 hL
    have h6 : L * ρ + β * 2 ^ N * (√d * ρ) * (M + |r|) + ρ = ρ * D₂ := by
      rw [hD₂]
      ring
    change ‖ext (u j) (x - s.1, a - s.2) - ext (u j) (x - s.1, a)‖ +
      ‖ext (u j) (x - s.1, a) - ext (u j) (x, a)‖ ≤ η
    linarith

end HDHC
