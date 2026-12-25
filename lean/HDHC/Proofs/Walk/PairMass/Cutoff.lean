module

public import HDHC.Proofs.Walk.PairMass.Network
public import HDHC.Proofs.Walk.UnitPriceBounds.DualEnergy

/-!
# The cutoff of one cell, and two finite-dimensional inequalities

Helper for (5.6), (5.7): the cutoff `χ = 1` on the cell `z₀`, `[χ] ≤ 1`, supported on the neighbors;
and the bound of `⟨w, B y - k⟩` by the price of `(y, k)`.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

/-- `χ(x) = min (1, (3/2 - |x - z₀|_∞)₊)`. -/
noncomputable def cutoff (z₀ : Fin d → ℤ) (x : Contact d n) : ℝ :=
  max 0 (min 1 (3 / 2 - ‖x.point - intVec z₀‖))

theorem cutoff_nonneg (z₀ : Fin d → ℤ) (x : Contact d n) : 0 ≤ cutoff z₀ x := le_max_left _ _

theorem cutoff_le_one (z₀ : Fin d → ℤ) (x : Contact d n) : cutoff z₀ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoff_glue (z₀ : Fin d → ℤ) (a : Terminal d n) : cutoff z₀ (glue z₀ a) = 1 := by
  have h := norm_glue_point_sub_le z₀ a
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem norm_lt_of_cutoff_ne_zero {z₀ : Fin d → ℤ} {x : Contact d n} (h : cutoff z₀ x ≠ 0) :
    ‖x.point - intVec z₀‖ < 3 / 2 := by
  by_contra h1
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  linarith [not_lt.1 h1]

/-- The cutoff vanishes on the terminals of the cells which are not neighbors of `z₀`. -/
theorem cutoff_eq_zero_of_notMem {z₀ z : Fin d → ℤ} {x : Contact d n} (hz : z ∈ contactCells x)
    (h : z ∉ latticeBox 1 z₀) : cutoff z₀ x = 0 := by
  by_contra h0
  have h1 := norm_lt_of_cutoff_ne_zero h0
  have h2 := le_norm_point_sub_of_notMem hz h
  push_cast at h2
  linarith

theorem abs_cutoff_sub_le (z₀ : Fin d → ℤ) (x y : Contact d n) :
    |cutoff z₀ x - cutoff z₀ y| ≤ ‖x.point - y.point‖ := by
  have h1 : |‖x.point - intVec z₀‖ - ‖y.point - intVec z₀‖| ≤ ‖x.point - y.point‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_sub_cancel_right]
  refine le_trans ?_ h1
  have h2 := abs_max_sub_max_le_abs (min 1 (3 / 2 - ‖x.point - intVec z₀‖))
    (min 1 (3 / 2 - ‖y.point - intVec z₀‖)) 0
  have h3 := abs_min_sub_min_le_max (1 : ℝ) (3 / 2 - ‖x.point - intVec z₀‖) 1
    (3 / 2 - ‖y.point - intVec z₀‖)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left,
    abs_sub_comm ‖y.point - intVec z₀‖] at h3
  rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h2
  exact h2.trans h3

theorem norm_point_sub_le_eucDist (a b : Terminal d n) :
    ‖a.point - b.point‖ ≤ eucDist a.point b.point := by
  rw [pi_norm_le_iff_of_nonneg (eucDist_nonneg _ _)]
  intro i
  rw [Real.norm_eq_abs, eucDist]
  refine Real.abs_le_sqrt ?_
  rw [vecNormSq, vecDot, sq]
  exact Finset.single_le_sum (f := fun j => (a.point - b.point) j * (a.point - b.point) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem hasLipBound_cutoff (z₀ z : Fin d → ℤ) :
    HasLipBound (cellVolt (cutoff z₀) z : Terminal d n → ℝ) 1 := by
  intro a b
  rw [one_mul]
  refine (abs_cutoff_sub_le z₀ _ _).trans (le_trans (le_of_eq ?_)
    (norm_point_sub_le_eucDist a b))
  rw [glue_point, glue_point, add_sub_add_left_eq_sub]

theorem hasLipBound_cutoff_sq (z₀ z : Fin d → ℤ) :
    HasLipBound (cellVolt (cutoff z₀) z * cellVolt (cutoff z₀) z : Terminal d n → ℝ) 2 := by
  intro a b
  have h1 := hasLipBound_cutoff (n := n) z₀ z a b
  have h2 : |cellVolt (cutoff z₀) z a + cellVolt (cutoff z₀) z b| ≤ 2 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have := cutoff_nonneg z₀ (glue z a)
      have := cutoff_nonneg z₀ (glue z b)
      simp only [cellVolt]
      linarith
    · have := cutoff_le_one z₀ (glue z a)
      have := cutoff_le_one z₀ (glue z b)
      simp only [cellVolt]
      linarith
  have h3 : cellVolt (cutoff z₀) z a * cellVolt (cutoff z₀) z a -
      cellVolt (cutoff z₀) z b * cellVolt (cutoff z₀) z b =
      (cellVolt (cutoff z₀) z a + cellVolt (cutoff z₀) z b) *
        (cellVolt (cutoff z₀) z a - cellVolt (cutoff z₀) z b) := by ring
  simp only [Pi.mul_apply]
  rw [h3, abs_mul]
  rw [one_mul] at h1
  exact mul_le_mul h2 h1 (abs_nonneg _) zero_le_two

/-! ## Finite-dimensional inequalities -/

section Finite

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

/-- `⟨w, Λ y - k⟩² ≤ 2 E(w) 𝒬(y, k)`. -/
theorem sq_dot_mulVec_sub_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (w y : X → ℝ)
    {k : X → ℝ} (hk : IsZeroTotal k) :
    (w ⬝ᵥ (Λ *ᵥ y - k)) ^ 2 ≤ 2 * energy Λ w * price Λ y k := by
  obtain ⟨s, hs⟩ := PriceN2.exists_price_solution hn hi y hk
  have h1 : Λ *ᵥ y - k = symPart Λ *ᵥ (y - s) := by
    rw [mulVec_sub, hs, PriceN2.mulVec_eq_parts Λ y]
    abel
  rw [h1, PriceN2.price_eq_of_solution hn hs]
  refine (PriceN2.sq_dot_symPart_le hn w (y - s)).trans ?_
  have h2 := energy_add_le_two hn y (-s)
  rw [PriceN2.energy_neg, ← sub_eq_add_neg] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (hn.energy_nonneg w)
  linear_combination h3

/-- Cauchy-Schwarz for a sum over cells. -/
theorem sum_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) {r f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, r i ^ 2 ≤ f i * g i) :
    |∑ i ∈ s, r i| ≤ √(∑ i ∈ s, f i) * √(∑ i ∈ s, g i) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg hf)]
  exact Real.abs_le_sqrt (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg h)

end Finite

end WalkW5

end HDHC
