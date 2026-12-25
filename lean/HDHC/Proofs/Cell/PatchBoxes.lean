module

public import HDHC.Statements.Cell.PatchBoxes
import HDHC.Proofs.Cell.BoxPoincare.Union

/-!
# Boxes that enclose the patches

Target: `HDHC.PatchBoxes.Stmt`, proved as `HDHC.PatchBoxes.proof`. Lemma (PatchBoxes). In
each coordinate the box is the smallest interval of the grid of side `r` that contains the part of
`[y - κ r, y + κ r]` in the side of the cell; the extra layer of the paper is not needed. The box
has at most `(⌊2κ⌋ + 3)^d` cubes and lies in the ball of radius `10 d κ r` about `y`.
-/

public section

open MeasureTheory Set

namespace HDHC

namespace PatchBoxes

open BoxPoincare

variable {d : ℕ}

/-- The indices `p < q` of the grid lines `0, ..., M` that enclose `[t - κ, t + κ] ∩ [0, M]`. -/
private theorem exists_indices {M : ℕ} (hM : 1 ≤ M) {κ t : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 ≤ t)
    (htM : t ≤ M) :
    ∃ p q : ℕ, p < q ∧ q ≤ M ∧ q - p ≤ ⌊2 * κ⌋₊ + 3 ∧ (p : ℝ) ≤ t ∧ t ≤ q ∧
      t - p ≤ κ + 1 ∧ (q : ℝ) - t ≤ κ + 1 ∧
      (0 < p → (p : ℝ) ≤ t - κ) ∧ (q < M → t + κ ≤ q) := by
  set p := ⌊t - κ⌋₊ with hp
  set a := ⌈t + κ⌉₊ with ha
  have h1 : t + κ ≤ a := Nat.le_ceil _
  have h2 : (a : ℝ) < t + κ + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : (p : ℝ) ≤ max (t - κ) 0 := by
    rcases le_total 0 (t - κ) with h | h
    · exact (Nat.floor_le h).trans (le_max_left _ _)
    · rw [hp, Nat.floor_of_nonpos h, Nat.cast_zero]; exact le_max_right _ _
  have h4 : t - κ < p + 1 := Nat.lt_floor_add_one _
  have h5 : (p : ℝ) ≤ t := h3.trans (max_le (by linarith) ht0)
  have h6 : (p : ℝ) < M := by
    refine h3.trans_lt (max_lt (by linarith) ?_)
    exact_mod_cast hM
  have h7 : p < M := by exact_mod_cast h6
  have h8 : p < a := by
    have : (p : ℝ) < a := by linarith
    exact_mod_cast this
  have h9 : ((min M a : ℕ) : ℝ) ≤ a := by exact_mod_cast min_le_right M a
  have h10 : t ≤ (min M a : ℕ) := by
    rw [Nat.cast_min]; exact le_min htM (by linarith)
  refine ⟨p, min M a, lt_min h7 h8, min_le_left _ _, ?_, h5, h10, by linarith, by linarith,
    fun h => ?_, fun h => ?_⟩
  · have h11 : a ≤ p + (⌊2 * κ⌋₊ + 3) := by
      have h12 : 2 * κ < ⌊2 * κ⌋₊ + 1 := Nat.lt_floor_add_one _
      have : (a : ℝ) < ((p + (⌊2 * κ⌋₊ + 3) : ℕ) : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.1 this).le
    omega
  · have h11 : 0 ≤ t - κ := by
      by_contra h12
      rw [hp, Nat.floor_of_nonpos (le_of_not_ge h12)] at h
      exact lt_irrefl _ h
    exact Nat.floor_le h11
  · have h11 : min M a = a := by omega
    rw [h11]; exact h1

private theorem abs_le_eucDist (x y : Vec d) (m : Fin d) : |x m - y m| ≤ eucDist x y := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => (x - y) i * (x - y) i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ m)

/-- The closed box of a grid is the union of its closed cubes. -/
private theorem closedSet_gridBox {c : Vec d} {r : ℝ} (hr : 0 < r) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) :
    (gridBox c r n).closedSet = ⋃ j ∈ gridIdx n, (gridCube c r j).toBox.closedSet := by
  apply Subset.antisymm
  · intro x hx
    set j : Fin d → ℕ := fun i => min ⌊(x i - c i) / r⌋₊ (n i - 1) with hj
    have hjm : j ∈ gridIdx n := mem_gridIdx.2 fun i => by
      have := hn i
      simp only [hj]; omega
    refine mem_iUnion₂.2 ⟨j, hjm, fun i => ?_⟩
    have h1 : c i ≤ x i := (hx i).1
    have h2 : x i ≤ c i + n i * r := (hx i).2
    have h0 : 0 ≤ (x i - c i) / r := div_nonneg (by linarith) hr.le
    have h3 : (j i : ℝ) ≤ (x i - c i) / r := by
      refine le_trans ?_ (Nat.floor_le h0)
      exact_mod_cast min_le_left _ _
    have h4 : (x i - c i) / r ≤ j i + 1 := by
      rcases le_total ⌊(x i - c i) / r⌋₊ (n i - 1) with h | h
      · have : j i = ⌊(x i - c i) / r⌋₊ := min_eq_left h
        rw [this]; exact (Nat.lt_floor_add_one _).le
      · have : j i = n i - 1 := min_eq_right h
        rw [this, Nat.cast_sub (hn i), Nat.cast_one, sub_add_cancel, div_le_iff₀ hr]
        linarith
    rw [le_div_iff₀ hr] at h3
    rw [div_le_iff₀ hr] at h4
    rw [gridCube_lo, gridCube_hi]
    exact ⟨by linarith, by linarith⟩
  · refine iUnion₂_subset fun j hj x hx i => ?_
    have h1 := hx i
    rw [gridCube_lo, gridCube_hi] at h1
    have h2 : (j i : ℝ) + 1 ≤ n i := by exact_mod_cast mem_gridIdx.1 hj i
    have h3 : 0 ≤ r * j i := mul_nonneg hr.le (Nat.cast_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    change c i ≤ x i ∧ x i ≤ c i + n i * r
    exact ⟨by linarith [h1.1], by linear_combination h1.2 + h4⟩

end PatchBoxes

open PatchBoxes BoxPoincare in
/-- Boxes that enclose the supports of a family. -/
theorem PatchBoxes.proof : PatchBoxes.Stmt := by
  intro d hd κ hκ
  refine ⟨(⌊2 * κ⌋₊ + 3) ^ d, fun N k z ι _ ψ y hfam => ?_⟩
  set r := mesh k with hr'
  have hr : 0 < r := mesh_pos k
  set c := cellCorner z with hc
  set M := 3 ^ k with hM
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hrM : r * (M : ℝ) = 1 := by
    rw [hr', hM, mesh]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hQlo : ∀ m, (unitCell z).toBox.lo m = c m := fun m => rfl
  have hQhi : ∀ m, (unitCell z).toBox.hi m = c m + 1 := fun m => by
    simp only [unitCell, Cube.toBox, hc, cellCorner, intVec]; ring
  have key : ∀ (i : ι) (m : Fin d), ∃ p q : ℕ, p < q ∧ q ≤ M ∧ q - p ≤ ⌊2 * κ⌋₊ + 3 ∧
      c m + r * p ≤ y i m ∧ y i m ≤ c m + r * q ∧
      y i m - (c m + r * p) ≤ r * (κ + 1) ∧ c m + r * q - y i m ≤ r * (κ + 1) ∧
      (0 < p → c m + r * p ≤ y i m - κ * r) ∧ (q < M → y i m + κ * r ≤ c m + r * q) := by
    intro i m
    have hy := (hfam.center_mem i).1 m
    rw [hQlo, hQhi] at hy
    set t := (y i m - c m) / r with ht
    have hyt : y i m = c m + r * t := by rw [ht]; field_simp; ring
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hy.1]) hr.le
    have htM : t ≤ M := by
      rw [ht, div_le_iff₀ hr, mul_comm, hrM]; linarith [hy.2]
    obtain ⟨p, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_indices hM1 hκ ht0 htM
    have mono : ∀ a b : ℝ, a ≤ b → r * a ≤ r * b := fun a b h =>
      mul_le_mul_of_nonneg_left h hr.le
    refine ⟨p, q, h1, h2, h3, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
    · have := mono _ _ h4; linarith
    · have := mono _ _ h5; linarith
    · have := mono _ _ h6; linear_combination this + hyt
    · have := mono _ _ h7; linear_combination this - hyt
    · have := mono _ _ (h8 h); linear_combination this - hyt
    · have := mono _ _ (h9 h); linear_combination this + hyt
  choose p q hpq hqM hsize hply hyq hlow hupp hfar1 hfar2 using key
  set n : ι → Fin d → ℕ := fun i m => q i m - p i m with hn
  have hn1 : ∀ i m, 1 ≤ n i m := fun i m => by
    have := hpq i m; simp only [hn]; omega
  set lo : ι → Vec d := fun i m => c m + r * p i m with hlo
  set O : ι → Box d := fun i => gridBox (lo i) r (n i) with hO
  have hOlo : ∀ i m, (O i).lo m = c m + r * p i m := fun i m => rfl
  have hOhi : ∀ i m, (O i).hi m = c m + r * q i m := fun i m => by
    change c m + r * p i m + (n i m : ℝ) * r = _
    simp only [hn, Nat.cast_sub (hpq i m).le]; ring
  refine ⟨O, ⟨fun i m => ?_, fun i => ?_, fun i x hx h => ?_, fun x => ?_⟩⟩
  · rw [hOlo, hOhi]
    have h1 : (p i m : ℝ) < q i m := by exact_mod_cast hpq i m
    have := mul_lt_mul_of_pos_left h1 hr
    linarith
  · classical
    refine ⟨(gridIdx (n i)).image (gridCube (lo i) r), ?_, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      have h1 : (gridIdx (n i)).card = ∏ m, n i m := by simp [gridIdx, Fintype.card_piFinset]
      rw [h1]
      refine (Finset.prod_le_prod (g := fun _ => ⌊2 * κ⌋₊ + 3)
        fun m _ => hsize i m).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro R hR
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hR
      have e : gridCube (lo i) r j = gridCube c r (fun m => p i m + j m) := by
        ext m
        · simp only [gridCube, hlo, Nat.cast_add]; ring
        · rfl
      refine ⟨?_, rfl⟩
      rw [e]
      refine isTriadicDescendant_gridCube z k _ fun m => ?_
      have h1 := mem_gridIdx.1 hj m
      have h2 := hqM i m
      have h3 := hpq i m
      simp only [hn] at h1
      omega
    · rw [hO]
      simp only [closedSet_gridBox hr (hn1 i), Finset.set_biUnion_finset_image]
  · have hfar : ∃ m, κ * r ≤ |x m - y i m| := by
      rcases h with h | ⟨h1, h2⟩
      · obtain ⟨m, hm⟩ := not_forall.1 h
        refine ⟨m, ?_⟩
        rw [hOlo, hOhi] at hm
        have hxQ := hx m
        rw [hQlo, hQhi] at hxQ
        rcases not_and_or.1 hm with hm | hm
        · rw [not_le] at hm
          have hp : 0 < p i m := by
            refine Nat.pos_of_ne_zero fun h0 => ?_
            rw [h0, Nat.cast_zero, mul_zero, add_zero] at hm
            exact absurd hm (not_lt.2 hxQ.1)
          have := hfar1 i m hp
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        · rw [not_le] at hm
          have hq : q i m < M := by
            refine lt_of_le_of_ne (hqM i m) fun h0 => ?_
            rw [h0, hrM] at hm
            exact absurd hm (not_lt.2 hxQ.2)
          have := hfar2 i m hq
          exact le_trans (by linarith) (le_abs_self _)
      · have hxQ : x ∈ (unitCell z).toBox.toSet := by
          by_contra h
          exact h2 ⟨hx, h⟩
        obtain ⟨m, hm⟩ := not_forall.1 h1.2
        refine ⟨m, ?_⟩
        have h3 := h1.1 m
        have h4 := hxQ m
        rw [hQlo, hQhi] at h4
        rw [hOlo, hOhi] at hm h3
        rcases not_and_or.1 hm with hm | hm
        · have e : x m = c m + r * p i m := le_antisymm (not_lt.1 hm) h3.1
          have hp : 0 < p i m := by
            refine Nat.pos_of_ne_zero fun h0 => ?_
            rw [h0, Nat.cast_zero, mul_zero, add_zero] at e
            exact h4.1.ne' e
          have := hfar1 i m hp
          rw [abs_sub_comm]
          exact le_trans (by linarith) (le_abs_self _)
        · have e : x m = c m + r * q i m := le_antisymm h3.2 (not_lt.1 hm)
          have hq : q i m < M := by
            refine lt_of_le_of_ne (hqM i m) fun h0 => ?_
            rw [h0, hrM] at e
            exact h4.2.ne e
          have := hfar2 i m hq
          exact le_trans (by linarith) (le_abs_self _)
    obtain ⟨m, hm⟩ := hfar
    exact hfam.eq_zero i x hx (hm.trans (abs_le_eucDist x (y i) m))
  · refine le_trans (Set.ncard_le_ncard (t := {i | eucDist x (y i) < 10 * d * κ * r})
      (fun i hi => ?_) (Set.toFinite _)) (hfam.overlap x)
    have hcoord : ∀ m, (x - y i) m * (x - y i) m ≤ (2 * κ * r) ^ 2 := by
      intro m
      have h1 := hi m
      rw [hOlo, hOhi] at h1
      have h2 := hlow i m
      have h3 := hupp i m
      have h4 : r * (κ + 1) ≤ 2 * κ * r := by
        have := mul_le_mul_of_nonneg_left (show κ + 1 ≤ 2 * κ by linarith) hr.le
        linear_combination this
      have h5 : |x m - y i m| ≤ 2 * κ * r := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
      rw [← sq, Pi.sub_apply, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    have hκr : 0 < κ * r := mul_pos (by linarith) hr
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    change √(∑ m, (x - y i) m * (x - y i) m) < 10 * d * κ * r
    have hpos : 0 < 10 * (d : ℝ) * κ * r := by
      have := mul_pos (show (0 : ℝ) < 10 * d by positivity) hκr
      linear_combination this
    rw [Real.sqrt_lt' hpos]
    refine (Finset.sum_le_sum (g := fun _ => (2 * κ * r) ^ 2) fun m _ => hcoord m).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (d : ℝ) * (2 * κ * r) ^ 2 = 4 * d * (κ * r) ^ 2 := by ring
    have h2 : (10 * (d : ℝ) * κ * r) ^ 2 = 100 * d ^ 2 * (κ * r) ^ 2 := by ring
    rw [h1, h2]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hκr 2)
    nlinarith

end HDHC
