module

public import HDHC.Proofs.Cell.BoxPoincare.Grid
public import HDHC.Bridge.Descendants
public import HDHC.Defs.Cell.Patch
public import HDHC.Defs.Network.Facts

/-!
# A box that is a union of descendants of a unit cell is a grid of them

Helper file of `HDHC.BoxPoincare.proof_of`: the hypothesis `IsCellUnion` gives the grid. The
position of the descendants of side `3^{-k}` of a unit cell is of use for other statements too.
-/

public section

open MeasureTheory Set

namespace HDHC

namespace BoxPoincare

variable {d : ℕ}

theorem mesh_injective : Function.Injective mesh := by
  intro a b h
  unfold mesh at h
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num) (inv_injective h)

/-- The lower corner of the unit cell `C_z`. -/
@[expose] noncomputable def cellCorner (z : Fin d → ℤ) : Vec d := fun i => z i - 1 / 2

/-- Every triadic descendant of a unit cell is a cube of a grid of side `3^{-k}`. -/
theorem exists_index_of_descendant {z : Fin d → ℤ} {R : Cube d}
    (h : IsTriadicDescendant (unitCell z) R) :
    ∃ (k : ℕ) (t : Fin d → ℕ), (∀ i, t i < 3 ^ k) ∧ R = gridCube (cellCorner z) (mesh k) t := by
  induction h with
  | refl =>
    refine ⟨0, fun _ => 0, fun _ => by norm_num, ?_⟩
    ext i
    · simp only [unitCell, intVec, gridCube, cellCorner, mesh]; norm_num
    · simp [unitCell, gridCube, mesh]
  | third _ e ih =>
    obtain ⟨k, t, ht, rfl⟩ := ih
    refine ⟨k + 1, fun i => 3 * t i + (e i : ℕ), fun i => ?_, ?_⟩
    · have h1 := ht i
      have h2 := (e i).2
      change 3 * t i + (e i : ℕ) < 3 ^ (k + 1)
      rw [pow_succ]; omega
    · have hm : mesh (k + 1) = mesh k / 3 := by
        unfold mesh; rw [pow_succ, mul_inv, div_eq_mul_inv]
      ext i
      · simp only [Cube.third, gridCube, hm]; push_cast; ring
      · simp only [Cube.third, gridCube, hm]

/-- Every cube of the grid of side `3^{-k}` of a unit cell is a triadic descendant. -/
theorem isTriadicDescendant_gridCube (z : Fin d → ℤ) (k : ℕ) :
    ∀ t : Fin d → ℕ, (∀ i, t i < 3 ^ k) →
      IsTriadicDescendant (unitCell z) (gridCube (cellCorner z) (mesh k) t) := by
  induction k with
  | zero =>
    intro t ht
    have h : gridCube (cellCorner z) (mesh 0) t = unitCell z := by
      have h0 : ∀ i, t i = 0 := fun i => by have := ht i; simpa using this
      ext i
      · simp only [unitCell, intVec, gridCube, cellCorner, mesh, h0]; norm_num
      · simp [unitCell, gridCube, mesh]
    rw [h]
    exact .refl
  | succ k ih =>
    intro t ht
    have h1 : ∀ i, t i / 3 < 3 ^ k := fun i => by
      have := ht i
      rw [pow_succ] at this
      omega
    have h := (ih _ h1).third fun i => ⟨t i % 3, Nat.mod_lt _ (by norm_num)⟩
    have hm : mesh (k + 1) = mesh k / 3 := by
      unfold mesh; rw [pow_succ, mul_inv, div_eq_mul_inv]
    have e : (gridCube (cellCorner z) (mesh k) fun i => t i / 3).third
        (fun i => ⟨t i % 3, Nat.mod_lt _ (by norm_num)⟩) =
        gridCube (cellCorner z) (mesh (k + 1)) t := by
      ext i
      · have h2 : ((t i : ℕ) : ℝ) = 3 * ((t i / 3 : ℕ) : ℝ) + ((t i % 3 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod (t i) 3).symm
        simp only [Cube.third, gridCube, hm, h2]; ring
      · simp only [Cube.third, gridCube, hm]
    rwa [e] at h

/-- A nondegenerate box that is a union of at most `N` descendants of side `r = 3^{-k}` is the grid
of at most `N` descendants. -/
theorem exists_grid_of_isCellUnion {z : Fin d → ℤ} {k N : ℕ} {O : Box d} (hO : O.IsNondegenerate)
    (h : IsCellUnion (unitCell z) (mesh k) N O) :
    ∃ n : Fin d → ℕ, (∀ i, 1 ≤ n i) ∧ O = gridBox O.lo (mesh k) n ∧
      (∀ j ∈ gridIdx n, IsTriadicDescendant (unitCell z) (gridCube O.lo (mesh k) j)) ∧
      (gridIdx n).card ≤ N := by
  obtain ⟨s, hs, hR, hunion⟩ := h
  have hr := mesh_pos k
  have hgrid : ∀ R ∈ s, ∃ t : Fin d → ℕ, (∀ i, t i < 3 ^ k) ∧
      R = gridCube (cellCorner z) (mesh k) t := by
    intro R hRs
    obtain ⟨k', t, ht, e⟩ := exists_index_of_descendant (hR R hRs).1
    have hk : k' = k := mesh_injective (by rw [← (hR R hRs).2, e, gridCube_side])
    subst hk
    exact ⟨t, ht, e⟩
  have hsub : ∀ R ∈ s, R.toBox.closedSet ⊆ O.closedSet := fun R hRs => by
    rw [hunion]; exact subset_biUnion_of_mem (u := fun R : Cube d => R.toBox.closedSet) hRs
  have hle : ∀ t : Fin d → ℕ, ∀ i, (gridCube (cellCorner z) (mesh k) t).toBox.lo i ≤
      (gridCube (cellCorner z) (mesh k) t).toBox.hi i := fun t i => by
    rw [gridCube_lo, gridCube_hi]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hr.le)
  -- the lower corner
  have hlo : ∃ p : Fin d → ℕ, ∀ i, O.lo i = cellCorner z i + mesh k * p i := by
    have h1 : O.lo ∈ O.closedSet := fun i => ⟨le_rfl, (hO i).le⟩
    rw [hunion] at h1
    obtain ⟨R, hRs, hmem⟩ := mem_iUnion₂.1 h1
    obtain ⟨t, -, rfl⟩ := hgrid R hRs
    refine ⟨t, fun i => ?_⟩
    have h2 := hsub _ hRs (show (gridCube (cellCorner z) (mesh k) t).toBox.lo ∈ _ from
      fun i => ⟨le_rfl, hle t i⟩)
    rw [← gridCube_lo]
    exact le_antisymm (h2 i).1 (hmem i).1
  have hhi : ∃ q : Fin d → ℕ, (∀ i, q i < 3 ^ k) ∧
      ∀ i, O.hi i = cellCorner z i + mesh k * (q i + 1) := by
    have h1 : O.hi ∈ O.closedSet := fun i => ⟨(hO i).le, le_rfl⟩
    rw [hunion] at h1
    obtain ⟨R, hRs, hmem⟩ := mem_iUnion₂.1 h1
    obtain ⟨t, ht, rfl⟩ := hgrid R hRs
    refine ⟨t, ht, fun i => ?_⟩
    have h2 := hsub _ hRs (show (gridCube (cellCorner z) (mesh k) t).toBox.hi ∈ _ from
      fun i => ⟨hle t i, le_rfl⟩)
    rw [← gridCube_hi]
    exact le_antisymm (hmem i).2 (h2 i).2
  obtain ⟨p, hp⟩ := hlo
  obtain ⟨q, hq3, hq⟩ := hhi
  have hpq : ∀ i, p i < q i + 1 := by
    intro i
    have h1 := hO i
    rw [hp, hq] at h1
    have h2 : (p i : ℝ) < q i + 1 := lt_of_mul_lt_mul_left (by linarith) hr.le
    exact_mod_cast h2
  set n : Fin d → ℕ := fun i => q i + 1 - p i with hn
  have hcube : ∀ j : Fin d → ℕ,
      gridCube O.lo (mesh k) j = gridCube (cellCorner z) (mesh k) (fun i => p i + j i) := by
    intro j
    ext i
    · simp only [gridCube, hp, Nat.cast_add]; ring
    · rfl
  refine ⟨n, fun i => by have := hpq i; simp only [hn]; omega, ?_, fun j hj => ?_, ?_⟩
  · ext i
    · rfl
    · change O.hi i = O.lo i + (n i : ℝ) * mesh k
      rw [hp, hq, hn]
      simp only [Nat.cast_sub (hpq i).le]
      push_cast
      ring
  · rw [hcube]
    refine isTriadicDescendant_gridCube z k _ fun i => ?_
    have h1 := mem_gridIdx.1 hj i
    have h2 := hq3 i
    have h3 := hpq i
    simp only [hn] at h1
    omega
  · refine le_trans (Finset.card_le_card_of_injOn (fun j => gridCube O.lo (mesh k) j)
      (fun j hj => ?_) fun j _ j' _ e => ?_) hs
    · have hmem : (gridCube O.lo (mesh k) j).center ∈ O.closedSet := by
        intro i
        have h1 : (j i : ℝ) + 1 ≤ n i := by exact_mod_cast mem_gridIdx.1 hj i
        have h2 : (n i : ℝ) = q i + 1 - p i := by
          simp only [hn, Nat.cast_sub (hpq i).le]; push_cast; ring
        have h3 : (0 : ℝ) ≤ j i := Nat.cast_nonneg _
        change O.lo i ≤ O.lo i + mesh k * ((j i : ℝ) + 1 / 2) ∧
          O.lo i + mesh k * ((j i : ℝ) + 1 / 2) ≤ O.hi i
        refine ⟨le_add_of_nonneg_right (mul_nonneg hr.le (by positivity)), ?_⟩
        rw [hp, hq]
        have h4 := mul_le_mul_of_nonneg_left
          (show (p i : ℝ) + ((j i : ℝ) + 1 / 2) ≤ q i + 1 by linarith) hr.le
        linear_combination h4
      rw [hunion] at hmem
      obtain ⟨R, hRs, hmem⟩ := mem_iUnion₂.1 hmem
      obtain ⟨t, -, rfl⟩ := hgrid R hRs
      have e : t = fun i => p i + j i := by
        funext i
        have h1 := hmem i
        rw [gridCube_lo, gridCube_hi, hcube] at h1
        change cellCorner z i + mesh k * (t i : ℝ) ≤
            cellCorner z i + mesh k * (((p i + j i : ℕ) : ℝ) + 1 / 2) ∧
          cellCorner z i + mesh k * (((p i + j i : ℕ) : ℝ) + 1 / 2) ≤
            cellCorner z i + mesh k * ((t i : ℝ) + 1) at h1
        have h2 : (t i : ℝ) ≤ ((p i + j i : ℕ) : ℝ) + 1 / 2 :=
          le_of_mul_le_mul_left (by linarith [h1.1]) hr
        have h3 : ((p i + j i : ℕ) : ℝ) + 1 / 2 ≤ (t i : ℝ) + 1 :=
          le_of_mul_le_mul_left (by linarith [h1.2]) hr
        have h4 : t i < p i + j i + 1 := by
          have : (t i : ℝ) < ((p i + j i + 1 : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
          exact_mod_cast this
        have h5 : p i + j i < t i + 1 := by
          have : ((p i + j i : ℕ) : ℝ) < ((t i + 1 : ℕ) : ℝ) := by
            push_cast at h3 ⊢; linarith
          exact_mod_cast this
        omega
      change gridCube O.lo (mesh k) j ∈ s
      rw [hcube, ← e]; exact hRs
    · funext i
      have h1 := congrFun (congrArg Cube.center e) i
      change O.lo i + mesh k * ((j i : ℝ) + 1 / 2) = O.lo i + mesh k * ((j' i : ℝ) + 1 / 2) at h1
      have h2 := mul_left_cancel₀ hr.ne' (add_left_cancel h1)
      have h3 : (j i : ℝ) = j' i := by linarith
      exact_mod_cast h3

end BoxPoincare

end HDHC
