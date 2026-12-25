module

public import HDHC.Defs.Cell.Patch
public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.TraceSubBox
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Geometry of a boundary patch

Helpers for (3.5)-(3.7): the descendants of side `3^{-l}` of a unit cell, a union `O` of such cubes,
and the tiling of `∂O ∩ ∂Q` by the squares of the terminals.
-/

@[expose] public section

open MeasureTheory Set

namespace HDHC.C6

noncomputable section

variable {d : ℕ}

/-! ## The mesh -/

theorem mesh_pos (l : ℕ) : 0 < mesh l := by unfold mesh; positivity

theorem mesh_le_one (l : ℕ) : mesh l ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem mesh_eq_pow (l : ℕ) : mesh l = (3 : ℝ)⁻¹ ^ l := by rw [mesh, inv_pow]

theorem mesh_succ (l : ℕ) : mesh (l + 1) = mesh l / 3 := by
  rw [mesh, mesh, pow_succ, mul_inv, div_eq_mul_inv]

theorem mesh_injective : Function.Injective mesh := fun a b h => by
  have h' : (3 : ℝ) ^ a = 3 ^ b := by simpa [mesh] using h
  exact pow_right_injective₀ (by norm_num) (by norm_num) h'

theorem mesh_le_mesh {k l : ℕ} (h : k ≤ l) : mesh l ≤ mesh k := by
  unfold mesh
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem pow_sub_mul_mesh {k l : ℕ} (h : k ≤ l) : (3 : ℝ) ^ (l - k) * mesh l = mesh k := by
  rw [mesh, mesh, pow_sub₀ _ (by norm_num) h]
  field_simp

theorem three_pow_mul_mesh (l : ℕ) : (3 : ℝ) ^ l * mesh l = 1 := by
  rw [mesh]; exact mul_inv_cancel₀ (by positivity)

/-! ## The descendants of side `3^{-l}` -/

/-- The lower corner of the unit cell, coordinate `j`. -/
def base (z : Fin d → ℤ) (j : Fin d) : ℝ := z j - 1 / 2

/-- The cube of side `3^{-l}` of the cell `C_z` with the index `m`. -/
def sub (z : Fin d → ℤ) (l : ℕ) (m : Fin d → Fin (3 ^ l)) : Cube d :=
  ⟨fun j => base z j + (((m j : ℕ) : ℝ) + 1 / 2) * mesh l, mesh l⟩

theorem sub_side (z : Fin d → ℤ) (l : ℕ) (m) : (sub z l m).side = mesh l := rfl

theorem sub_lo (z : Fin d → ℤ) (l : ℕ) (m) (j : Fin d) :
    (sub z l m).toBox.lo j = base z j + ((m j : ℕ) : ℝ) * mesh l := by
  change base z j + (((m j : ℕ) : ℝ) + 1 / 2) * mesh l - mesh l / 2 = _
  ring

theorem sub_hi (z : Fin d → ℤ) (l : ℕ) (m) (j : Fin d) :
    (sub z l m).toBox.hi j = base z j + (((m j : ℕ) : ℝ) + 1) * mesh l := by
  change base z j + (((m j : ℕ) : ℝ) + 1 / 2) * mesh l + mesh l / 2 = _
  ring

theorem cell_lo (z : Fin d → ℤ) (j : Fin d) : (unitCell z).toBox.lo j = base z j := rfl

theorem cell_hi (z : Fin d → ℤ) (j : Fin d) : (unitCell z).toBox.hi j = base z j + 1 := by
  change (z j : ℝ) + 1 / 2 = (z j : ℝ) - 1 / 2 + 1
  ring

theorem cell_nondeg (z : Fin d → ℤ) : (unitCell z).toBox.IsNondegenerate := fun j => by
  rw [cell_lo, cell_hi]; linarith

theorem sub_nondeg (z : Fin d → ℤ) (l : ℕ) (m) : (sub z l m).toBox.IsNondegenerate := fun j => by
  rw [sub_lo, sub_hi]; linarith [mesh_pos l]

theorem mem_sub_toSet {z : Fin d → ℤ} {l : ℕ} {m} {x : Vec d} :
    x ∈ (sub z l m).toSet ↔ ∀ j, base z j + ((m j : ℕ) : ℝ) * mesh l < x j ∧
      x j < base z j + (((m j : ℕ) : ℝ) + 1) * mesh l := by
  rw [← Cube.toBox_toSet]
  exact forall_congr' fun j => by rw [sub_lo, sub_hi]

theorem mem_sub_closedSet {z : Fin d → ℤ} {l : ℕ} {m} {x : Vec d} :
    x ∈ (sub z l m).toBox.closedSet ↔ ∀ j, base z j + ((m j : ℕ) : ℝ) * mesh l ≤ x j ∧
      x j ≤ base z j + (((m j : ℕ) : ℝ) + 1) * mesh l :=
  forall_congr' fun j => by rw [sub_lo, sub_hi]

theorem sub_level_zero (z : Fin d → ℤ) : sub z 0 (fun _ => 0) = unitCell z := by
  ext j
  · simp [sub, unitCell, base, intVec, mesh]
  · simp [sub, unitCell, mesh]

theorem sub_third (z : Fin d → ℤ) (l : ℕ) (m : Fin d → Fin (3 ^ l)) (e : Fin d → Fin 3)
    (m' : Fin d → Fin (3 ^ (l + 1))) (h : ∀ j, (m' j : ℕ) = 3 * (m j : ℕ) + (e j : ℕ)) :
    (sub z l m).third e = sub z (l + 1) m' := by
  ext j
  · change base z j + (((m j : ℕ) : ℝ) + 1 / 2) * mesh l + (((e j : ℕ) : ℝ) - 1) * (mesh l / 3) =
      base z j + (((m' j : ℕ) : ℝ) + 1 / 2) * mesh (l + 1)
    rw [h j, mesh_succ]
    push_cast
    ring
  · change mesh l / 3 = mesh (l + 1)
    rw [mesh_succ]

theorem descendant_sub (z : Fin d → ℤ) (l : ℕ) (m) :
    IsTriadicDescendant (unitCell z) (sub z l m) := by
  induction l with
  | zero =>
    have : m = fun _ => 0 := funext fun j => Fin.ext (by have := (m j).2; simp at this ⊢)
    rw [this, sub_level_zero]
    exact .refl
  | succ l ih =>
    have hq : ∀ j, (m j : ℕ) / 3 < 3 ^ l := fun j => by
      have h1 := (m j).2
      have h2 : (3 : ℕ) ^ (l + 1) = 3 ^ l * 3 := pow_succ 3 l
      omega
    have h := (ih fun j => ⟨(m j : ℕ) / 3, hq j⟩).third
      fun j => ⟨(m j : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩
    rwa [sub_third z l _ _ m fun j => (Nat.div_add_mod _ _).symm] at h

theorem exists_eq_sub {z : Fin d → ℤ} {R : Cube d} (h : IsTriadicDescendant (unitCell z) R) :
    ∃ (l : ℕ) (m : Fin d → Fin (3 ^ l)), R = sub z l m := by
  induction h with
  | refl => exact ⟨0, fun _ => 0, (sub_level_zero z).symm⟩
  | third _ e ih =>
    obtain ⟨l, m, rfl⟩ := ih
    have hlt : ∀ j, 3 * (m j : ℕ) + (e j : ℕ) < 3 ^ (l + 1) := fun j => by
      have h1 := (m j).2
      have h2 := (e j).2
      have h3 : (3 : ℕ) ^ (l + 1) = 3 ^ l * 3 := pow_succ 3 l
      omega
    exact ⟨l + 1, fun j => ⟨_, hlt j⟩, sub_third z l m e _ fun _ => rfl⟩

theorem exists_eq_sub_of_side {z : Fin d → ℤ} {R : Cube d} [NeZero d] {k : ℕ}
    (h : IsTriadicDescendant (unitCell z) R) (hs : R.side = mesh k) :
    ∃ m : Fin d → Fin (3 ^ k), R = sub z k m := by
  obtain ⟨l, m, rfl⟩ := exists_eq_sub h
  obtain rfl : l = k := mesh_injective hs
  exact ⟨m, rfl⟩

/-! ## Points off the grid -/

/-- No coordinate of `x` lies on the grid of side `3^{-l}` of the cell. -/
def Generic (z : Fin d → ℤ) (l : ℕ) (x : Vec d) : Prop :=
  ∀ j, ∀ t : ℤ, x j ≠ base z j + t * mesh l

theorem Generic.mono {z : Fin d → ℤ} {k l : ℕ} (h : k ≤ l) {x : Vec d} (hx : Generic z l x) :
    Generic z k x := fun j t he => by
  refine hx j (t * 3 ^ (l - k)) ?_
  rw [he, ← pow_sub_mul_mesh h]
  push_cast
  ring

theorem ae_generic (z : Fin d → ℤ) : ∀ᵐ x : Vec d, ∀ l, Generic z l x := by
  rw [ae_all_iff]
  intro l
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun t => ?_
  have h : volume {x : Vec d | x j = base z j + t * mesh l} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane _ j _
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- Two intervals of triadic grids that have a common point are nested. -/
theorem index_nested {c h x : ℝ} (hh : 0 < h) {q a b : ℕ}
    (h1 : c + a * h < x) (h2 : x < c + (a + 1) * h)
    (h3 : c + b * (q * h) < x) (h4 : x < c + (b + 1) * (q * h)) :
    q * b ≤ a ∧ a + 1 ≤ q * (b + 1) := by
  have e1 : ((q * b : ℕ) : ℝ) * h < ((a + 1 : ℕ) : ℝ) * h := by
    push_cast
    calc (q : ℝ) * b * h = b * (q * h) := by ring
      _ < (a + 1) * h := by linarith only [h2, h3]
  have e2 : ((a : ℕ) : ℝ) * h < ((q * (b + 1) : ℕ) : ℝ) * h := by
    push_cast
    calc (a : ℝ) * h < (b + 1) * (q * h) := by linarith only [h1, h4]
      _ = (q : ℝ) * (b + 1) * h := by ring
  have f1 : q * b < a + 1 := by exact_mod_cast lt_of_mul_lt_mul_right e1 hh.le
  have f2 : a < q * (b + 1) := by exact_mod_cast lt_of_mul_lt_mul_right e2 hh.le
  omega

theorem sub_subset_of_mem {z : Fin d → ℤ} {k l : ℕ} (hkl : k ≤ l) {m m'} {x : Vec d}
    (h : x ∈ (sub z l m).toSet) (h' : x ∈ (sub z k m').toSet) :
    (sub z l m).toSet ⊆ (sub z k m').toSet := by
  intro y hy
  rw [mem_sub_toSet] at h h' hy ⊢
  intro j
  have hq : mesh k = ((3 ^ (l - k) : ℕ) : ℝ) * mesh l := by
    push_cast; rw [pow_sub_mul_mesh hkl]
  have hn := index_nested (mesh_pos l) (h j).1 (h j).2 (q := 3 ^ (l - k))
    (b := (m' j : ℕ)) (hq ▸ (h' j).1) (hq ▸ (h' j).2)
  have c1 : ((3 ^ (l - k) : ℕ) : ℝ) * ((m' j : ℕ) : ℝ) ≤ ((m j : ℕ) : ℝ) := by
    exact_mod_cast hn.1
  have c2 : ((m j : ℕ) : ℝ) + 1 ≤ ((3 ^ (l - k) : ℕ) : ℝ) * (((m' j : ℕ) : ℝ) + 1) := by
    exact_mod_cast hn.2
  have d1 := mul_le_mul_of_nonneg_right c1 (mesh_pos l).le
  have d2 := mul_le_mul_of_nonneg_right c2 (mesh_pos l).le
  rw [hq]
  constructor
  · nlinarith only [(hy j).1, d1]
  · nlinarith only [(hy j).2, d2]

theorem sub_eq_of_mem {z : Fin d → ℤ} {l : ℕ} {m m'} {x : Vec d}
    (h : x ∈ (sub z l m).toSet) (h' : x ∈ (sub z l m').toSet) : m = m' := by
  rw [mem_sub_toSet] at h h'
  funext j
  have hn := index_nested (mesh_pos l) (h j).1 (h j).2 (q := 1)
    (b := (m' j : ℕ)) (by simpa using (h' j).1) (by simpa using (h' j).2)
  exact Fin.ext (by omega)

theorem sub_disjoint (z : Fin d → ℤ) (l : ℕ) :
    Pairwise fun m m' => Disjoint (sub z l m).toSet (sub z l m').toSet :=
  fun _ _ h => Set.disjoint_left.2 fun _ h1 h2 => h (sub_eq_of_mem h1 h2)

/-- A point of the closed cell lies in a closed cube of side `3^{-k}`. -/
theorem exists_mem_closed_sub {z : Fin d → ℤ} (k : ℕ) {x : Vec d}
    (hx : x ∈ (unitCell z).toBox.closedSet) :
    ∃ m : Fin d → Fin (3 ^ k), x ∈ (sub z k m).toBox.closedSet := by
  have hm := mesh_pos k
  have key : ∀ j, ∃ a : Fin (3 ^ k), base z j + ((a : ℕ) : ℝ) * mesh k ≤ x j ∧
      x j ≤ base z j + (((a : ℕ) : ℝ) + 1) * mesh k := by
    intro j
    have h1 := (hx j).1
    have h2 := (hx j).2
    rw [cell_lo] at h1
    rw [cell_hi] at h2
    set s := (x j - base z j) / mesh k with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hm.le
    have hxs : x j = base z j + s * mesh k := by rw [hs]; field_simp; ring
    have h3k : 0 < 3 ^ k := by positivity
    have hs1 : s ≤ ((3 ^ k : ℕ) : ℝ) := by
      rw [hs, div_le_iff₀ hm]
      push_cast
      rw [three_pow_mul_mesh]
      linarith
    refine ⟨⟨min ⌊s⌋₊ (3 ^ k - 1), by omega⟩, ?_, ?_⟩
    · have : ((min ⌊s⌋₊ (3 ^ k - 1) : ℕ) : ℝ) ≤ s :=
        le_trans (by exact_mod_cast Nat.min_le_left _ _) (Nat.floor_le hs0)
      rw [hxs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this hm.le)
    · have : s ≤ ((min ⌊s⌋₊ (3 ^ k - 1) : ℕ) : ℝ) + 1 := by
        rcases le_total ⌊s⌋₊ (3 ^ k - 1) with h | h
        · rw [min_eq_left h]; exact (Nat.lt_floor_add_one s).le
        · rw [min_eq_right h, Nat.cast_sub (Nat.one_le_of_lt h3k)]
          simpa using hs1
      rw [hxs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this hm.le)
  choose a ha using key
  exact ⟨a, mem_sub_closedSet.2 ha⟩

/-! ## Unions of cubes -/

theorem _root_.HDHC.Box.interior_closedSet (O : Box d) : interior O.closedSet = O.toSet := by
  have : O.closedSet = Set.univ.pi fun i => Set.Icc (O.lo i) (O.hi i) := by
    ext x; simp only [Box.closedSet, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  rw [this, interior_pi_set finite_univ, O.toSet_eq_pi]
  simp only [interior_Icc]

theorem _root_.HDHC.Box.toSet_mono_of_closedSet {O P : Box d} (h : O.closedSet ⊆ P.closedSet) :
    O.toSet ⊆ P.toSet := by
  rw [← O.interior_closedSet, ← P.interior_closedSet]
  exact interior_mono h

variable {z : Fin d → ℤ} {k N : ℕ} {O : Box d}

/-- A union of cubes of side `3^{-k}`, written with their indices. -/
theorem exists_cells [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) :
    ∃ s : Finset (Fin d → Fin (3 ^ k)), s.card ≤ N ∧
      O.closedSet = ⋃ m ∈ s, (sub z k m).toBox.closedSet := by
  classical
  obtain ⟨t, ht, hR, hO⟩ := h
  have : ∀ R : t, ∃ m : Fin d → Fin (3 ^ k), R.1 = sub z k m := fun R =>
    exists_eq_sub_of_side (hR R.1 R.2).1 (hR R.1 R.2).2
  choose f hf using this
  refine ⟨t.attach.image f, Finset.card_image_le.trans (by simpa using ht), ?_⟩
  rw [hO]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
  constructor
  · rintro ⟨R, hRt, hx⟩
    exact ⟨_, ⟨⟨R, hRt⟩, rfl⟩, (hf ⟨R, hRt⟩) ▸ hx⟩
  · rintro ⟨m, ⟨⟨R, hRt⟩, rfl⟩, hx⟩
    refine ⟨R, hRt, ?_⟩
    have e : R = sub z k (f ⟨R, hRt⟩) := hf ⟨R, hRt⟩
    rwa [← e] at hx

theorem cube_closedSet_subset_cell {z : Fin d → ℤ} {l : ℕ} (m : Fin d → Fin (3 ^ l)) :
    (sub z l m).toBox.closedSet ⊆ (unitCell z).toBox.closedSet := by
  intro x hx j
  rw [mem_sub_closedSet] at hx
  rw [cell_lo, cell_hi]
  have hm := mesh_pos l
  have h1 : ((m j : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ l := by exact_mod_cast (m j).2
  have h2 := mul_le_mul_of_nonneg_right h1 hm.le
  rw [three_pow_mul_mesh] at h2
  have h3 : 0 ≤ ((m j : ℕ) : ℝ) * mesh l := by positivity
  exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

theorem closedSet_subset_cell [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) :
    O.closedSet ⊆ (unitCell z).toBox.closedSet := by
  obtain ⟨s, _, hs⟩ := exists_cells h
  rw [hs]
  exact iUnion₂_subset fun m _ => cube_closedSet_subset_cell m

theorem toSet_subset_cell [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) :
    O.toSet ⊆ (unitCell z).toBox.toSet :=
  Box.toSet_mono_of_closedSet (closedSet_subset_cell h)

/-- The corners of a union of cubes of side `3^{-k}` lie on the grid. -/
theorem exists_grid_corners [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O)
    (hO : O.IsNondegenerate) (j : Fin d) :
    (∃ t : ℤ, O.lo j = base z j + t * mesh k) ∧ ∃ t : ℤ, O.hi j = base z j + t * mesh k := by
  obtain ⟨s, _, hs⟩ := exists_cells h
  have hsub : ∀ m ∈ s, (sub z k m).toBox.closedSet ⊆ O.closedSet := fun m hm => by
    rw [hs]; exact subset_biUnion_of_mem (u := fun m => (sub z k m).toBox.closedSet) hm
  have hlo : O.lo ∈ O.closedSet := fun i => ⟨le_rfl, (hO i).le⟩
  have hhi : O.hi ∈ O.closedSet := fun i => ⟨(hO i).le, le_rfl⟩
  have hbox : ∀ m, (sub z k m).toBox.lo ∈ (sub z k m).toBox.closedSet ∧
      (sub z k m).toBox.hi ∈ (sub z k m).toBox.closedSet := fun m =>
    ⟨fun i => ⟨le_rfl, (sub_nondeg z k m i).le⟩, fun i => ⟨(sub_nondeg z k m i).le, le_rfl⟩⟩
  constructor
  · have h1 := hlo
    rw [hs, mem_iUnion₂] at h1
    obtain ⟨m, hm, hx⟩ := h1
    refine ⟨((m j : ℕ) : ℤ), ?_⟩
    have a := (hx j).1
    have b := (hsub m hm (hbox m).1 j).1
    rw [sub_lo] at a b
    push_cast
    linarith
  · have h1 := hhi
    rw [hs, mem_iUnion₂] at h1
    obtain ⟨m, hm, hx⟩ := h1
    refine ⟨((m j : ℕ) : ℤ) + 1, ?_⟩
    have a := (hx j).2
    have b := (hsub m hm (hbox m).2 j).2
    rw [sub_hi] at a b
    push_cast
    linarith

theorem volume_toSet_le [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) :
    volume.real O.toSet ≤ N * mesh k ^ d := by
  obtain ⟨s, hsN, hs⟩ := exists_cells h
  have hfin : ∀ m, volume (sub z k m).toBox.closedSet ≠ ⊤ := fun m =>
    (sub z k m).toBox.isCompact_closedSet.measure_lt_top.ne
  have hvol : ∀ m, volume.real (sub z k m).toBox.closedSet = mesh k ^ d := by
    intro m
    rw [measureReal_def, Box.closedSet_eq_Icc,
      Real.volume_Icc_pi_toReal (fun j => (sub_nondeg z k m j).le)]
    have : ∀ j, (sub z k m).toBox.hi j - (sub z k m).toBox.lo j = mesh k := fun j => by
      rw [sub_lo, sub_hi]; ring
    simp [this]
  calc volume.real O.toSet ≤ volume.real (⋃ m ∈ s, (sub z k m).toBox.closedSet) :=
        measureReal_mono (hs ▸ O.toSet_subset_closedSet)
          (measure_biUnion_lt_top s.finite_toSet fun m _ => (hfin m).lt_top).ne
    _ ≤ ∑ m ∈ s, volume.real (sub z k m).toBox.closedSet := measureReal_biUnion_finset_le _ _
    _ = s.card * mesh k ^ d := by simp [hvol]
    _ ≤ N * mesh k ^ d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsN) (pow_nonneg (mesh_pos k).le _)

open scoped Classical in
/-- The cubes of side `3^{-l}` of the cell that lie in `O`. -/
def inside (z : Fin d → ℤ) (O : Box d) (l : ℕ) : Finset (Fin d → Fin (3 ^ l)) :=
  Finset.univ.filter fun m => (sub z l m).toSet ⊆ O.toSet

theorem mem_inside {l : ℕ} {m} : m ∈ inside z O l ↔ (sub z l m).toSet ⊆ O.toSet := by
  simp [inside]

/-- A point of `O` off the grid lies in a cube of side `3^{-l}` of `O`, for `l ≥ k`. -/
theorem exists_mem_inside [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) {x : Vec d} (hx : x ∈ O.toSet) (hg : Generic z l x) :
    ∃ m ∈ inside z O l, x ∈ (sub z l m).toSet := by
  have hQ := closedSet_subset_cell h (O.toSet_subset_closedSet hx)
  obtain ⟨m, hm⟩ := exists_mem_closed_sub l hQ
  have hopen : ∀ (i : ℕ), Generic z i x → ∀ m : Fin d → Fin (3 ^ i),
      x ∈ (sub z i m).toBox.closedSet → x ∈ (sub z i m).toSet := by
    intro i hi m hm
    rw [mem_sub_closedSet] at hm
    rw [mem_sub_toSet]
    refine fun j => ⟨lt_of_le_of_ne (hm j).1 fun e => ?_, lt_of_le_of_ne (hm j).2 fun e => ?_⟩
    · exact hi j ((m j : ℕ) : ℤ) (by rw [← e]; norm_cast)
    · exact hi j (((m j : ℕ) : ℤ) + 1) (by rw [e]; push_cast; ring)
  have hx' := hopen l hg m hm
  refine ⟨m, mem_inside.2 ?_, hx'⟩
  obtain ⟨s, _, hs⟩ := exists_cells h
  have h1 := O.toSet_subset_closedSet hx
  rw [hs, mem_iUnion₂] at h1
  obtain ⟨m', hm', hxm'⟩ := h1
  have h2 := hopen k (hg.mono hl) m' hxm'
  refine (sub_subset_of_mem hl hx' h2).trans ?_
  rw [← Cube.toBox_toSet]
  refine Box.toSet_mono_of_closedSet ?_
  rw [hs]
  exact subset_biUnion_of_mem (u := fun m => (sub z k m).toBox.closedSet) hm'

theorem ae_mem_inside [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) : ∀ᵐ x ∂volume.restrict O.toSet, ∃ m ∈ inside z O l, x ∈ (sub z l m).toSet := by
  filter_upwards [ae_restrict_mem O.measurableSet_toSet,
    ae_restrict_of_ae (ae_generic z)] with x hx hg
  exact exists_mem_inside h hl hx (hg l)

theorem sub_measurableSet (z : Fin d → ℤ) (l : ℕ) (m) : MeasurableSet (sub z l m).toSet :=
  (sub z l m).toBox.measurableSet_toSet

theorem restrict_eq_sum [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) :
    volume.restrict O.toSet =
      Measure.sum fun m : inside z O l => volume.restrict (sub z l m.1).toSet := by
  have hae : O.toSet =ᵐ[volume] ⋃ m : inside z O l, (sub z l m.1).toSet := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_generic z] with x hg
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨m, hm, hxm⟩ := exists_mem_inside h hl hx (hg l)
      exact ⟨⟨m, hm⟩, hxm⟩
    · rintro ⟨m, hm⟩
      exact mem_inside.1 m.2 hm
  rw [Measure.restrict_congr_set hae, Measure.restrict_iUnion
    (fun a b hab => sub_disjoint z l (fun e => hab (Subtype.ext e)))
    fun m => sub_measurableSet z l m.1]

/-- The integral over `O` is the sum of the integrals over its cubes. -/
theorem setIntegral_eq_sum [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec d → E}
    (hf : IntegrableOn f O.toSet) :
    ∫ x in O.toSet, f x = ∑ m ∈ inside z O l, ∫ x in (sub z l m).toSet, f x := by
  have hf' : Integrable f
      (Measure.sum fun m : inside z O l => volume.restrict (sub z l m.1).toSet) := by
    rw [← restrict_eq_sum h hl]; exact hf
  rw [restrict_eq_sum h hl, integral_sum_measure hf', tsum_fintype,
    ← Finset.sum_coe_sort (inside z O l) fun m => ∫ x in (sub z l m).toSet, f x]

theorem volume_real_sub (z : Fin d → ℤ) (l : ℕ) (m) :
    volume.real (sub z l m).toSet = mesh l ^ d := by
  rw [measureReal_def, Cube.volume_toSet, sub_side]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mesh_pos l).le]

/-! ## Terminals on a patch -/

theorem position_dir (z : Fin d → ℤ) {n : ℕ} (x : Terminal d n) :
    (unitCell z).position x x.dir = if x.positive then base z x.dir + 1 else base z x.dir := by
  change (z x.dir : ℝ) + 1 * x.point x.dir = _
  simp only [Terminal.point, dite_eq_left, Terminal.sign, base]
  split_ifs <;> ring

theorem position_ne (z : Fin d → ℤ) {n : ℕ} (x : Terminal d n) {j : Fin d} (h : j ≠ x.dir) :
    (unitCell z).position x j =
      base z j + (((x.idx ⟨j, h⟩ : ℕ) : ℝ) + 1 / 2) * mesh n := by
  change (z j : ℝ) + 1 * x.point j = _
  simp only [Terminal.point, dite_eq_right h, base]
  ring

theorem mem_square_iff (z : Fin d → ℤ) {n : ℕ} (x : Terminal d n) (y : Vec d) :
    y ∈ (unitCell z).square x ↔ y x.dir = (unitCell z).position x x.dir ∧
      ∀ j ≠ x.dir, |y j - (unitCell z).position x j| < mesh n / 2 := by
  change (_ ∧ ∀ j ≠ x.dir, |y j - (unitCell z).position x j| < 1 * mesh n / 2) ↔ _
  rw [one_mul]

theorem position_mem_square (z : Fin d → ℤ) {n : ℕ} (x : Terminal d n) :
    (unitCell z).position x ∈ (unitCell z).square x :=
  (mem_square_iff z x _).2 ⟨rfl, fun _ _ => by simpa using half_pos (mesh_pos n)⟩

theorem abs_sub_position_le {z : Fin d → ℤ} {n : ℕ} {x : Terminal d n} {y : Vec d}
    (hy : y ∈ (unitCell z).square x) : ‖y - (unitCell z).position x‖ ≤ mesh n / 2 := by
  rw [mem_square_iff] at hy
  refine (pi_norm_le_iff_of_nonneg (half_pos (mesh_pos n)).le).2 fun j => ?_
  by_cases h : j = x.dir
  · subst h
    rw [Pi.sub_apply, hy.1, sub_self, norm_zero]
    exact (half_pos (mesh_pos n)).le
  · exact (hy.2 j h).le

/-- The squares of the terminals lie on the boundary of the cell. -/
theorem square_subset_cell_boundary (z : Fin d → ℤ) {n : ℕ} (x : Terminal d n) :
    (unitCell z).square x ⊆ (unitCell z).toBox.boundary := by
  intro y hy
  rw [mem_square_iff] at hy
  have hm := mesh_pos n
  have hdir := hy.1
  rw [position_dir] at hdir
  refine ⟨fun j => ?_, fun h => ?_⟩
  · rw [cell_lo, cell_hi]
    by_cases hj : j = x.dir
    · subst hj
      split_ifs at hdir <;> exact ⟨by linarith, by linarith⟩
    · have h1 := abs_lt.1 (hy.2 j hj)
      rw [position_ne z x hj] at h1
      have h2 : ((x.idx ⟨j, hj⟩ : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
        exact_mod_cast (x.idx ⟨j, hj⟩).2
      have h3 := mul_le_mul_of_nonneg_right h2 hm.le
      rw [three_pow_mul_mesh] at h3
      have h4 : 0 ≤ ((x.idx ⟨j, hj⟩ : ℕ) : ℝ) * mesh n := by positivity
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have := h x.dir
    rw [cell_lo, cell_hi] at this
    split_ifs at hdir <;> linarith [this.1, this.2]

/-- A square of a terminal that meets the closed patch on a face of the cell lies on `∂O`. -/
theorem square_subset_boundary [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O)
    (hO : O.IsNondegenerate) {n : ℕ} (hkn : k ≤ n) {x : Terminal d n} {y : Vec d}
    (hy : y ∈ (unitCell z).square x) (hyO : y ∈ O.closedSet) :
    (unitCell z).square x ⊆ O.boundary := by
  intro w hw
  rw [mem_square_iff] at hy hw
  have hm := mesh_pos n
  have hcell := closedSet_subset_cell h
  have hdir := hy.1
  rw [position_dir] at hdir
  have hwdir : w x.dir = y x.dir := by rw [hw.1, hy.1]
  have hcl : w ∈ O.closedSet := by
    intro j
    by_cases hj : j = x.dir
    · subst hj; rw [hwdir]; exact hyO _
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := exists_grid_corners h hO j
    have hy1 := abs_lt.1 (hy.2 j hj)
    have hw1 := abs_lt.1 (hw.2 j hj)
    rw [position_ne z x hj] at hy1 hw1
    set a : ℕ := (x.idx ⟨j, hj⟩ : ℕ) with ha
    have hq : mesh k = (3 : ℝ) ^ (n - k) * mesh n := (pow_sub_mul_mesh hkn).symm
    have hlo : s * 3 ^ (n - k) ≤ (a : ℤ) := by
      have h1 : ((s * 3 ^ (n - k) : ℤ) : ℝ) * mesh n < (((a : ℤ) + 1 : ℤ) : ℝ) * mesh n := by
        have h2 := (hyO j).1
        rw [hs, hq] at h2
        push_cast
        nlinarith only [h2, hy1.2]
      have h3 : (s * 3 ^ (n - k) : ℤ) < (a : ℤ) + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right h1 hm.le
      omega
    have hhi : (a : ℤ) + 1 ≤ t * 3 ^ (n - k) := by
      have h1 : (((a : ℤ)) : ℝ) * mesh n < ((t * 3 ^ (n - k) : ℤ) : ℝ) * mesh n := by
        have h2 := (hyO j).2
        rw [ht, hq] at h2
        push_cast
        nlinarith only [h2, hy1.1]
      have h3 : (a : ℤ) < t * 3 ^ (n - k) := by
        exact_mod_cast lt_of_mul_lt_mul_right h1 hm.le
      omega
    have c1 : (s : ℝ) * 3 ^ (n - k) ≤ (a : ℝ) := by exact_mod_cast hlo
    have c2 : (a : ℝ) + 1 ≤ (t : ℝ) * 3 ^ (n - k) := by exact_mod_cast hhi
    have d1 := mul_le_mul_of_nonneg_right c1 hm.le
    have d2 := mul_le_mul_of_nonneg_right c2 hm.le
    rw [hs, ht, hq]
    constructor
    · nlinarith only [d1, hw1.1]
    · nlinarith only [d2, hw1.2]
  refine ⟨hcl, fun hin => ?_⟩
  have h1 := hin x.dir
  have h2 := hcell hyO x.dir
  have h3 := hcell (show O.lo ∈ O.closedSet from fun i => ⟨le_rfl, (hO i).le⟩) x.dir
  have h4 := hcell (show O.hi ∈ O.closedSet from fun i => ⟨(hO i).le, le_rfl⟩) x.dir
  have h5 := hyO x.dir
  rw [hwdir] at h1
  rw [cell_lo, cell_hi] at h2 h3 h4
  split_ifs at hdir <;> linarith [h1.1, h1.2, h3.1, h4.2, h5.1, h5.2]

/-! ## The surface measure on `∂O ∩ ∂Q` -/

theorem mem_cutTerminals {n : ℕ} {x : Terminal d n} {Q : Cube d} :
    x ∈ cutTerminals Q n O ↔ Q.square x ⊆ O.boundary := by
  simp [cutTerminals]

theorem cell_valid (hcc : CellContacts.Stmt) (z : Fin d → ℤ) (n : ℕ) :
    ((unitCell z).contacts n (mesh n)⁻¹).IsValid (unitCell z).toBox :=
  (hcc d (unitCell z) one_pos n _ (inv_pos.2 (mesh_pos n))).1

theorem square_measurableSet (hcc : CellContacts.Stmt) (z : Fin d → ℤ) {n : ℕ}
    (x : Terminal d n) : MeasurableSet ((unitCell z).square x) :=
  (cell_valid hcc z n).measurable x

theorem square_disjoint (hcc : CellContacts.Stmt) (z : Fin d → ℤ) (n : ℕ) :
    Pairwise fun x y : Terminal d n =>
      Disjoint ((unitCell z).square x) ((unitCell z).square y) :=
  (cell_valid hcc z n).disjoint

theorem surface_restrict_cell [NeZero d] (hsb : TraceSubBox.Stmt)
    (h : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) :
    O.surface.restrict (unitCell z).toBox.boundary =
      (unitCell z).toBox.surface.restrict O.boundary :=
  (hsb d O (unitCell z).toBox hO (cell_nondeg z) (toSet_subset_cell h)).1

/-- On a square of the patch the two surface measures agree. -/
theorem surface_restrict_square [NeZero d] (hsb : TraceSubBox.Stmt)
    (h : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) {n : ℕ}
    (x : cutTerminals (unitCell z) n O) :
    O.surface.restrict ((unitCell z).square x.1) =
      (unitCell z).toBox.surface.restrict ((unitCell z).square x.1) := by
  have h1 := square_subset_cell_boundary z x.1
  have h2 := mem_cutTerminals.1 x.2
  rw [← Measure.restrict_restrict_of_subset h1, surface_restrict_cell hsb h hO,
    Measure.restrict_restrict_of_subset h2]

theorem surface_real_square [NeZero d] (hsb : TraceSubBox.Stmt) (hcc : CellContacts.Stmt)
    (h : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) {n : ℕ}
    (x : cutTerminals (unitCell z) n O) :
    O.surface.real ((unitCell z).square x.1) = contactArea d n := by
  have h1 := congrArg (fun μ : Measure (Vec d) => μ.real Set.univ)
    (surface_restrict_square hsb h hO x)
  simp only [measureReal_restrict_apply_univ] at h1
  rw [h1, (hcc d (unitCell z) one_pos n _ one_pos).2 x.1]
  simp [unitCell]

/-- Almost every point of `∂O ∩ ∂Q` lies in the square of a terminal of the patch. -/
theorem ae_mem_square [NeZero d] (hsb : TraceSubBox.Stmt) (hcc : CellContacts.Stmt)
    (h : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) {n : ℕ}
    (hkn : k ≤ n) :
    ∀ᵐ y ∂O.surface.restrict (unitCell z).toBox.boundary,
      ∃ x : cutTerminals (unitCell z) n O, y ∈ (unitCell z).square x.1 := by
  have h1 : ∀ᵐ y ∂(unitCell z).toBox.surface,
      y ∈ ⋃ x : Terminal d n, (unitCell z).square x :=
    mem_ae_iff.2 (cell_valid hcc z n).cover
  have h2 : ∀ᵐ y ∂O.surface.restrict (unitCell z).toBox.boundary, y ∈ O.boundary :=
    ae_restrict_of_ae (Box.ae_surface_mem_boundary hO)
  rw [surface_restrict_cell hsb h hO] at h2 ⊢
  filter_upwards [h2, ae_restrict_of_ae h1] with y hyO hy
  obtain ⟨x, hx⟩ := mem_iUnion.1 hy
  exact ⟨⟨x, mem_cutTerminals.2 (square_subset_boundary h hO hkn hx hyO.1)⟩, hx⟩

theorem restrict_cell_eq_sum [NeZero d] (hsb : TraceSubBox.Stmt) (hcc : CellContacts.Stmt)
    (h : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) {n : ℕ}
    (hkn : k ≤ n) :
    O.surface.restrict (unitCell z).toBox.boundary =
      Measure.sum fun x : cutTerminals (unitCell z) n O =>
        O.surface.restrict ((unitCell z).square x.1) := by
  set U := ⋃ x : cutTerminals (unitCell z) n O, (unitCell z).square x.1 with hU
  have hsub : U ⊆ (unitCell z).toBox.boundary :=
    iUnion_subset fun x => square_subset_cell_boundary z x.1
  have h1 : (O.surface.restrict (unitCell z).toBox.boundary).restrict U =
      O.surface.restrict (unitCell z).toBox.boundary :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_mem_square hsb hcc h hO hkn).mono fun y ⟨x, hx⟩ => mem_iUnion.2 ⟨x, hx⟩)
  rw [← h1, Measure.restrict_restrict_of_subset hsub, hU, Measure.restrict_iUnion
    (fun a b hab => square_disjoint hcc z n (fun e => hab (Subtype.ext e)))
    fun x => square_measurableSet hcc z x.1]

/-- The integral over `∂O ∩ ∂Q` is the sum over the squares of the patch. -/
theorem integral_cell_boundary [NeZero d] (hsb : TraceSubBox.Stmt) (hcc : CellContacts.Stmt)
    (h : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) {n : ℕ}
    (hkn : k ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec d → E}
    (hf : Integrable f (O.surface.restrict (unitCell z).toBox.boundary)) :
    ∫ y in (unitCell z).toBox.boundary, f y ∂O.surface =
      ∑ x : cutTerminals (unitCell z) n O, ∫ y in (unitCell z).square x.1, f y ∂O.surface := by
  rw [restrict_cell_eq_sum hsb hcc h hO hkn] at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]

theorem square_le_cell (z : Fin d → ℤ) {n : ℕ} (x : Terminal d n) (μ : Measure (Vec d)) :
    μ.restrict ((unitCell z).square x) ≤ μ.restrict (unitCell z).toBox.boundary :=
  Measure.restrict_mono (square_subset_cell_boundary z x) le_rfl

/-- On the boundary of the patch, the complement of the cut is `∂O ∩ ∂Q`. -/
theorem surface_restrict_compl_cut (hO : O.IsNondegenerate) (B : Set (Vec d)) :
    O.surface.restrict (O.boundary \ B)ᶜ = O.surface.restrict B := by
  refine Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [Box.ae_surface_mem_boundary hO] with y hy
  change ¬ (y ∈ O.boundary ∧ y ∉ B) ↔ y ∈ B
  tauto

theorem measurableSet_boundary (B : Box d) : MeasurableSet B.boundary :=
  B.isCompact_closedSet.measurableSet.diff B.measurableSet_toSet

/-- If the patch has a square on the boundary of the cell, then `∂O ∩ ∂Q` has at least the area
of a face of a cube of side `3^{-k}`. -/
theorem area_cut_ge [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O)
    (hO : O.IsNondegenerate) {n : ℕ} (x : cutTerminals (unitCell z) n O) :
    mesh k ^ (d - 1) ≤ O.surface.real (O.boundary ∩ (unitCell z).toBox.boundary) := by
  set y := (unitCell z).position x.1 with hy
  have hysq := position_mem_square z x.1
  have hyO : y ∈ O.closedSet := (mem_cutTerminals.1 x.2 hysq).1
  obtain ⟨s, _, hs⟩ := exists_cells h
  have h1 := hyO
  rw [hs, mem_iUnion₂] at h1
  obtain ⟨m, hm, hym⟩ := h1
  have hRO : (sub z k m).toBox.closedSet ⊆ O.closedSet := by
    rw [hs]; exact subset_biUnion_of_mem (u := fun m => (sub z k m).toBox.closedSet) hm
  set R := (sub z k m).toBox with hR
  set i := x.1.dir with hi
  have hydir : y i = if x.1.positive then base z i + 1 else base z i := position_dir z x.1
  have hRQ := cube_closedSet_subset_cell (z := z) m
  have hRlo : R.lo ∈ R.closedSet := fun j => ⟨le_rfl, (sub_nondeg z k m j).le⟩
  have hRhi : R.hi ∈ R.closedSet := fun j => ⟨(sub_nondeg z k m j).le, le_rfl⟩
  have hOlo : ∀ j, O.lo j ≤ R.lo j := fun j => (hRO hRlo j).1
  have hOhi : ∀ j, R.hi j ≤ O.hi j := fun j => (hRO hRhi j).2
  have hQO : ∀ j, base z j ≤ O.lo j ∧ O.hi j ≤ base z j + 1 := fun j => by
    have h2 := closedSet_subset_cell h (show O.lo ∈ O.closedSet from
      fun i => ⟨le_rfl, (hO i).le⟩) j
    have h3 := closedSet_subset_cell h (show O.hi ∈ O.closedSet from
      fun i => ⟨(hO i).le, le_rfl⟩) j
    rw [cell_lo, cell_hi] at h2 h3
    exact ⟨h2.1, h3.2⟩
  have hside : ∀ j, R.hi j - R.lo j = mesh k := fun j => by
    rw [hR, sub_lo, sub_hi]; ring
  have key : ∀ t : ℝ, t = y i → (t = O.hi i ∨ t = O.lo i) → t ∈ Set.Icc (R.lo i) (R.hi i) →
      (t = base z i + 1 ∨ t = base z i) →
      mesh k ^ (d - 1) ≤ (O.faceMeasure i t).real (O.boundary ∩ (unitCell z).toBox.boundary) := by
    intro t _ htO htR htQ
    have hmem : ∀ w ∈ R.faceBase i, facePoint i t w ∈
        O.boundary ∩ (unitCell z).toBox.boundary := by
      intro w hw
      have hcl : facePoint i t w ∈ R.closedSet := facePoint_mem_closedSet htR hw
      have hfi : facePoint i t w i = t := facePoint_self i t w
      refine ⟨⟨hRO hcl, fun hin => ?_⟩, ⟨hRQ hcl, fun hin => ?_⟩⟩
      · have := hin i
        rw [hfi] at this
        rcases htO with e | e <;> linarith [this.1, this.2]
      · have := hin i
        rw [hfi, cell_lo, cell_hi] at this
        rcases htQ with e | e <;> linarith [this.1, this.2]
    have hms : MeasurableSet (O.boundary ∩ (unitCell z).toBox.boundary) :=
      (measurableSet_boundary _).inter (measurableSet_boundary _)
    rw [measureReal_def, Box.faceMeasure, Measure.map_apply (measurable_facePoint i t) hms]
    have hfb : R.faceBase i ⊆ facePoint i t ⁻¹' (O.boundary ∩ (unitCell z).toBox.boundary) ∩
        O.faceBase i := by
      intro w hw
      refine ⟨hmem w hw, fun j _ => ?_⟩
      have := hw j trivial
      exact ⟨lt_of_le_of_lt (hOlo j) this.1, lt_of_lt_of_le this.2 (hOhi j)⟩
    have hvol : volume (R.faceBase i) = ENNReal.ofReal (mesh k) ^ (d - 1) := by
      rw [Box.faceBase, Real.volume_pi_Ioo]
      simp only [hside, Finset.prod_const, Finset.card_univ]
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    have hle : ENNReal.ofReal (mesh k) ^ (d - 1) ≤
        (volume.restrict (O.faceBase i))
          (facePoint i t ⁻¹' (O.boundary ∩ (unitCell z).toBox.boundary)) := by
      rw [← hvol, Measure.restrict_apply (measurable_facePoint i t hms)]
      exact measure_mono hfb
    have hfin : (volume.restrict (O.faceBase i))
        (facePoint i t ⁻¹' (O.boundary ∩ (unitCell z).toBox.boundary)) ≠ ⊤ := by
      rw [Measure.restrict_apply (measurable_facePoint i t hms)]
      refine ((measure_mono Set.inter_subset_right).trans_lt ?_).ne
      rw [Box.faceBase, Real.volume_pi_Ioo]
      exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
    have := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mesh_pos k).le] at this
  have hle : ∀ t, (t = O.hi i ∨ t = O.lo i) → O.faceMeasure i t ≤ O.surface := by
    intro t ht
    have h2 : O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i) ≤ O.surface :=
      Finset.single_le_sum (f := fun i => O.faceMeasure i (O.hi i) + O.faceMeasure i (O.lo i))
        (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
    rcases ht with rfl | rfl
    · exact (Measure.le_add_right le_rfl).trans h2
    · exact (Measure.le_add_left le_rfl).trans h2
  have hyR : y i ∈ Set.Icc (R.lo i) (R.hi i) := hym i
  have hyQ : y i = base z i + 1 ∨ y i = base z i := by
    rw [hydir]; split_ifs <;> simp
  have hyO' : y i = O.hi i ∨ y i = O.lo i := by
    rw [hydir]
    split_ifs with hp
    · rw [ite_eq_left hp] at hydir
      exact Or.inl (le_antisymm (hydir ▸ (hyO i).2) (hQO i).2)
    · rw [ite_eq_right hp] at hydir
      exact Or.inr (le_antisymm (hQO i).1 (hydir ▸ (hyO i).1))
  refine (key (y i) rfl hyO' hyR hyQ).trans ?_
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hle _ hyO' _)

end

end HDHC.C6
