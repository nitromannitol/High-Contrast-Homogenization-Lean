module

public import HDHC.Defs.Cell.Patch
public import HDHC.Defs.Network.Facts
public import HDHC.Proofs.Cell.PatchTests.Network
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Helpers for `PatchTests`: terminals of a patch and overlap of the patches

A terminal whose position lies in a union of descendants of side `r ≥ ε` has its whole square in
that union, so `ψ_i` vanishes at the terminals outside `T_i`. The bounded overlap of the boxes is
then used for sums over the terminals and for integrals over the boxes.
-/

public section

open MeasureTheory

namespace HDHC.PatchTestsAux

variable {d n k : ℕ}

/-- The descendants of side `3^{-j}` of a unit cell lie on the grid of that side. -/
theorem descendant_grid (z : Fin d → ℤ) {R : Cube d} (h : IsTriadicDescendant (unitCell z) R) :
    ∃ j : ℕ, R.side = mesh j ∧
      ∀ i, ∃ l : ℕ, l < 3 ^ j ∧ R.center i - R.side / 2 = (z i : ℝ) - 1 / 2 + l * mesh j := by
  induction h with
  | refl =>
    refine ⟨0, by simp [unitCell, mesh], fun i => ⟨0, by simp, ?_⟩⟩
    simp [unitCell, intVec]
  | @third R _ e ih =>
    obtain ⟨j, hs, hl⟩ := ih
    have hm : mesh j = 3 * mesh (j + 1) := by simp only [mesh, pow_succ, mul_inv]; ring
    refine ⟨j + 1, ?_, fun i => ?_⟩
    · simp only [Cube.third, hs, hm]; ring
    · obtain ⟨l, hlt, he⟩ := hl i
      refine ⟨3 * l + (e i : ℕ), ?_, ?_⟩
      · have := (e i).isLt
        rw [pow_succ]; omega
      · simp only [Cube.third]
        have hc : R.center i = (z i : ℝ) - 1 / 2 + l * mesh j + R.side / 2 := by linarith
        rw [hc, hs, hm]; push_cast; ring

theorem mesh_injective : Function.Injective mesh := fun a b h => by
  simp only [mesh, inv_inj] at h
  exact pow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num) h

theorem position_apply (z : Fin d → ℤ) (x : Terminal d n) (i : Fin d) :
    (unitCell z).position x i = (z i : ℝ) + x.point i := by
  simp [Cube.position, unitCell, intVec]

theorem position_mem_closedSet (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell z).position x ∈ (unitCell z).toBox.closedSet := fun i => by
  have h := abs_le.1 (x.point_mem i)
  rw [position_apply]
  simp only [Cube.toBox, unitCell, intVec]
  constructor <;> linarith [h.1, h.2]

theorem position_mem_square (z : Fin d → ℤ) (x : Terminal d n) :
    (unitCell z).position x ∈ (unitCell z).square x := by
  refine ⟨rfl, fun j _ => ?_⟩
  have := mesh_pos n
  simp [unitCell, this]

/-- A side-`r` descendant that contains a terminal contains its whole square, `r ≥ ε`. -/
theorem square_subset_descendant (z : Fin d → ℤ) (hk : k ≤ n) {R : Cube d}
    (hR : IsTriadicDescendant (unitCell z) R) (hs : R.side = mesh k) (x : Terminal d n)
    (hx : (unitCell z).position x ∈ R.toBox.closedSet) :
    (unitCell z).square x ⊆ R.toBox.closedSet := by
  obtain ⟨j, hj, hl⟩ := descendant_grid z hR
  obtain rfl : j = k := mesh_injective (hj.symm.trans hs)
  intro y hy i
  by_cases hi : i = x.dir
  · subst hi
    rw [hy.1]; exact hx x.dir
  obtain ⟨l, -, he⟩ := hl i
  have h1 := hy.2 i hi
  have h2 := hx i
  simp only [Cube.toBox] at h2 ⊢
  have hu : unitCell z = ⟨intVec z, 1⟩ := rfl
  rw [position_apply] at h1 h2
  rw [hu] at h1
  simp only [one_mul] at h1
  set t : ℕ := (x.idx ⟨i, hi⟩ : ℕ) with ht
  have hp : x.point i = -(1 / 2) + (t + 1 / 2) * mesh n := by
    simp [Terminal.point, hi, ht]
  have hhi : R.center i + R.side / 2 = (z i : ℝ) - 1 / 2 + l * mesh j + mesh j := by
    rw [hj] at he ⊢; linarith
  rw [he, hhi] at h2 ⊢
  rw [hp] at h1 h2
  have hε := mesh_pos n
  have hrat : mesh j = ((3 ^ (n - j) : ℕ) : ℝ) * mesh n := by
    have h3 : (3 : ℝ) ^ n = 3 ^ (n - j) * 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h4 : (3 : ℝ) ^ (n - j) ≠ 0 := by positivity
    simp only [mesh, Nat.cast_pow, Nat.cast_ofNat, h3, mul_inv]
    field_simp
  set p : ℕ := 3 ^ (n - j) with hpdef
  have e1 : (l : ℝ) * mesh j = ((l * p : ℕ) : ℝ) * mesh n := by rw [hrat]; push_cast; ring
  rw [e1, hrat] at h2 ⊢
  -- the midpoint `(t + 1/2) ε` lies between two grid points of side `ε`
  have low : ((l * p : ℕ) : ℝ) * mesh n ≤ ((t : ℕ) : ℝ) * mesh n := by
    have h5 : ((l * p : ℕ) : ℝ) ≤ t + 1 / 2 := by
      have h6 : ((l * p : ℕ) : ℝ) * mesh n ≤ (t + 1 / 2) * mesh n := by linarith [h2.1]
      exact le_of_mul_le_mul_right h6 hε
    have h7 : l * p < t + 1 := by
      have : ((l * p : ℕ) : ℝ) < t + 1 := by linarith
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 h7) hε.le
  have up : ((t : ℕ) : ℝ) * mesh n + mesh n ≤ ((l * p : ℕ) : ℝ) * mesh n + (p : ℝ) * mesh n := by
    have h5 : (t : ℝ) + 1 / 2 ≤ ((l * p : ℕ) : ℝ) + p := by
      have h6 : (t + 1 / 2) * mesh n ≤ (((l * p : ℕ) : ℝ) + p) * mesh n := by
        rw [add_mul]; linarith [h2.2]
      exact le_of_mul_le_mul_right h6 hε
    have h7 : t < l * p + p := by
      have : (t : ℝ) < ((l * p + p : ℕ) : ℝ) := by push_cast at h5 ⊢; linarith
      exact_mod_cast this
    have h8 : (t : ℝ) + 1 ≤ ((l * p : ℕ) : ℝ) + p := by exact_mod_cast h7
    have h9 := mul_le_mul_of_nonneg_right h8 hε.le
    linarith
  have hb := abs_lt.1 h1
  constructor <;> linarith [hb.1, hb.2]

/-! ## Unions of descendants -/

variable {N : ℕ} {r : ℝ} {O : Box d} {z : Fin d → ℤ}

theorem closedSet_subset_of_isCellUnion (hO : IsCellUnion (unitCell z) r N O) :
    O.closedSet ⊆ (unitCell z).toBox.closedSet := by
  obtain ⟨s, -, hs, he⟩ := hO
  rw [he]
  refine Set.iUnion₂_subset fun R hR => ?_
  obtain ⟨j, hj, hl⟩ := descendant_grid z (hs R hR).1
  intro y hy i
  obtain ⟨l, hlt, h1⟩ := hl i
  have h2 := hy i
  simp only [Cube.toBox] at h2 ⊢
  have hu : unitCell z = ⟨intVec z, 1⟩ := rfl
  rw [hu]; simp only [intVec]
  have h3 : ((l : ℝ) + 1) * mesh j ≤ 1 := by
    have h4 : (l : ℝ) + 1 ≤ 3 ^ j := by exact_mod_cast hlt
    refine (mul_le_mul_of_nonneg_right h4 (mesh_pos j).le).trans_eq ?_
    exact mul_inv_cancel₀ (by positivity)
  have h5 : 0 ≤ (l : ℝ) * mesh j := mul_nonneg (Nat.cast_nonneg _) (mesh_pos j).le
  rw [hj] at h2 h1
  constructor <;> linarith [h2.1, h2.2]

theorem toSet_subset_of_isCellUnion (hO : IsCellUnion (unitCell z) r N O)
    (hn : O.IsNondegenerate) : O.toSet ⊆ (unitCell z).toBox.toSet := by
  intro y hy i
  have hc : ∀ t, O.lo i ≤ t → t ≤ O.hi i → Function.update y i t ∈ O.closedSet := by
    intro t h1 h2 j
    rcases eq_or_ne j i with rfl | hji
    · simp [h1, h2]
    · simp only [Function.update_of_ne hji]
      exact ⟨(hy j).1.le, (hy j).2.le⟩
  have h1 := closedSet_subset_of_isCellUnion hO (hc _ le_rfl (hn i).le) i
  have h2 := closedSet_subset_of_isCellUnion hO (hc _ (hn i).le le_rfl) i
  simp only [Function.update_self] at h1 h2
  exact ⟨h1.1.trans_lt (hy i).1, (hy i).2.trans_le h2.2⟩

/-- A terminal whose position is in the union has its square in the boundary of the union. -/
theorem mem_cutTerminals (hO : IsCellUnion (unitCell z) (mesh k) N O) (hn : O.IsNondegenerate)
    (hk : k ≤ n) (x : Terminal d n) (hx : (unitCell z).position x ∈ O.closedSet) :
    x ∈ cutTerminals (unitCell z) n O := by
  have hsub : (unitCell z).square x ⊆ O.closedSet := by
    obtain ⟨s, -, hs, he⟩ := hO
    rw [he] at hx ⊢
    obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 hx
    exact (square_subset_descendant z hk (hs R hR).1 (hs R hR).2 x hxR).trans
      (Set.subset_iUnion₂ (s := fun R _ => Cube.toBox R |>.closedSet) R hR)
  have hbd : (unitCell z).square x ⊆ O.boundary := by
    intro y hy
    refine ⟨hsub hy, fun hy' => ?_⟩
    have h1 := toSet_subset_of_isCellUnion hO hn hy' x.dir
    have h2 : y x.dir = (z x.dir : ℝ) + x.sign / 2 := by
      rw [hy.1, position_apply]; simp [Terminal.point]
    simp only [Cube.toBox] at h1
    have hu : unitCell z = ⟨intVec z, 1⟩ := rfl
    rw [hu] at h1
    simp only [intVec, h2, Terminal.sign] at h1
    split_ifs at h1 <;> linarith [h1.1, h1.2]
  simpa [cutTerminals] using hbd

theorem position_mem_of_mem_cutTerminals {x : Terminal d n}
    (hx : x ∈ cutTerminals (unitCell z) n O) : (unitCell z).position x ∈ O.closedSet := by
  have h : (unitCell z).square x ⊆ O.boundary := by simpa [cutTerminals] using hx
  exact (h (position_mem_square z x)).1

/-! ## The values of a family at the terminals, and overlap -/

variable {ι : Type*} [Fintype ι] {ψ : ι → Vec d → ℝ} {Os : ι → Box d} {N' : ℕ} {κ : ℝ}

theorem cover_eq_zero (hc : IsPatchCover (unitCell z) N N' (mesh k) ψ Os) (hk : k ≤ n) (i : ι)
    (x : Terminal d n) (hx : x ∉ cutTerminals (unitCell z) n (Os i)) :
    ψ i ((unitCell z).position x) = 0 :=
  hc.eq_zero i _ (position_mem_closedSet z x)
    (.inl fun h => hx (mem_cutTerminals (hc.isCellUnion i) (hc.nondegenerate i) hk x h))

theorem abs_family_le (hc : IsPatchCover (unitCell z) N N' (mesh k) ψ Os) (hκ : 0 ≤ κ)
    (hψ : ∀ i, IsPatchFunction (unitCell z) κ (mesh k) (ψ i)) (i : ι) (x : Terminal d n) :
    |ψ i ((unitCell z).position x)| ≤ κ := by
  by_cases h : (unitCell z).position x ∈ (Os i).closedSet
  · obtain ⟨s, -, hs, he⟩ := hc.isCellUnion i
    rw [he] at h
    obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨φ, -, hφ⟩ := (hψ i).smooth R (hs R hR).1 (hs R hR).2
    obtain ⟨h1, h2⟩ := hφ _ hxR
    have h3 := h2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, pow_zero, div_one, Real.norm_eq_abs] at h3
    rwa [h1]
  · rw [hc.eq_zero i _ (position_mem_closedSet z x) (.inl h), abs_zero]
    exact hκ

open scoped Classical in
theorem card_boxes_le (hc : IsPatchCover (unitCell z) N N' (mesh k) ψ Os) (x : Terminal d n) :
    (Finset.univ.filter fun i => x ∈ cutTerminals (unitCell z) n (Os i)).card ≤ N := by
  refine le_trans ?_ (hc.overlap ((unitCell z).position x))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)
  exact position_mem_of_mem_cutTerminals (by simpa using hi)

/-- A sum over the old terminals of all patches is at most `N` times the sum over the terminals. -/
theorem sum_cutTerminals_le (hc : IsPatchCover (unitCell z) N N' (mesh k) ψ Os)
    {f : Terminal d n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ i, ∑ x : cutTerminals (unitCell z) n (Os i), f x.1 ≤ N * ∑ x, f x := by
  classical
  have e : ∀ i, ∑ x : cutTerminals (unitCell z) n (Os i), f x.1 =
      ∑ x, if x ∈ cutTerminals (unitCell z) n (Os i) then f x else 0 := fun i => by
    rw [Finset.sum_coe_sort (cutTerminals (unitCell z) n (Os i)) f, Finset.sum_ite_mem,
      Finset.univ_inter]
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_boxes_le hc x) (hf x)

/-- The same for integrals over the boxes. -/
theorem sum_setIntegral_le (hc : IsPatchCover (unitCell z) N N' (mesh k) ψ Os) {h : Vec d → ℝ}
    (hi : IntegrableOn h (unitCell z).toBox.toSet)
    (h0 : ∀ᵐ x ∂volume.restrict (unitCell z).toBox.toSet, 0 ≤ h x) :
    ∑ i, ∫ x in (Os i).toSet, h x ≤ N * ∫ x in (unitCell z).toBox.toSet, h x := by
  have hsub : ∀ i, (Os i).toSet ⊆ (unitCell z).toBox.toSet := fun i =>
    toSet_subset_of_isCellUnion (hc.isCellUnion i) (hc.nondegenerate i)
  have e : ∀ i, ∫ x in (Os i).toSet, h x =
      ∫ x in (unitCell z).toBox.toSet, (Os i).toSet.indicator h x := fun i => by
    rw [setIntegral_indicator (measurableSet_boxSet _),
      Set.inter_eq_right.2 (hsub i)]
  simp only [e]
  rw [← integral_finsetSum _ fun i _ => hi.indicator (measurableSet_boxSet _),
    ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => hi.indicator (measurableSet_boxSet _))
    (hi.const_mul _) ?_
  filter_upwards [h0] with x hx
  classical
  simp only [Set.indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hx
  have h1 : (Finset.univ.filter fun i => x ∈ (Os i).toSet).card ≤ N := by
    refine le_trans ?_ (hc.overlap x)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun i hi j => ?_) (Set.toFinite _)
    have h2 : x ∈ (Os i).toSet := by simpa using hi
    exact ⟨(h2 j).1.le, (h2 j).2.le⟩
  exact_mod_cast h1

end HDHC.PatchTestsAux
