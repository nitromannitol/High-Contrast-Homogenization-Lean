module

public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Bridge.Response

/-!
# A box cut into a grid of cubes

Helper file of `HDHC.BoxPoincare.proof_of`: a box whose sides are multiples of `r` is, up to null
sets, the disjoint union of the cubes of side `r` of its grid, and each of its faces is the union of
the faces of the cubes along that face. The `3^d` thirds of a cube are the special case of a `3 ×
... × 3` grid.
-/

public section

open MeasureTheory Set

namespace HDHC

namespace BoxPoincare

variable {d : ℕ}

/-- The box with the corner `c` and the sides `n i * r`. -/
@[expose] def gridBox (c : Vec d) (r : ℝ) (n : Fin d → ℕ) : Box d := ⟨c, fun i => c i + n i * r⟩

/-- The cube of the grid with the multi-index `j`. -/
@[expose] noncomputable def gridCube (c : Vec d) (r : ℝ) (j : Fin d → ℕ) : Cube d :=
  ⟨fun i => c i + r * (j i + 1 / 2), r⟩

/-- The multi-indices of the grid. -/
@[expose] def gridIdx (n : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i => Finset.range (n i)

/-- The multi-indices of the cubes along the face `(i, s)`; `s` is true for the upper face. -/
@[expose] def slabIdx (n : Fin d → ℕ) (i : Fin d) (s : Bool) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun k => if k = i then {if s then n i - 1 else 0} else Finset.range (n k)

/-- The face `(i, s)` of a box, as a measure; `s` is true for the upper face. -/
@[expose] noncomputable def boxFace (B : Box d) (i : Fin d) (s : Bool) : Measure (Vec d) :=
  B.faceMeasure i (if s then B.hi i else B.lo i)

theorem surface_eq_sum_boxFace (B : Box d) : B.surface = ∑ i, ∑ s : Bool, boxFace B i s := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [boxFace]

theorem boxFace_le_surface (B : Box d) (i : Fin d) (s : Bool) : boxFace B i s ≤ B.surface := by
  rw [surface_eq_sum_boxFace]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ s : Bool, boxFace B i s)
    (fun _ _ => Measure.zero_le _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun s => boxFace B i s) (fun _ _ => Measure.zero_le _)
    (Finset.mem_univ s)

instance isFiniteMeasure_boxFace (B : Box d) (i : Fin d) (s : Bool) :
    IsFiniteMeasure (boxFace B i s) := B.isFiniteMeasure_faceMeasure _ _

/-- The area of a face of a cube. -/
theorem boxFace_real_univ (Q : Cube d) (hQ : 0 ≤ Q.side) (i : Fin d) (s : Bool) :
    (boxFace Q.toBox i s).real Set.univ = Q.side ^ (d - 1) := by
  have h : ∀ k : Fin d, Q.toBox.hi k - Q.toBox.lo k = Q.side := fun k => by
    simp only [Cube.toBox]; ring
  rw [measureReal_def, boxFace, Box.faceMeasure_univ]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_subtype_eq]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hQ]

theorem gridCube_side (c : Vec d) (r : ℝ) (j : Fin d → ℕ) : (gridCube c r j).side = r := rfl

theorem gridCube_lo (c : Vec d) (r : ℝ) (j : Fin d → ℕ) (i : Fin d) :
    (gridCube c r j).toBox.lo i = c i + r * j i := by
  simp only [gridCube, Cube.toBox]; ring

theorem gridCube_hi (c : Vec d) (r : ℝ) (j : Fin d → ℕ) (i : Fin d) :
    (gridCube c r j).toBox.hi i = c i + r * (j i + 1) := by
  simp only [gridCube, Cube.toBox]; ring

theorem mem_gridIdx {n j : Fin d → ℕ} : j ∈ gridIdx n ↔ ∀ i, j i < n i := by
  simp [gridIdx]

theorem slabIdx_subset {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) (i : Fin d) (s : Bool) :
    slabIdx n i s ⊆ gridIdx n := by
  intro j hj
  rw [slabIdx, Fintype.mem_piFinset] at hj
  refine mem_gridIdx.2 fun k => ?_
  have h := hj k
  by_cases hk : k = i
  · rw [ite_eq_left hk, Finset.mem_singleton] at h
    have := hn i
    subst hk
    split_ifs at h <;> omega
  · rw [ite_eq_right hk] at h
    exact Finset.mem_range.1 h

theorem gridCube_subset {c : Vec d} {r : ℝ} (hr : 0 < r) {n j : Fin d → ℕ} (hj : j ∈ gridIdx n) :
    (gridCube c r j).toSet ⊆ (gridBox c r n).toSet := by
  intro x hx i
  rw [← Cube.toBox_toSet] at hx
  have h1 := hx i
  rw [gridCube_lo, gridCube_hi] at h1
  have h2 : (j i : ℝ) + 1 ≤ n i := by exact_mod_cast mem_gridIdx.1 hj i
  have h3 : 0 ≤ r * j i := mul_nonneg hr.le (Nat.cast_nonneg _)
  have h4 : r * ((j i : ℝ) + 1) ≤ (n i : ℝ) * r := by
    rw [mul_comm (n i : ℝ)]; exact mul_le_mul_of_nonneg_left h2 hr.le
  simp only [gridBox]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- Intervals of the grid with different indices are disjoint. -/
private theorem index_eq_of_mem {c r x : ℝ} (hr : 0 < r) {a b : ℕ}
    (ha : x ∈ Ioo (c + r * a) (c + r * (a + 1))) (hb : x ∈ Ioo (c + r * b) (c + r * (b + 1))) :
    a = b := by
  have key : ∀ a b : ℕ, c + r * a < x → x < c + r * (b + 1) → a ≤ b := by
    intro a b h1 h2
    have h3 : r * a < r * (b + 1) := by linarith
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_left h3 hr.le
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  exact le_antisymm (key a b ha.1 hb.2) (key b a hb.1 ha.2)

/-- A set that contains disjoint sets of the same total measure is their union up to a null set. -/
private theorem restrict_eq_sum_restrict {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (t : Finset ι) {S : Set α} {A : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hd : (t : Set ι).PairwiseDisjoint A) (hsub : ∀ i ∈ t, A i ⊆ S)
    (hm : ∑ i ∈ t, μ (A i) = μ S) (hS : μ S ≠ ⊤) :
    μ.restrict S = ∑ i ∈ t, μ.restrict (A i) := by
  have hU : MeasurableSet (⋃ i ∈ t, A i) := t.measurableSet_biUnion fun i _ => hA i
  have h1 : (⋃ i ∈ t, A i) =ᵐ[μ] S := by
    refine ae_eq_of_subset_of_measure_ge (iUnion₂_subset hsub) ?_ hU.nullMeasurableSet hS
    rw [measure_biUnion_finset hd fun i _ => hA i, hm]
  rw [← Measure.restrict_congr_set h1, Measure.restrict_biUnion_finset hd hA,
    Measure.sum_coe_finset t fun i => μ.restrict (A i)]

/-- The grid cubes partition the box. -/
theorem restrict_gridBox {c : Vec d} {r : ℝ} (hr : 0 < r) (n : Fin d → ℕ) :
    volume.restrict (gridBox c r n).toSet =
      ∑ j ∈ gridIdx n, volume.restrict (gridCube c r j).toSet := by
  refine restrict_eq_sum_restrict _ (fun j => ?_) (fun j _ j' _ hne => ?_)
    (fun j hj => gridCube_subset hr hj) ?_ (gridBox c r n).volume_ne_top
  · exact (gridCube c r j).toBox.measurableSet_toSet
  · refine Set.disjoint_left.2 fun x hx hx' => hne (funext fun i => ?_)
    have h1 := hx i
    have h2 := hx' i
    change (gridCube c r j).toBox.lo i < x i ∧ x i < (gridCube c r j).toBox.hi i at h1
    change (gridCube c r j').toBox.lo i < x i ∧ x i < (gridCube c r j').toBox.hi i at h2
    rw [gridCube_lo, gridCube_hi] at h1 h2
    exact index_eq_of_mem hr h1 h2
  · have h1 : ∀ j ∈ gridIdx n, volume (gridCube c r j).toSet = ∏ _i : Fin d, ENNReal.ofReal r := by
      intro j _
      rw [(gridCube c r j).volume_toSet, gridCube_side, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 : volume (gridBox c r n).toSet = ∏ i : Fin d, ENNReal.ofReal (n i * r) := by
      rw [Box.toSet_eq_pi, Real.volume_pi_Ioo]
      simp [gridBox]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, h2, nsmul_eq_mul, gridIdx,
      Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.card_range, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem map_finsetSum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (t : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ t, μ i).map f = ∑ i ∈ t, (μ i).map f := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

/-- The faces of the grid cubes along a face of the box partition that face. -/
theorem boxFace_gridBox {c : Vec d} {r : ℝ} (hr : 0 < r) {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    (i : Fin d) (s : Bool) :
    boxFace (gridBox c r n) i s =
      ∑ j ∈ slabIdx n i s, boxFace (gridCube c r j).toBox i s := by
  set t : ℝ := if s then c i + n i * r else c i with ht
  have hji : ∀ j ∈ slabIdx n i s, j i = if s then n i - 1 else 0 := by
    intro j hj
    have h := (Fintype.mem_piFinset.1 hj) i
    rwa [ite_eq_left rfl, Finset.mem_singleton] at h
  have h0 : boxFace (gridBox c r n) i s = (gridBox c r n).faceMeasure i t := rfl
  have h1 : ∀ j ∈ slabIdx n i s,
      boxFace (gridCube c r j).toBox i s = (gridCube c r j).toBox.faceMeasure i t := by
    intro j hj
    have h := hji j hj
    unfold boxFace
    congr 1
    rw [gridCube_lo, gridCube_hi, h, ht]
    cases s
    · simp
    · have := hn i
      simp only [ite_true]
      rw [Nat.cast_sub this]
      push_cast
      ring
  rw [h0, Finset.sum_congr rfl h1]
  unfold Box.faceMeasure
  rw [← map_finsetSum_measure (measurable_facePoint i t)]
  congr 1
  refine restrict_eq_sum_restrict _ (fun j => ?_) (fun j hj j' hj' hne => ?_)
    (fun j hj => ?_) ?_ ?_
  · exact (gridCube c r j).toBox.measurableSet_faceBase i
  · refine Set.disjoint_left.2 fun y hy hy' => hne (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk; rw [hji j hj, hji j' hj']
    · have h1 : y ⟨k, hk⟩ ∈ Ioo ((gridCube c r j).toBox.lo k) ((gridCube c r j).toBox.hi k) :=
        hy ⟨k, hk⟩ trivial
      have h2 : y ⟨k, hk⟩ ∈ Ioo ((gridCube c r j').toBox.lo k) ((gridCube c r j').toBox.hi k) :=
        hy' ⟨k, hk⟩ trivial
      rw [gridCube_lo, gridCube_hi] at h1 h2
      exact index_eq_of_mem hr h1 h2
  · intro y hy k _
    have h : y k ∈ Ioo ((gridCube c r j).toBox.lo k.1) ((gridCube c r j).toBox.hi k.1) :=
      hy k trivial
    rw [gridCube_lo, gridCube_hi] at h
    have h2 : ((j k.1 : ℕ) : ℝ) + 1 ≤ n k.1 := by
      exact_mod_cast mem_gridIdx.1 (slabIdx_subset hn i s hj) k.1
    have h3 : 0 ≤ r * j k.1 := mul_nonneg hr.le (Nat.cast_nonneg _)
    have h4 : r * ((j k.1 : ℝ) + 1) ≤ (n k.1 : ℝ) * r := by
      rw [mul_comm (n k.1 : ℝ)]; exact mul_le_mul_of_nonneg_left h2 hr.le
    change c k.1 < y k ∧ y k < c k.1 + n k.1 * r
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h1 : ∀ j ∈ slabIdx n i s, volume ((gridCube c r j).toBox.faceBase i) =
        ∏ _k : {k : Fin d // k ≠ i}, ENNReal.ofReal r := by
      intro j _
      rw [Box.faceBase, Real.volume_pi_Ioo]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [gridCube_lo, gridCube_hi]
      congr 1; ring
    have h2 : volume ((gridBox c r n).faceBase i) =
        ∏ k : {k : Fin d // k ≠ i}, ENNReal.ofReal (n k.1 * r) := by
      rw [Box.faceBase, Real.volume_pi_Ioo]
      simp [gridBox]
    have h3 : (slabIdx n i s).card = ∏ k : {k : Fin d // k ≠ i}, n k.1 := by
      rw [slabIdx, Fintype.card_piFinset,
        ← Finset.prod_erase (a := i) Finset.univ (by simp),
        ← Finset.prod_subtype (Finset.univ.erase i) (p := fun k => k ≠ i) (by simp) n]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk), Finset.card_range]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, h2, nsmul_eq_mul, h3, Nat.cast_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · rw [Box.faceBase, Real.volume_pi_Ioo]
    exact (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top).ne

/-! ## Integrals over the pieces -/

theorem setIntegral_gridBox {c : Vec d} {r : ℝ} (hr : 0 < r) (n : Fin d → ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (gridBox c r n).toSet) :
    ∫ x in (gridBox c r n).toSet, f x =
      ∑ j ∈ gridIdx n, ∫ x in (gridCube c r j).toSet, f x := by
  rw [restrict_gridBox hr n, integral_finsetSum_measure]
  exact fun j hj => hf.mono_set (gridCube_subset hr hj)

theorem integral_boxFace_gridBox {c : Vec d} {r : ℝ} (hr : 0 < r) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) (i : Fin d) (s : Bool) {f : Vec d → ℝ}
    (hf : Integrable f (boxFace (gridBox c r n) i s)) :
    ∫ x, f x ∂boxFace (gridBox c r n) i s =
      ∑ j ∈ slabIdx n i s, ∫ x, f x ∂boxFace (gridCube c r j).toBox i s := by
  rw [boxFace_gridBox hr hn i s] at hf ⊢
  exact integral_finsetSum_measure (integrable_finsetSum_measure.1 hf)

theorem boxFace_gridCube_le {c : Vec d} {r : ℝ} (hr : 0 < r) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {i : Fin d} {s : Bool} {j : Fin d → ℕ} (hj : j ∈ slabIdx n i s) :
    boxFace (gridCube c r j).toBox i s ≤ boxFace (gridBox c r n) i s := by
  rw [boxFace_gridBox hr hn i s]
  exact Finset.single_le_sum (f := fun j => boxFace (gridCube c r j).toBox i s)
    (fun _ _ => Measure.zero_le _) hj

/-! ## The thirds of a cube -/

/-- The third `e` of the cube `Q` as a cube of the grid of side `side / 3` of `Q`. -/
theorem third_eq_gridCube (Q : Cube d) (e : Fin d → Fin 3) :
    Q.third e = gridCube Q.toBox.lo (Q.side / 3) fun i => (e i : ℕ) := by
  ext i
  · simp only [Cube.third, gridCube, Cube.toBox]; ring
  · rfl

theorem gridBox_three (Q : Cube d) : gridBox Q.toBox.lo (Q.side / 3) (fun _ => 3) = Q.toBox := by
  ext i
  · rfl
  · simp only [gridBox, Cube.toBox]; push_cast; ring

theorem sum_gridIdx_three {M : Type*} [AddCommMonoid M] (f : (Fin d → ℕ) → M) :
    ∑ j ∈ gridIdx (d := d) (fun _ => 3), f j = ∑ e : Fin d → Fin 3, f fun i => (e i : ℕ) := by
  symm
  refine Finset.sum_bij (fun e _ i => (e i : ℕ)) (fun e _ => mem_gridIdx.2 fun i => (e i).2)
    (fun e _ e' _ h => funext fun i => Fin.ext (congrFun h i)) (fun j hj => ?_) fun _ _ => rfl
  exact ⟨fun i => ⟨j i, mem_gridIdx.1 hj i⟩, Finset.mem_univ _, rfl⟩

/-- The thirds of a cube along its face `(i, s)`. -/
@[expose] def faceThirds (i : Fin d) (s : Bool) : Finset (Fin d → Fin 3) :=
  Finset.univ.filter fun e => e i = if s then 2 else 0

theorem sum_slabIdx_three {M : Type*} [AddCommMonoid M] (i : Fin d) (s : Bool)
    (f : (Fin d → ℕ) → M) :
    ∑ j ∈ slabIdx (d := d) (fun _ => 3) i s, f j =
      ∑ e ∈ faceThirds i s, f fun i => (e i : ℕ) := by
  symm
  have hmem : ∀ j ∈ slabIdx (d := d) (fun _ => 3) i s, ∀ k, j k < 3 := fun j hj k =>
    mem_gridIdx.1 (slabIdx_subset (fun _ => by norm_num) i s hj) k
  have hval : ∀ e : Fin d → Fin 3, e ∈ faceThirds i s ↔ (e i : ℕ) = if s then 3 - 1 else 0 := by
    intro e
    simp only [faceThirds, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    cases s <;> simp
  refine Finset.sum_bij (fun e _ i => (e i : ℕ)) (fun e he => ?_)
    (fun e _ e' _ h => funext fun i => Fin.ext (congrFun h i)) (fun j hj => ?_) fun _ _ => rfl
  · refine Fintype.mem_piFinset.2 fun k => ?_
    by_cases hk : k = i
    · subst hk; rw [ite_eq_left rfl, Finset.mem_singleton]; exact (hval e).1 he
    · rw [ite_eq_right hk]; exact Finset.mem_range.2 (e k).2
  · refine ⟨fun k => ⟨j k, hmem j hj k⟩, (hval _).2 ?_, rfl⟩
    have h := (Fintype.mem_piFinset.1 hj) i
    rwa [ite_eq_left rfl, Finset.mem_singleton] at h

theorem setIntegral_thirds {Q : Cube d} (hQ : 0 < Q.side) {f : Vec d → ℝ}
    (hf : IntegrableOn f Q.toSet) :
    ∫ x in Q.toSet, f x = ∑ e : Fin d → Fin 3, ∫ x in (Q.third e).toSet, f x := by
  have h3 : 0 < Q.side / 3 := by positivity
  have h := setIntegral_gridBox (c := Q.toBox.lo) h3 (fun _ => 3) (f := f)
    (by rw [gridBox_three]; exact hf)
  rw [gridBox_three] at h
  rw [← Cube.toBox_toSet, h, sum_gridIdx_three]
  exact Finset.sum_congr rfl fun e _ => by rw [third_eq_gridCube]

theorem third_subset {Q : Cube d} (hQ : 0 < Q.side) (e : Fin d → Fin 3) :
    (Q.third e).toSet ⊆ Q.toSet := by
  have h3 : 0 < Q.side / 3 := by positivity
  have h := gridCube_subset (c := Q.toBox.lo) h3 (n := fun _ => 3)
    (j := fun i => (e i : ℕ)) (mem_gridIdx.2 fun i => (e i).2)
  rwa [gridBox_three, ← third_eq_gridCube] at h

theorem integral_boxFace_thirds {Q : Cube d} (hQ : 0 < Q.side) (i : Fin d) (s : Bool)
    {f : Vec d → ℝ} (hf : Integrable f (boxFace Q.toBox i s)) :
    ∫ x, f x ∂boxFace Q.toBox i s =
      ∑ e ∈ faceThirds i s, ∫ x, f x ∂boxFace (Q.third e).toBox i s := by
  have h3 : 0 < Q.side / 3 := by positivity
  have h := integral_boxFace_gridBox (c := Q.toBox.lo) h3 (n := fun _ => 3)
    (fun _ => by norm_num) i s (f := f) (by rw [gridBox_three]; exact hf)
  rw [gridBox_three] at h
  rw [h, sum_slabIdx_three]
  exact Finset.sum_congr rfl fun e _ => by rw [third_eq_gridCube]

theorem boxFace_third_le {Q : Cube d} (hQ : 0 < Q.side) {i : Fin d} {s : Bool}
    {e : Fin d → Fin 3} (he : e ∈ faceThirds i s) :
    boxFace (Q.third e).toBox i s ≤ boxFace Q.toBox i s := by
  have h3 : 0 < Q.side / 3 := by positivity
  have hj : (fun i => (e i : ℕ)) ∈ slabIdx (d := d) (fun _ => 3) i s := by
    refine Fintype.mem_piFinset.2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      have h : e k = if s then 2 else 0 := by simpa [faceThirds] using he
      rw [ite_eq_left rfl, Finset.mem_singleton, h]
      cases s <;> simp
    · rw [ite_eq_right hk]; exact Finset.mem_range.2 (e k).2
  have h := boxFace_gridCube_le (c := Q.toBox.lo) h3 (n := fun _ => 3) (fun _ => by norm_num) hj
  rwa [gridBox_three, ← third_eq_gridCube] at h

end BoxPoincare

end HDHC
