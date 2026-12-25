module

public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Int

/-!
# The set of visited cells is connected

Helpers for `WalkRange.Stmt`. A path of positive weight moves the cell index by at most two in the
maximum norm, so the diameter of the set of visited cells is at most twice its number of elements.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.W3

variable {d n : ℕ}

/-- Consecutive positions are in cells at distance at most two. -/
def Close (x : Contact d n) : List (WalkStep (Fin d → ℤ) (Contact d n)) → Prop
  | [] => True
  | s :: l => (∀ i, |s.2.1 i - x.1 i| ≤ 2) ∧ Close s.2 l

theorem close_append {x : Contact d n} {l₁ l₂ : List (WalkStep (Fin d → ℤ) (Contact d n))}
    (h₁ : Close x l₁) (h₂ : Close (WalkPath.endpoint x l₁) l₂) : Close x (l₁ ++ l₂) := by
  induction l₁ generalizing x with
  | nil => exact h₂
  | cons s l ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem close_of_pathWeight {κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    {x : Contact d n} {l : List (WalkStep (Fin d → ℤ) (Contact d n))}
    (h : (fieldWalk κ₀ A m t).pathWeight x l ≠ 0) : Close x l := by
  induction l generalizing x with
  | nil => trivial
  | cons s l ih =>
    rw [KilledWalk.pathWeight, mul_ne_zero_iff, mul_ne_zero_iff] at h
    refine ⟨fun i => ?_, ih h.2⟩
    obtain ⟨c, y⟩ := s
    have hs := h.1.2
    cases c with
    | none =>
      simp only [KilledWalk.stepWeight] at hs
      split_ifs at hs with hy
      · simp [hy]
      · exact absurd rfl hs
    | some c =>
      have hr : (globalNet A).rate c x y ≠ 0 := fun h0 => hs (by
        change (((globalNet A).rate c x y : ℝ≥0∞) / _) = 0
        rw [h0, ENNReal.coe_zero, ENNReal.zero_div])
      obtain ⟨a, b, ha, hb⟩ := exists_glue_of_rate_ne_zero hr
      have h1 := mem_latticeBox.1 (glue_fst_mem c a) i
      have h2 := mem_latticeBox.1 (glue_fst_mem c b) i
      rw [ha] at h1
      rw [hb] at h2
      change |y.1 i - x.1 i| ≤ 2
      rw [abs_le]
      omega

theorem close_of_lifetimesWeight {κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {m : Contact d n → ℝ} {q : ℕ} {x : Contact d n}
    {L : List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    (h : (fieldWalk κ₀ A m t).lifetimesWeight q x L ≠ 0) : Close x L.flatten := by
  induction q generalizing x L with
  | zero =>
    cases L with
    | nil => trivial
    | cons l L => exact absurd rfl h
  | succ q ih =>
    cases L with
    | nil => trivial
    | cons l L =>
      rw [KilledWalk.lifetimesWeight, mul_ne_zero_iff] at h
      exact close_append (close_of_pathWeight h.1) (ih h.2)

/-- The values of a coordinate along a close path leave no gap of length two. -/
theorem exists_value_between {x : Contact d n}
    {l : List (WalkStep (Fin d → ℤ) (Contact d n))} (hl : Close x l) (i : Fin d) (v : ℤ)
    (hlo : ∃ y ∈ WalkPath.positions x l, y.1 i ≤ v)
    (hhi : ∃ y ∈ WalkPath.positions x l, v < y.1 i) :
    ∃ y ∈ WalkPath.positions x l, v < y.1 i ∧ y.1 i ≤ v + 2 := by
  induction l generalizing x with
  | nil =>
    simp only [WalkPath.positions, List.map_nil, List.mem_singleton, exists_eq_left] at hlo hhi
    omega
  | cons s l ih =>
    have hpos : WalkPath.positions x (s :: l) = x :: WalkPath.positions s.2 l := rfl
    have hs : s.2 ∈ WalkPath.positions s.2 l := List.mem_cons_self
    have h2 := abs_le.1 (hl.1 i)
    rw [hpos] at hlo hhi ⊢
    by_cases h1 : (∃ y ∈ WalkPath.positions s.2 l, y.1 i ≤ v) ∧
        ∃ y ∈ WalkPath.positions s.2 l, v < y.1 i
    · obtain ⟨y, hy, h⟩ := ih hl.2 h1.1 h1.2
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    by_cases hx : v < x.1 i
    · by_cases hsv : v < s.2.1 i
      · obtain ⟨y, hy, hyv⟩ := hlo
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · exact absurd ⟨⟨y, hy, hyv⟩, s.2, hs, hsv⟩ h1
      · exact ⟨x, List.mem_cons_self, hx, by omega⟩
    · by_cases hsv : v < s.2.1 i
      · exact ⟨s.2, List.mem_cons_of_mem _ hs, hsv, by omega⟩
      · obtain ⟨y, hy, hyv⟩ := hhi
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · exact absurd ⟨⟨s.2, hs, by omega⟩, y, hy, hyv⟩ h1

/-- A set of integers without gaps of length two has diameter at most twice its size. -/
theorem sub_le_two_mul_card {S : Finset ℤ} {a b : ℤ}
    (h : ∀ v, a ≤ v → v < b → ∃ w ∈ S, v < w ∧ w ≤ v + 2) : b - a ≤ 2 * S.card := by
  set K : ℕ := ((b - a + 1) / 2).toNat with hK
  have h1 : ∀ m ∈ Finset.range K, ∃ w ∈ S, a + 2 * (m : ℤ) < w ∧ w ≤ a + 2 * m + 2 := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact h _ (by omega) (by omega)
  choose! f hf using h1
  have h2 : K ≤ S.card := by
    have := Finset.card_le_card_of_injOn f (s := Finset.range K) (t := S)
      (fun m hm => (hf m hm).1) (fun m hm m' hm' he => by
        have h3 := (hf m hm).2
        have h4 := (hf m' hm').2
        rw [he] at h3
        omega)
    simpa using this
  omega

theorem diam_visited_le {x : Contact d n} {l : List (WalkStep (Fin d → ℤ) (Contact d n))}
    (hl : Close x l) :
    Metric.diam (WalkPath.visited Prod.fst x l) ≤
      2 * ((WalkPath.visited Prod.fst x l).ncard : ℝ) := by
  classical
  set F : Finset (Fin d → ℤ) := ((WalkPath.positions x l).map Prod.fst).toFinset with hF
  have hFv : WalkPath.visited Prod.fst x l = (F : Set (Fin d → ℤ)) := by
    ext z
    simp [WalkPath.visited, hF]
  rw [hFv, Set.ncard_coe_finset]
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z hz z' hz' => ?_
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have key : ∀ z z' : Fin d → ℤ, z ∈ F → z' ∈ F → z' i - z i ≤ 2 * (F.card : ℤ) := by
    intro z z' hz hz'
    have hmem : ∀ w, w ∈ F ↔ ∃ y ∈ WalkPath.positions x l, y.1 = w := fun w => by simp [hF]
    obtain ⟨y, hy, rfl⟩ := (hmem z).1 hz
    obtain ⟨y', hy', rfl⟩ := (hmem z').1 hz'
    have h1 := sub_le_two_mul_card (S := F.image fun w => w i) (a := y.1 i) (b := y'.1 i)
      fun v hav hvb => by
        obtain ⟨w, hw, h⟩ := exists_value_between hl i v ⟨y, hy, hav⟩ ⟨y', hy', hvb⟩
        exact ⟨w.1 i, Finset.mem_image_of_mem _ ((hmem _).2 ⟨w, hw, rfl⟩), h⟩
    have h2 : (F.image fun w => w i).card ≤ F.card := Finset.card_image_le
    omega
  have h1 := key z z' hz hz'
  have h2 := key z' z hz' hz
  have h3 : |z i - z' i| ≤ 2 * (F.card : ℤ) := abs_le.2 (by omega)
  rw [Int.dist_eq]
  exact_mod_cast h3

end HDHC.W3
