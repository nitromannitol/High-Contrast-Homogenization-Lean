module

public import HDHC.Proofs.Three.InteriorProjection.Walks
public import HDHC.Proofs.Three.UnitTestSize.Starts
public import HDHC.Proofs.Walk.SplitAverage
public import HDHC.Defs.Three.Basic
public import HDHC.Defs.Three.FirstSize

/-!
# The split of the starts, and the boxes reached by the procedure of a cell

Helpers for `InteriorProjection.Stmt`. On the paths that reach the data the squared slope is bounded
by the near starts with paths that stay, by exits from an ellipsoid, and by a high power of the
range. The procedure of a cell comes near an interior only if the walk from its start reaches the
box.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8 CompactK2 CompactK10

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- A path from a near start that stays in the small ellipsoid stays in the cells of the large
one. -/
theorem mem_stays_of_not_exit {A : Mat d} {r rt τ : ℝ} (h : Frame A r rt) (hd : 1 ≤ d)
    (hτ : 1 ≤ τ) {x₀ : Vec d} {y : Contact d n} (hy : y.1 ∈ cellsIn x₀ ((4 * τ * rt) • A))
    {l : WPath d n} (hl : l ∉ exitSet ((τ * rt) • A) y) :
    l ∈ stays (cellsIn x₀ ((6 * τ * rt) • A)) y := by
  intro v hv
  have hτ0 : 0 < τ := by linarith
  have h4 : (0 : ℝ) < 4 * τ := by linarith
  have h6 : (0 : ℝ) < 6 * τ := by linarith
  have h1 : v.point ∈ ellipsoid y.point ((τ * rt) • A) := by
    by_contra hcon
    exact hl ⟨v, hv, hcon⟩
  rw [mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne hτ0] at h1
  rw [mem_cellsIn, mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne h4] at hy
  rw [mem_cellsIn, mul_smul, mem_ellipsoid_smul_iff h.det_rt_ne h6]
  have hhalf : ∀ u : Contact d n, ∀ i, |(u.point - intVec u.1) i| ≤ 1 / 2 := by
    intro u i
    have h3 := (norm_le_pi_norm (u.point - intVec u.1) i).trans
      (WalkW7.norm_point_sub_cell_le u)
    simpa [Real.norm_eq_abs] using h3
  have hsmall : ∀ w : Vec d, (∀ i, |w i| ≤ 1 / 2) → eLen ((rt • A)⁻¹ *ᵥ w) ≤ 1 / 20 :=
    fun w hw => by
      refine ((h.eLen_le _).trans (h.eLen_offset hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hw)).trans (by norm_num)
  have e1 := hsmall (intVec v.1 - v.point) fun i => by
    rw [Pi.sub_apply, abs_sub_comm]
    exact hhalf v i
  have e2 := hsmall (y.point - intVec y.1) (hhalf y)
  have t1 := eLen_add_le ((rt • A)⁻¹ *ᵥ (intVec v.1 - v.point))
    ((rt • A)⁻¹ *ᵥ (v.point - y.point))
  rw [← mulVec_add, sub_add_sub_cancel] at t1
  have t2 := eLen_add_le ((rt • A)⁻¹ *ᵥ (intVec v.1 - y.point))
    ((rt • A)⁻¹ *ᵥ (y.point - intVec y.1))
  rw [← mulVec_add, sub_add_sub_cancel] at t2
  have t3 := eLen_add_le ((rt • A)⁻¹ *ᵥ (intVec v.1 - intVec y.1))
    ((rt • A)⁻¹ *ᵥ (intVec y.1 - x₀))
  rw [← mulVec_add, sub_add_sub_cancel] at t3
  linarith

/-- The split of the squared slope on the paths that reach the data. -/
theorem split_le {A : Mat d} {r rt τ R : ℝ} (h : Frame A r rt) (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (hR : 2 ≤ R) (hop : 2 * opNorm (r • A) ≤ R) (p x₀ : Vec d) {z₀ : Fin d → ℤ}
    (hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ R / 2) (k : ℕ) (y : Contact d n) (l : WPath d n) :
    ENNReal.ofReal (vecDot p (y.point - x₀) ^ 2) *
        (visitSet (cellsIn x₀ (r • A)) y).indicator 1 l ≤
      (if y.1 ∈ cellsIn x₀ ((4 * τ * rt) • A) then
          ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p)) *
            (stays (cellsIn x₀ ((6 * τ * rt) • A)) y).indicator 1 l else 0) +
      (if y.1 ∈ cellsIn x₀ ((4 * τ * rt) • A) then
          ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p)) *
            (exitSet ((τ * rt) • A) y).indicator 1 l else 0) +
      (if y.1 ∈ Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R) then
          ENNReal.ofReal (vecNormSq p * ((d : ℝ) * R ^ 2)) *
            (exitSet ((τ * rt) • A) y).indicator 1 l else 0) +
      ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4 + k) * (R ^ k)⁻¹ * (R ^ 2)⁻¹ *
          3 ^ (2 * d)) *
        (farCellWeight z₀ y.1 * ENNReal.ofReal (rangeSize y l ^ (2 * d + 4 + k))) := by
  classical
  set j : ℕ := 2 * d + 4 + k with hj
  have hpn := vecNormSq_nonneg p
  have hR0 : 0 < R := by linarith
  by_cases hl : l ∈ visitSet (cellsIn x₀ (r • A)) y
  swap
  · rw [Set.indicator_of_notMem hl, mul_zero]
    exact zero_le
  rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
  by_cases hnear : eLen ((rt • A)⁻¹ *ᵥ (y.point - x₀)) < 2 + τ
  · refine le_trans ?_ ((le_add_right le_rfl).trans (le_add_right le_rfl))
    have h1 : y.1 ∈ cellsIn x₀ ((4 * τ * rt) • A) := h.mem_near_cells hd hτ hnear
    rw [ite_eq_left h1, ite_eq_left h1, ← mul_add]
    refine le_trans (ENNReal.ofReal_le_ofReal (h.sq_slope_near hτ p hnear)) ?_
    refine le_mul_of_one_le_right zero_le ?_
    by_cases he : l ∈ exitSet ((τ * rt) • A) y
    · rw [Set.indicator_of_mem he]
      exact le_add_left le_rfl
    · rw [Set.indicator_of_mem (mem_stays_of_not_exit h hd hτ h1 he)]
      exact le_add_right le_rfl
  have hnear' := not_lt.1 hnear
  have hslope : vecDot p (y.point - x₀) ^ 2 ≤
      vecNormSq p * ((d : ℝ) * ‖y.point - x₀‖ ^ 2) := sq_vecDot_le _ _
  by_cases hmid : ‖y.point - x₀‖ ≤ R
  · refine le_trans ?_ ((le_add_left le_rfl).trans (le_add_right le_rfl))
    have h1 : y.1 ∈ Finset.Icc (cellBoxLo x₀ R) (cellBoxHi x₀ R) := mem_cellBox hmid
    have he := h.visitSet_subset_exitSet hd (one_pos.trans_le hτ) hnear' hl
    rw [ite_eq_left h1, Set.indicator_of_mem he, Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal (hslope.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hmid 2) (Nat.cast_nonneg d)) hpn
  refine le_trans ?_ (le_add_left le_rfl)
  have hfar : R < ‖y.point - x₀‖ := not_le.1 hmid
  set D : ℝ := ‖y.point - x₀‖ with hD
  have hD0 : 0 < D := hR0.trans hfar
  obtain ⟨v, hv, z, hz, hvz⟩ := hl
  have h2 := le_rangeSize_of_near hd hv hR (fun i => (h.abs_cell_le hz i).trans (by linarith))
    hvz hfar
  have hrange : 1 ≤ (2 / D) ^ j * rangeSize y l ^ j := by
    rw [← mul_pow]
    refine one_le_pow₀ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
    linarith
  set w : ℝ := ((1 + (latticeSize (y.1 - z₀) : ℝ)) ^ (2 * d))⁻¹ with hw
  have hw0 : 0 ≤ w := inv_nonneg.2 (by positivity)
  have hwfar : (D ^ (2 + 2 * d))⁻¹ ≤ (R ^ 2)⁻¹ * (3 ^ (2 * d) * w) :=
    inv_pow_far_le hR0 hfar.le (by positivity) (one_add_latticeSize_le hR hz₀ hfar)
  have hk : (D ^ k)⁻¹ ≤ (R ^ k)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hR0.le hfar.le k)
  have hrs : 0 ≤ rangeSize y l := by
    by_contra hcon
    have := hD0.trans_le (show D ≤ 2 * rangeSize y l by linarith)
    linarith
  have hreal : vecDot p (y.point - x₀) ^ 2 ≤
      (vecNormSq p * (d : ℝ) * 2 ^ j * (R ^ k)⁻¹ * (R ^ 2)⁻¹ * 3 ^ (2 * d)) *
        (w * rangeSize y l ^ j) := by
    have h1 : D ^ 2 * (2 / D) ^ j = 2 ^ j * ((D ^ (2 + 2 * d))⁻¹ * (D ^ k)⁻¹) := by
      have h3 : D ^ j = D ^ 2 * D ^ (2 + 2 * d) * D ^ k := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [div_pow, h3]
      field_simp
    have h4 : vecDot p (y.point - x₀) ^ 2 ≤
        vecNormSq p * ((d : ℝ) * D ^ 2) * ((2 / D) ^ j * rangeSize y l ^ j) :=
      hslope.trans (le_mul_of_one_le_right (by positivity) hrange)
    have h5 : vecNormSq p * ((d : ℝ) * D ^ 2) * ((2 / D) ^ j * rangeSize y l ^ j) =
        vecNormSq p * (d : ℝ) * 2 ^ j * ((D ^ (2 + 2 * d))⁻¹ * (D ^ k)⁻¹) *
          rangeSize y l ^ j := by
      linear_combination (vecNormSq p * (d : ℝ) * rangeSize y l ^ j) * h1
    have h6 : (D ^ (2 + 2 * d))⁻¹ * (D ^ k)⁻¹ ≤ (R ^ 2)⁻¹ * (3 ^ (2 * d) * w) * (R ^ k)⁻¹ :=
      mul_le_mul hwfar hk (by positivity) (by positivity)
    refine (h4.trans_eq h5).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by positivity))
      (pow_nonneg hrs j)).trans_eq ?_
    ring
  have e1 : farCellWeight z₀ y.1 = ENNReal.ofReal w := rfl
  rw [e1, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The exit of the recorded walk has the law of the walk: the box of the grid is reached by the
procedure of the cell `z` only through the walks from the points of `P_z`. -/
theorem near_interior_le {E : WalkEnv d n S} {s : WalkConst} {t : ℝ} {z : Fin d → ℤ}
    {D : Finset (Fin d → ℤ)} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {start : Record Ξ (fun _ : Fin d → ℤ => S) → Option (Unit × Contact d n)}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)}
    (hS : StartRecords E t (max s.k 1) z D ν P start path) {X : Sample d S}
    (hX : (E.walk t X).IsAdmissible) (l : ℕ) (a j : Fin d → ℤ) :
    ν {ξ | ∃ i ∈ gridInterior l a j, ∃ i' ∈ (P.record ξ X).queried, latticeNear d 2 i i'} ≤
      ∑ q : FacePlace d n, ENNReal.ofReal (E.mass X (z, q)) /
          (∑ q' : FacePlace d n, ENNReal.ofReal (E.mass X (z, q'))) *
        (E.walk t X).prob (z, q) {path | ∃ c ∈ WalkPath.visited Prod.fst (z, q) path,
          c ∈ latticeNbhd (s.k + 2) (Set.Icc (fun i => l * j i + a i)
            fun i => l * j i + a i + l - 1)} := by
  classical
  set B : Set (Fin d → ℤ) := latticeNbhd (s.k + 2) (Set.Icc (fun i => l * j i + a i)
    fun i => l * j i + a i + l - 1) with hB
  set V : Contact d n → Set (WPath d n) := fun x =>
    {path | ∃ c ∈ WalkPath.visited Prod.fst x path, c ∈ B} with hV
  set M : ℝ≥0∞ := ∑ q' : FacePlace d n, ENNReal.ofReal (E.mass X (z, q')) with hM
  set L : FacePlace d n → Set (List (WPath d n)) := fun q =>
    {L | L.flatten ∈ V (z, q)} with hL
  -- the event is covered by the starts and the recorded paths that reach the box
  have h1 : ∀ᵐ ξ ∂ν, (∃ i ∈ gridInterior l a j, ∃ i' ∈ (P.record ξ X).queried,
        latticeNear d 2 i i') →
      ξ ∈ ⋃ q, ⋃ Ls ∈ L q, {ξ | start (P.record ξ X) = some ((), (z, q)) ∧
        path (P.record ξ X) = Ls} := by
    filter_upwards [hS.queried X hX] with ξ hξ
    rintro ⟨i, hi, i', hi', hn⟩
    obtain ⟨-, x, hxz, hstart, hq⟩ := hξ
    obtain ⟨x1, q⟩ := x
    change x1 = z at hxz
    subst hxz
    refine Set.mem_iUnion.2 ⟨q, Set.mem_iUnion₂.2 ⟨path (P.record ξ X), ?_, hstart, rfl⟩⟩
    have h2 : ∃ v ∈ WalkPath.positions (x1, q) (path (P.record ξ X)).flatten,
        i' ∈ latticeBox (max s.k 1) v.1 := by
      rw [hq] at hi'
      rcases hi' with hi' | hi'
      · exact ⟨(x1, q), self_mem_positions _ _, hi'⟩
      · obtain ⟨v, hv, hi'⟩ := Set.mem_iUnion₂.1 hi'
        exact ⟨v, hv.1, hi'⟩
    obtain ⟨v, hv, hiv⟩ := h2
    refine ⟨v.1, ⟨v, hv, rfl⟩, ?_⟩
    refine ⟨i, ⟨fun q => (hi q).1, fun q => ?_⟩, ?_⟩
    · have := (hi q).2
      change i q ≤ l * j q + a q + l - 1
      omega
    · intro c
      have h4 := abs_lt.1 (hn c)
      have h5 := abs_le.1 (W8.mem_latticeBox.1 hiv c)
      rw [abs_le]
      have h7 : ((max s.k 1 : ℕ) : ℤ) ≤ (s.k : ℤ) + 1 := by
        push_cast
        omega
      push_cast
      omega
  refine (measure_mono_ae (μ := ν) (h1.mono fun ξ hξ h => hξ h)).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (measure_biUnion_le ν (Set.to_countable (L q)) _).trans ?_
  have h2 : ∀ Ls : L q, ν {ξ | start (P.record ξ X) = some ((), (z, q)) ∧
        path (P.record ξ X) = Ls.1} =
      (ENNReal.ofReal (E.mass X (z, q)) / M) *
        ∑' l' : {l' : List (WPath d n) //
            WalkPath.exitCutTrips {v | v.1 ∈ D} (z, q) l' = Ls.1},
          (Pi.single 1 1 : ℕ → ℝ≥0∞) l'.1.length *
            (E.walk t X).lifetimesWeight l'.1.length (z, q) l'.1 := fun Ls => by
    rw [hS.law X hX (z, q) Ls.1]
    simp only [ite_true]
    rfl
  rw [tsum_congr h2, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  set w : List (WPath d n) → ℝ≥0∞ := fun l' =>
    (Pi.single 1 1 : ℕ → ℝ≥0∞) l'.length * (E.walk t X).lifetimesWeight l'.length (z, q) l'
    with hw
  set cut := WalkPath.exitCutTrips {v : Contact d n | v.1 ∈ D} (z, q) with hcut
  have h3 : ∑' Ls : L q, ∑' l' : {l' // cut l' = Ls.1}, w l'.1 ≤
      ∑' l' : {l' // cut l' ∈ L q}, w l'.1 := by
    refine le_of_eq ?_
    rw [← ENNReal.tsum_sigma' (fun c : Σ Ls : L q, {l' // cut l' = Ls.1} => w c.2.1)]
    exact (Equiv.sigmaSubtypeFiberEquivSubtype cut (p := fun l' => cut l' ∈ L q)
      (q := fun Ls => Ls ∈ L q) fun _ => Iff.rfl).tsum_eq fun l' => w l'.1
  refine h3.trans ?_
  -- only one lifetime
  have h4 : ∀ l' : List (WPath d n), cut l' ∈ L q → w l' ≠ 0 →
      ∃ path, l' = [path] ∧ path ∈ V (z, q) := by
    intro l' hl' hw'
    have h5 : l'.length = 1 := by
      by_contra h5
      exact hw' (by simp only [hw, Pi.single_eq_of_ne h5, zero_mul])
    obtain ⟨path, rfl⟩ := List.length_eq_one_iff.1 h5
    refine ⟨path, rfl, ?_⟩
    have hcutpos : ∀ (x : Contact d n) (ps : WPath d n),
        ∀ v ∈ WalkPath.positions x (WalkPath.exitCut {v : Contact d n | v.1 ∈ D} x ps),
          v ∈ WalkPath.positions x ps := by
      intro x ps
      induction ps generalizing x with
      | nil => intro v hv; simpa [WalkPath.exitCut] using hv
      | cons st ps ih =>
        intro v hv
        rw [WalkPath.exitCut] at hv
        split_ifs at hv
        · simp only [WalkPath.positions, List.map_cons, List.mem_cons] at hv ⊢
          rcases hv with hv | hv
          · exact Or.inl hv
          · have := ih st.2 v (by simpa [WalkPath.positions] using hv)
            simp only [WalkPath.positions, List.mem_cons] at this
            exact Or.inr this
        · simp only [WalkPath.positions, List.map_nil, List.mem_singleton] at hv
          rw [hv]
          exact self_mem_positions _ _
    obtain ⟨c, ⟨v, hv, hvc⟩, hcB⟩ := hl'
    refine ⟨c, ⟨v, ?_, hvc⟩, hcB⟩
    rw [hcut, WalkPath.exitCutTrips] at hv
    split_ifs at hv
    · rw [WalkPath.exitCutTrips] at hv
      simpa using hv
    · exact hcutpos _ _ _ (by simpa using hv)
  calc ∑' l' : {l' // cut l' ∈ L q}, w l'.1
      = ∑' l', {l' | cut l' ∈ L q}.indicator w l' := tsum_subtype {l' | cut l' ∈ L q} w
    _ ≤ ∑' path : WPath d n, (V (z, q)).indicator
          (fun path => (E.walk t X).pathWeight (z, q) path) path := by
        have h6 : ∀ l', {l' | cut l' ∈ L q}.indicator w l' ≠ 0 →
            l' ∈ Set.range (fun path : WPath d n => [path]) := by
          intro l' hl'
          have h7 := Set.indicator_apply_ne_zero.1 hl'
          obtain ⟨path, h8, -⟩ := h4 l' h7.1 h7.2
          exact ⟨path, h8.symm⟩
        rw [← Function.Injective.tsum_eq (g := fun path : WPath d n => [path])
          (fun _ _ h => (List.cons.inj h).1) h6]
        refine ENNReal.tsum_le_tsum fun path => ?_
        by_cases h7 : [path] ∈ {l' | cut l' ∈ L q}
        swap
        · rw [Set.indicator_of_notMem h7]
          exact zero_le
        rw [Set.indicator_of_mem h7]
        by_cases h8 : w [path] = 0
        · rw [h8]
          exact zero_le
        obtain ⟨path', h9, h10⟩ := h4 [path] h7 h8
        have h11 : path = path' := (List.cons.inj h9).1
        rw [Set.indicator_of_mem (h11 ▸ h10)]
        refine le_of_eq ?_
        simp [hw, KilledWalk.lifetimesWeight]
    _ = (E.walk t X).prob (z, q) (V (z, q)) := by
        refine tsum_congr fun path => ?_
        change _ = _ * (if path ∈ V (z, q) then 1 else 0)
        by_cases h : path ∈ V (z, q)
        · rw [Set.indicator_of_mem h, ite_eq_left h, mul_one]
        · rw [Set.indicator_of_notMem h, ite_eq_right h, mul_zero]

/-- The sum of the preceding bounds over the cells is at most `hitMass`. -/
theorem sum_near_interior_le {E : WalkEnv d n S} {t : ℝ} (hd : 1 ≤ d) {X : Sample d S}
    (hm : ∀ y, contactArea d n ≤ E.mass X y) (N : Finset (Fin d → ℤ)) (B : Set (Fin d → ℤ)) :
    ∑ z ∈ N, ∑ q : FacePlace d n, ENNReal.ofReal (E.mass X (z, q)) /
          (∑ q' : FacePlace d n, ENNReal.ofReal (E.mass X (z, q'))) *
        (E.walk t X).prob (z, q) {path | ∃ c ∈ WalkPath.visited Prod.fst (z, q) path, c ∈ B} ≤
      E.hitMass t B X := by
  have h1 : ∀ z, (1 : ℝ≥0∞) ≤ ∑ q' : FacePlace d n, ENNReal.ofReal (E.mass X (z, q')) := by
    intro z
    refine le_trans ?_ (Finset.sum_le_sum fun q' _ => ENNReal.ofReal_le_ofReal (hm (z, q')))
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by
        unfold contactArea mesh
        positivity, WalkW7.sum_contactArea_facePlace]
    exact ENNReal.one_le_ofReal.2 (by exact_mod_cast hd)
  refine le_trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun q _ =>
    mul_le_mul' (show ENNReal.ofReal (E.mass X (z, q)) /
        (∑ q' : FacePlace d n, ENNReal.ofReal (E.mass X (z, q'))) ≤
          ENNReal.ofReal (E.mass X (z, q)) from
      (ENNReal.div_le_div_left (h1 z) _).trans_eq (div_one _)) le_rfl) ?_
  rw [WalkEnv.hitMass, ENNReal.tsum_prod']
  refine le_trans (Finset.sum_le_sum fun z _ => le_of_eq ?_) (ENNReal.sum_le_tsum N)
  rw [tsum_fintype]

end HDHC.H7
