module

public import HDHC.Proofs.ThreeStart.AdjointFar
public import HDHC.Proofs.Walk.Closing

/-!
# Decay of one solution and of one adjoint solution

One network field with a speed mass and one sample: if the data live on finitely many cells and the
weights grow at most linearly, then the energy and the mass on a cell of the adjoint solution and of
the resolvent decay faster than every power of the distance of the cell. The adjoint solution is
estimated by T3.12(a), the resolvent by the moments of the range of the walk and the bound of the
energy of a cell by masses.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtE

namespace FieldDecay

variable {d n : ℕ}

/-- A power bound at all distant cells gives one at all cells. -/
theorem exists_bound_of_far {f : (Fin d → ℤ) → ℝ} {j R : ℕ} {M : ℝ}
    (h : ∀ z, R ≤ latticeSize z → f z ≤ M / (1 + (latticeSize z : ℝ)) ^ j) :
    ∃ M', ∀ z, f z ≤ M' / (1 + (latticeSize z : ℝ)) ^ j := by
  refine ⟨max M 0 + ∑ z ∈ latticeBox R (0 : Fin d → ℤ), |f z| * (1 + (latticeSize z : ℝ)) ^ j,
    fun z => ?_⟩
  have hpos : (0 : ℝ) < (1 + (latticeSize z : ℝ)) ^ j := by positivity
  have hsum : 0 ≤ ∑ z ∈ latticeBox R (0 : Fin d → ℤ), |f z| * (1 + (latticeSize z : ℝ)) ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt R (latticeSize z) with hz | hz
  · have h1 := (le_div_iff₀ hpos).1 (h z hz)
    linarith only [h1, hsum, le_max_left M 0]
  · have hzS : z ∈ latticeBox R (0 : Fin d → ℤ) := by
      rw [W3.mem_latticeBox]
      intro i
      have hi : (z i).natAbs ≤ latticeSize z :=
        Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    have h1 := Finset.single_le_sum
      (f := fun z => |f z| * (1 + (latticeSize z : ℝ)) ^ j) (fun _ _ => by positivity) hzS
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (f z)) hpos.le
    linarith only [h1, h2, le_max_right M 0]

/-- The energy of the adjoint solution of data on finitely many cells is finite. -/
theorem adjointEnergy_ne_top (hd : 1 ≤ d) {U c κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (ht : 0 < t) (hA : IsNetworkField U c κ₀ A H)
    (hm : ∀ x, contactArea d n ≤ m x) {a c' : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ B, a z = 0 ∧ c' z = 0) :
    (Observation.flux a c').adjointEnergy κ₀ U t A m ≠ ⊤ := by
  have hW : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible :=
    W3.isAdmissible_fieldWalk hd hA.transpose ht hm
  have ho : (Observation.flux a c').SupportedIn (B : Set (Fin d → ℤ)) := fun z hz =>
    hac z (by simpa using hz)
  have hg : ((Observation.flux a c').source U A m).support.Finite := by
    refine (B.finite_toSet.biUnion fun z _ => Set.finite_range (glue (n := n) z)).subset
      fun x hx => ?_
    obtain ⟨z, hz, b, hb⟩ := T4.exists_cell_of_source_ne_zero ho hx
    exact Set.mem_biUnion (x := z) hz ⟨b, hb⟩
  have h := AdjointSolution.proof (Fin d → ℤ) (Contact d n) _ hW _ hg
  dsimp only at h
  obtain ⟨_, _, _, hmass, _, hen⟩ := h
  unfold Observation.adjointEnergy
  set w := (Observation.flux a c').adjoint κ₀ U t A m with hw
  have hmass' : massNormSq m w ≠ ⊤ := hmass.ne
  have hes : (globalNet fun z => (A z)ᵀ).energySum w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans_eq hen)
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass'⟩
  set f : (Fin d → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    (energy (A z) (cellVolt w z - cellFlatVolt ((Observation.flux a c').slope z))) with hf
  have hle : ∀ z, f z ≤ (globalNet fun z => (A z)ᵀ).cellEnergy z w +
      (B : Set (Fin d → ℤ)).indicator f z := by
    intro z
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hz)]
      exact le_add_self
    · have h0 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [cellFlatVolt, vecDot]
      have hs : (Observation.flux a c').slope z = 0 := (hac z hz).1
      refine le_trans (le_of_eq ?_) le_self_add
      rw [W3.cellEnergy_globalNet (A := fun z => (A z)ᵀ) z (hA.regular z).isNetwork.transpose,
        cellE, energy_transpose]
      simp only [hf, hs, h0, sub_zero]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_add, ← sum_eq_tsum_indicator]
  exact ENNReal.add_ne_top.2 ⟨hes, ENNReal.sum_ne_top.2 fun z _ => ENNReal.ofReal_ne_top⟩

/-- The adjoint solution far from the data, on one cell. -/
theorem exists_adjoint_far {k : ℕ} (hd : 2 ≤ d) {U c κ₀ t : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hc : 1 ≤ c)
    (ht : 1 ≤ t) (hA : IsNetworkField U c κ₀ A H) (hm : IsSpeedMass c k A H m)
    {a c' : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)} (hac : ∀ z ∉ B, a z = 0 ∧ c' z = 0)
    (j : ℕ) :
    ∃ (R : ℕ) (M : ℝ), ∀ z, R ≤ latticeSize z →
      cellE A z ((Observation.flux a c').adjoint κ₀ U t A m) +
          t⁻¹ * faceSum z (fun x => m x * (Observation.flux a c').adjoint κ₀ U t A m x ^ 2) ≤
        M / (1 + (latticeSize z : ℝ)) ^ j := by
  have hd1 : 1 ≤ d := by omega
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨cf, hcf1, hcf⟩ := AdjointFar.proof d (j + 1) k c hd (by omega) hc
  have hcf0 : 0 ≤ cf := zero_le_one.trans hcf1
  set RB : ℕ := B.sup latticeSize with hRBdef
  have hEtop : (Observation.flux a c').adjointEnergy κ₀ U t A m ≠ ⊤ :=
    adjointEnergy_ne_top hd1 ht0 hA hm.area_le hac
  refine ⟨2 * RB + 2 * ⌈cf⌉₊ + 2,
    cf * t * (4 * t) ^ (j + 1) * ((Observation.flux a c').adjointEnergy κ₀ U t A m).toReal,
    fun z hz => ?_⟩
  set s : ℝ := (latticeSize z : ℝ) with hs
  have hRB : (0 : ℝ) ≤ RB := Nat.cast_nonneg _
  have h1 : 2 * (RB : ℝ) + 2 * cf + 2 ≤ s := by
    have h2 : ((2 * RB + 2 * ⌈cf⌉₊ + 2 : ℕ) : ℝ) ≤ s := by
      rw [hs]
      exact_mod_cast hz
    push_cast at h2
    linarith only [h2, Nat.le_ceil cf]
  have hfar : z ∈ farCells (B : Set (Fin d → ℤ)) (s / 2) := by
    intro z' hz'
    have h2 : latticeSize z' ≤ RB := Finset.le_sup (f := latticeSize) (by simpa using hz')
    have h3 := T4.latticeSize_sub_le z z' 0
    rw [sub_zero, sub_zero] at h3
    have h4 : s ≤ (latticeSize (z - z') : ℝ) + RB := by
      rw [hs]
      exact_mod_cast h3.trans (Nat.add_le_add_left h2 _)
    linarith only [h1, h4, hcf0]
  have hr : cf ≤ s / 2 := by linarith only [h1, hRB]
  have ho : (Observation.flux a c').SupportedIn (B : Set (Fin d → ℤ)) := fun z hz =>
    hac z (by simpa using hz)
  have h5 := hcf n U κ₀ t A H m hA hm ht a c' (B : Set (Fin d → ℤ)) B.finite_toSet ho (s / 2) hr
  have h6 := (ENNReal.le_tsum (f := fun z : farCells (B : Set (Fin d → ℤ)) (s / 2) =>
    ENNReal.ofReal (cellE A z ((Observation.flux a c').adjoint κ₀ U t A m) +
      t⁻¹ * faceSum z fun x => m x * (Observation.flux a c').adjoint κ₀ U t A m x ^ 2))
    ⟨z, hfar⟩).trans h5
  have hs1 : 1 ≤ s := by linarith only [h1, hRB, hcf0]
  have hq : 0 ≤ cf * t * (t / (s / 2)) ^ (j + 1) :=
    mul_nonneg (mul_nonneg hcf0 ht0.le) (pow_nonneg (div_nonneg ht0.le (by linarith)) _)
  rw [← ENNReal.ofReal_toReal hEtop, ← ENNReal.ofReal_mul hq] at h6
  have h7 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq ENNReal.toReal_nonneg)).1 h6
  refine h7.trans ?_
  have h8 : (t / (s / 2)) ^ (j + 1) ≤ (4 * t) ^ (j + 1) / (1 + s) ^ j := by
    have h9 : t / (s / 2) ≤ 4 * t / (1 + s) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left hs1 ht0.le]
    refine (pow_le_pow_left₀ (div_nonneg ht0.le (by linarith)) h9 _).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (pow_pos (by linarith) _)
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ j))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (mul_nonneg hcf0 ht0.le))
    ENNReal.toReal_nonneg).trans_eq ?_
  ring

/-- The resolvent of a bounded function on the cells of `B`, far from `B`: it is at most the bound
times the probability to come to `B`, which the range of the walk controls. -/
theorem abs_resolvent_far {W : KilledWalk (Fin d → ℤ) (Contact d n)} (hW : W.IsAdmissible)
    {B : Finset (Fin d → ℤ)} {f : Contact d n → ℝ} {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ y, |f y| ≤ b)
    (hfB : ∀ y : Contact d n, y.1 ∉ B → f y = 0) {x : Contact d n} {J : ℕ} {cr t r : ℝ}
    (hr : 0 < r) (hcr : 0 ≤ cr) (ht : 0 ≤ t) (hx : ∀ z ∈ B, r ≤ (latticeSize (x.1 - z) : ℝ))
    (hrange : W.lexpectLifetimes 1 x (fun l =>
        ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
          Metric.diam (WalkPath.visited Prod.fst x l)) ^ J)) ≤ ENNReal.ofReal (cr * t ^ J)) :
    |W.resolvent f x| ≤ b * (cr * t ^ J / r ^ J) := by
  classical
  set G : Set (List (WalkStep (Fin d → ℤ) (Contact d n))) :=
    {l | ∃ y ∈ WalkPath.positions x l, y.1 ∈ B} with hG
  have hrJ : 0 < r ^ J := pow_pos hr J
  have hhit : ENNReal.ofReal (r ^ J) * W.lexpect x (G.indicator 1) ≤
      ENNReal.ofReal (cr * t ^ J) := by
    refine le_trans ?_ hrange
    rw [W3.lexpectLifetimes_one, KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    by_cases hl : l ∈ G
    swap
    · simp [hl]
    rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
    obtain ⟨y, hy, hyB⟩ := hl
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le ?_ J)
    have hfin : (WalkPath.visited Prod.fst x l).Finite := by
      refine ((WalkPath.positions x l).finite_toSet.image Prod.fst).subset ?_
      rintro w ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    have h2 : dist x.1 y.1 ≤ Metric.diam (WalkPath.visited Prod.fst x l) :=
      Metric.dist_le_diam_of_mem hfin.isBounded ⟨x, List.mem_cons_self, rfl⟩ ⟨y, hy, rfl⟩
    have h3 := T4.latticeSize_le_dist_add (k := 0) (x := x.1) (y := y.1) (z := y.1)
      (by simp [W3.mem_latticeBox])
    rw [Nat.cast_zero, add_zero] at h3
    have h4 := hx y.1 hyB
    have h5 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst x l).ncard := Nat.cast_nonneg _
    linarith only [h2, h3, h4, h5]
  have hP : W.lexpect x (G.indicator 1) ≤ ENNReal.ofReal (cr * t ^ J / r ^ J) := by
    rw [ENNReal.ofReal_div_of_pos hrJ, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 hrJ).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hhit
  have hle : W.lresolvent (fun y => ENNReal.ofReal |f y|) x ≤
      ENNReal.ofReal b * W.lexpect x (G.indicator 1) := by
    rw [KilledWalk.lresolvent, KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    by_cases hl : l ∈ G
    · rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (hfb _)
    · have h0 : f (WalkPath.endpoint x l) = 0 :=
        hfB _ fun h => hl ⟨_, W3.endpoint_mem_positions x l, h⟩
      simp [h0]
  have hq : 0 ≤ cr * t ^ J / r ^ J := div_nonneg (mul_nonneg hcr (pow_nonneg ht _)) hrJ.le
  refine (WalkW2.abs_resolvent_le hW f x).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hb hq) ?_
  rw [ENNReal.ofReal_mul hb]
  exact hle.trans (mul_le_mul_right hP _)

/-- The resolvent far from the data, on one cell. -/
theorem exists_resolvent_far {k : ℕ} (hd : 1 ≤ d) {U c κ₀ t M₀ : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hc : 1 ≤ c)
    (ht : 1 ≤ t) (hA : IsNetworkField U c κ₀ A H) (hm : IsSpeedMass c k A H m)
    (hH : ∀ z, H z ≤ M₀ * (1 + (latticeSize z : ℝ))) {f₀ : Contact d n → ℝ}
    {B : Finset (Fin d → ℤ)} (hf : ∀ x : Contact d n, x.1 ∉ B → f₀ x = 0) (j : ℕ) :
    ∃ (R : ℕ) (M : ℝ), ∀ z, R ≤ latticeSize z →
      cellE A z ((fieldWalk κ₀ A m t).resolvent f₀) +
          t⁻¹ * faceSum z (fun x => m x * (fieldWalk κ₀ A m t).resolvent f₀ x ^ 2) ≤
        M / (1 + (latticeSize z : ℝ)) ^ j := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hW : (fieldWalk κ₀ A m t).IsAdmissible :=
    W3.isAdmissible_fieldWalk hd hA ht0 hm.area_le
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  set u := (fieldWalk κ₀ A m t).resolvent f₀ with hu
  set b : ℝ := ∑ y ∈ B ×ˢ (Finset.univ : Finset (FacePlace d n)), |f₀ y| with hbdef
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfb : ∀ y, |f₀ y| ≤ b := by
    intro y
    by_cases hy : y.1 ∈ B
    · exact Finset.single_le_sum (f := fun y => |f₀ y|) (fun _ _ => abs_nonneg _)
        (Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩)
    · rw [hf y hy, abs_zero]
      exact hb
  set N : ℕ := ⌈c⌉₊ with hN
  set J : ℕ := N + j with hJ
  obtain ⟨cr, hcr⟩ := (WalkRange.proof d 1 hd).1 J
  set RB : ℕ := B.sup latticeSize with hRBdef
  have hM0 : 0 ≤ M₀ := by
    have h1 := (hA.one_le_H 0).trans (hH 0)
    have h2 : latticeSize (0 : Fin d → ℤ) = 0 := by simp [latticeSize]
    rw [h2, Nat.cast_zero, add_zero, mul_one] at h1
    linarith only [h1]
  set C : ℝ := b * (max cr 0 * t ^ J * 4 ^ J) with hCdef
  have hC : 0 ≤ C := mul_nonneg hb (mul_nonneg (mul_nonneg (le_max_right _ _)
    (pow_nonneg ht0.le _)) (by positivity))
  set K : ℝ := c * (M₀ * (1 + k)) ^ N * C ^ 2 with hKdef
  have hMk : 0 ≤ M₀ * (1 + (k : ℝ)) := mul_nonneg hM0 (by positivity)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hc0 (pow_nonneg hMk _)) (sq_nonneg _)
  -- the mass on a distant cell
  have hmass : ∀ z : Fin d → ℤ, 2 * RB + 1 ≤ latticeSize z →
      faceSum z (fun x => m x * u x ^ 2) ≤ K / (1 + (latticeSize z : ℝ)) ^ j := by
    intro z hz
    set s : ℝ := (latticeSize z : ℝ) with hs
    have hRB : (0 : ℝ) ≤ RB := Nat.cast_nonneg _
    have h1 : 2 * (RB : ℝ) + 1 ≤ s := by
      have h2 : ((2 * RB + 1 : ℕ) : ℝ) ≤ s := by
        rw [hs]
        exact_mod_cast hz
      push_cast at h2
      exact h2
    have hs1 : 1 ≤ s := by linarith only [h1, hRB]
    set p : ℝ := 1 + s with hp
    have hp0 : 0 < p := by linarith
    have hp1 : 1 ≤ p := by linarith
    have hpt : ∀ a : FacePlace d n, |u (z, a)| ≤ C / p ^ J := by
      intro a
      have hx : ∀ z' ∈ B, s / 2 ≤ (latticeSize (z - z') : ℝ) := by
        intro z' hz'
        have h2 : latticeSize z' ≤ RB := Finset.le_sup (f := latticeSize) hz'
        have h3 := T4.latticeSize_sub_le z z' 0
        rw [sub_zero, sub_zero] at h3
        have h4 : s ≤ (latticeSize (z - z') : ℝ) + RB := by
          rw [hs]
          exact_mod_cast h3.trans (Nat.add_le_add_left h2 _)
        linarith only [h1, h4]
      have h5 := abs_resolvent_far (x := (z, a)) hW hb hfb hf (J := J) (cr := max cr 0) (t := t)
        (r := s / 2) (by linarith) (le_max_right _ _) ht0.le hx
        ((hcr n k U κ₀ c c A H m hA hm t ht (z, a)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _))))
      refine h5.trans ?_
      have h6 : p ^ J ≤ 4 ^ J * (s / 2) ^ J := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hp0.le (by linarith only [hp, hs1]) _
      have h7 : max cr 0 * t ^ J / (s / 2) ^ J ≤ max cr 0 * t ^ J * 4 ^ J / p ^ J := by
        rw [div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos hp0 _), mul_assoc _ (4 ^ J)]
        exact mul_le_mul_of_nonneg_left h6
          (mul_nonneg (le_max_right _ _) (pow_nonneg ht0.le _))
      refine (mul_le_mul_of_nonneg_left h7 hb).trans_eq ?_
      rw [hCdef]
      ring
    set h : ℝ := M₀ * (1 + s + k) with hh
    have hbound : WeightBound H k z h := by
      intro z' hz'
      have h2 : latticeSize (z' - z) ≤ k := by
        refine Finset.sup_le fun i _ => ?_
        have := (W3.mem_latticeBox.1 hz') i
        simp only [Pi.sub_apply]
        omega
      have h3 := T4.latticeSize_sub_le z' z 0
      rw [sub_zero, sub_zero] at h3
      have h4 : (latticeSize z' : ℝ) ≤ k + s := by
        rw [hs]
        exact_mod_cast h3.trans (Nat.add_le_add_right h2 _)
      exact (hH z').trans (mul_le_mul_of_nonneg_left (by linarith only [h4]) hM0)
    have hh1 : 1 ≤ h :=
      (hA.one_le_H z).trans (hbound z (W3.mem_latticeBox.2 fun i => by omega))
    have hmle : faceSum z m ≤ c * ((M₀ * (1 + k)) ^ N * p ^ N) := by
      refine (hm.mass_le z h hbound).trans (mul_le_mul_of_nonneg_left ?_ hc0)
      have h2 : h ^ c ≤ h ^ N := by
        rw [← Real.rpow_natCast h N]
        exact Real.rpow_le_rpow_of_exponent_le hh1 (Nat.le_ceil c)
      refine h2.trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (zero_le_one.trans hh1) ?_ _
      have h3 : 1 + s + k ≤ (1 + k) * p := by
        have h4 : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        rw [hp]
        linear_combination h4
      rw [hh, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hM0
    have hsum : faceSum z (fun x => m x * u x ^ 2) ≤ faceSum z m * (C / p ^ J) ^ 2 := by
      rw [faceSum, faceSum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hm0 _)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (hpt a) 2
      rwa [sq_abs] at h2
    refine hsum.trans ((mul_le_mul_of_nonneg_right hmle (sq_nonneg _)).trans ?_)
    have h2 : c * ((M₀ * (1 + k)) ^ N * p ^ N) * (C / p ^ J) ^ 2 = K * p ^ N / (p ^ J) ^ 2 := by
      rw [hKdef]
      ring
    rw [h2, div_le_div_iff₀ (pow_pos (pow_pos hp0 _) _) (pow_pos hp0 _), mul_assoc,
      ← pow_add, ← hJ, sq]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (pow_nonneg hp0.le _) (one_le_pow₀ hp1)) hK
  obtain ⟨hT, hplate, _⟩ := hm.plates_transpose
  set Nb : ℕ := (2 * (101 * d) + 1) ^ d with hNb
  refine ⟨4 * RB + 202 * d + 2, ((Nb : ℝ) / 2 * 2 ^ j + 1) * K, fun z hz => ?_⟩
  set s : ℝ := (latticeSize z : ℝ) with hs
  have hp0 : (0 : ℝ) < 1 + s := by positivity
  have heq : ∀ x, hT z x ≠ 0 → (globalNet A).op u x + t⁻¹ * m x * u x = 0 := by
    intro x hx
    have h1 : x.1 ∉ B := by
      intro hxB
      have hlt : ‖x.point - intVec z‖ < 100 * d :=
        lt_of_not_ge fun hge => hx ((hplate z).zero x hge)
      have h2 : x.1 ∈ latticeBox (100 * d) z :=
        W3.mem_box_of_near (z := z) (z' := x.1) (a := W3.posTerm x) (by rwa [W3.glue_posTerm])
      have h3 := T4.latticeSize_sub_le_of_mem h2
      have h4 := T4.latticeSize_sub_le z x.1 0
      rw [sub_zero, sub_zero] at h4
      have h5 : latticeSize x.1 ≤ RB := Finset.le_sup (f := latticeSize) hxB
      omega
    have h2 := WalkW2.op_resolvent hW f₀ x
      ((WalkW2.lresolvent_abs_le hW hfb x).trans_lt ENNReal.ofReal_lt_top)
    rw [hf x h1, mul_zero, one_div] at h2
    exact h2
  have hcell := (CellEnergyBound.proof d n k U κ₀ c c A H m hd hA hm z (hT z) (hplate z) u).2
    t⁻¹ (inv_nonneg.2 ht0.le) heq
  have hbox : ∀ z' ∈ latticeBox (101 * d) z,
      faceSum z' (fun x => m x * u x ^ 2) ≤ K * 2 ^ j / (1 + s) ^ j := by
    intro z' hz'
    have h1 := T4.latticeSize_sub_le_of_mem hz'
    have h2 := T4.latticeSize_sub_le z z' 0
    rw [sub_zero, sub_zero] at h2
    have h3 : 2 * RB + 1 ≤ latticeSize z' := by omega
    have h4 : latticeSize z ≤ 2 * latticeSize z' := by omega
    have h5 : s ≤ 2 * (latticeSize z' : ℝ) := by
      rw [hs]
      exact_mod_cast h4
    refine (hmass z' h3).trans ?_
    rw [div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos hp0 _), mul_assoc K, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le (by linarith only [h5]) _) hK
  have hsum : ∑ z' ∈ latticeBox (101 * d) z, faceSum z' (fun x => m x * u x ^ 2) ≤
      (Nb : ℝ) * (K * 2 ^ j / (1 + s) ^ j) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hbox).trans_eq ?_
    rw [nsmul_eq_mul, W3.card_latticeBox]
  have hzz : t⁻¹ * faceSum z (fun x => m x * u x ^ 2) ≤ K / (1 + s) ^ j := by
    have h0 : 0 ≤ faceSum z (fun x => m x * u x ^ 2) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hm0 _) (sq_nonneg _)
    exact (mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ ht)).trans (hmass z (by omega))
  refine (add_le_add (hcell.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))) hzz).trans_eq ?_
  ring

end FieldDecay

open FieldDecay in
/-- The energy and the mass of the adjoint solution and of the resolvent on one cell decay faster
than every power of the distance, if the data live on finitely many cells and the weights grow at
most linearly. -/
theorem exists_decay_of_field {d n k : ℕ} (hd : 2 ≤ d) {U c κ₀ t M₀ : ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hc : 1 ≤ c)
    (ht : 1 ≤ t) (hA : IsNetworkField U c κ₀ A H) (hm : IsSpeedMass c k A H m)
    (hH : ∀ z, H z ≤ M₀ * (1 + (latticeSize z : ℝ)))
    {a c' : (Fin d → ℤ) → Vec d} {f₀ : Contact d n → ℝ} {B : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ B, a z = 0 ∧ c' z = 0) (hf : ∀ x : Contact d n, x.1 ∉ B → f₀ x = 0) (j : ℕ) :
    ∃ M : ℝ, ∀ z,
      cellE A z ((Observation.flux a c').adjoint κ₀ U t A m) +
          t⁻¹ * faceSum z (fun x => m x * (Observation.flux a c').adjoint κ₀ U t A m x ^ 2) ≤
        M / (1 + (latticeSize z : ℝ)) ^ j ∧
      cellE A z ((fieldWalk κ₀ A m t).resolvent f₀) +
          t⁻¹ * faceSum z (fun x => m x * (fieldWalk κ₀ A m t).resolvent f₀ x ^ 2) ≤
        M / (1 + (latticeSize z : ℝ)) ^ j := by
  obtain ⟨R₁, M₁, h₁⟩ := exists_adjoint_far hd hc ht hA hm (U := U) (κ₀ := κ₀) hac j
  obtain ⟨R₂, M₂, h₂⟩ := exists_resolvent_far (by omega : 1 ≤ d) hc ht hA hm hH hf j
  obtain ⟨N₁, hN₁⟩ := exists_bound_of_far h₁
  obtain ⟨N₂, hN₂⟩ := exists_bound_of_far h₂
  refine ⟨max N₁ N₂, fun z => ?_⟩
  have hpos : (0 : ℝ) ≤ (1 + (latticeSize z : ℝ)) ^ j := by positivity
  exact ⟨(hN₁ z).trans (div_le_div_of_nonneg_right (le_max_left _ _) hpos),
    (hN₂ z).trans (div_le_div_of_nonneg_right (le_max_right _ _) hpos)⟩

end HDHC.ExtE
