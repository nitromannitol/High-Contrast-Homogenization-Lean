module

public import HDHC.Statements.Walk.VisitedCells
public import HDHC.Statements.Walk.HittingBound
public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Walk.VisitedCells.Paths

/-!
# The number of visited cells

`VisitedCells.Stmt` from `HittingBound.Stmt` and `WalkInvariance.Stmt`:

The expected number of cells is the sum over the cells of the hitting probability. The tail is
geometric by the first passage decomposition. For several lifetimes one adds the lifetimes and uses
that the mass is invariant.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace W3

variable {ι V I : Type*}

open KilledWalk WalkPath

/-- The number of visited cells is the sum of the indicators of the cells. -/
theorem tsum_indicator_visited (cell : V → I) (x : V) (l : List (WalkStep ι V)) :
    ∑' z, {l | z ∈ visited cell x l}.indicator (1 : List (WalkStep ι V) → ℝ≥0∞) l =
      ((visited cell x l).ncard : ℝ≥0∞) := by
  have hfin := finite_visited cell x l
  have h1 : ∀ z, {l | z ∈ visited cell x l}.indicator (1 : List (WalkStep ι V) → ℝ≥0∞) l =
      (visited cell x l).indicator 1 z := by
    classical
    intro z
    simp [Set.indicator_apply]
  rw [tsum_congr h1, ← tsum_subtype]
  simp only [Pi.one_apply]
  rw [ENNReal.tsum_set_one, ← hfin.cast_ncard_eq]
  rfl

theorem prob_eq_tsum (W : KilledWalk ι V) (x : V) (A : Set (List (WalkStep ι V))) :
    W.prob x A = ∑' l, W.pathWeight x l * A.indicator 1 l := by
  classical
  rw [prob, lexpect]
  exact tsum_congr fun l => by simp [Set.indicator_apply]

end W3

open W3 KilledWalk WalkPath in
theorem VisitedCells.proof_of (hH : HittingBound.Stmt) (hI : WalkInvariance.Stmt) :
    VisitedCells.Stmt := by
  intro ι V I _ _ _ W hW ht cell h c₀ hfam
  have ht0 : 0 ≤ W.time := zero_le_one.trans ht
  -- the hitting probability of the cell `z`
  have hhit := fun z : I => hH ι V W hW {y | cell y = z} (h z)
    (fun y (hy : cell y = z) => hy ▸ hfam.eq_one y) (hfam.mul_op_nonneg z)
  have hset : ∀ (z : I) (x : V), {l : List (WalkStep ι V) | ∃ y ∈ positions x l,
      y ∈ {y | cell y = z}} = {l | z ∈ visited cell x l} := fun z x => rfl
  have hc0 : ∀ _x : V, 0 ≤ c₀ := fun x => (Nat.cast_nonneg _).trans (hfam.card_le x)
  -- the expected number of cells
  have hsum : ∀ x, ∑' z, W.prob x {l | z ∈ visited cell x l} ≤
      ENNReal.ofReal (c₀ + W.time) := by
    intro x
    have h1 : ∑' z, W.prob x {l | z ∈ visited cell x l} ≤
        ∑' z, (ENNReal.ofReal (h z x ^ 2) + ENNReal.ofReal W.time *
          W.lresolvent (fun y => ENNReal.ofReal (2 * W.net.gamma (h z) y / W.mass y)) x) :=
      ENNReal.tsum_le_tsum fun z => (hhit z).1 x
    have h2 : ∑' z, ENNReal.ofReal (h z x ^ 2) ≤ ENNReal.ofReal c₀ := by
      have hfin := hfam.finite x
      rw [tsum_eq_sum (s := hfin.toFinset) fun z hz => by
        have : h z x = 0 := by simpa using hz
        simp [this]]
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun z _ => ?_).trans ?_
      · exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (hfam.nonneg z x) (hfam.le_one z x))
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Set.ncard_eq_toFinset_card _ hfin]
        exact hfam.card_le x
    have h3 : ∑' z, W.lresolvent
        (fun y => ENNReal.ofReal (2 * W.net.gamma (h z) y / W.mass y)) x ≤ 1 := by
      unfold lresolvent lexpect
      rw [ENNReal.tsum_comm]
      refine le_trans (ENNReal.tsum_le_tsum fun l => ?_) (tsum_pathWeight hW x).le
      rw [ENNReal.tsum_mul_left]
      refine mul_le_of_le_one_right' ?_
      have h4 : ∀ z, ENNReal.ofReal
            (2 * W.net.gamma (h z) (endpoint x l) / W.mass (endpoint x l)) =
          ENNReal.ofReal (2 * W.net.gamma (h z) (endpoint x l)) *
            (ENNReal.ofReal (W.mass (endpoint x l)))⁻¹ := fun z => by
        rw [ENNReal.ofReal_div_of_pos (hW.mass_pos _), div_eq_mul_inv]
      rw [tsum_congr h4, ENNReal.tsum_mul_right, ← div_eq_mul_inv]
      set y := endpoint x l
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hfam.gamma_le y)
    refine h1.trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.ofReal_add (hc0 x) ht0]
    exact add_le_add h2 (mul_le_of_le_one_right' h3)
  -- the first moment of the size
  have hmom : ∀ x, W.lexpect x (fun l => ((visited cell x l).ncard : ℝ≥0∞)) ≤
      ENNReal.ofReal (c₀ + W.time) := by
    intro x
    refine le_trans (le_of_eq ?_) (hsum x)
    simp only [prob_eq_tsum]
    rw [ENNReal.tsum_comm, lexpect]
    exact tsum_congr fun l => by rw [ENNReal.tsum_mul_left, tsum_indicator_visited]
  -- the geometric tail
  have htail : ∀ (x : V) (n : ℕ),
      W.prob x {l | n * ⌈2 * (c₀ + W.time)⌉₊ < (visited cell x l).ncard} ≤ (1 / 2) ^ n := by
    intro x n
    set M : ℕ := ⌈2 * (c₀ + W.time)⌉₊ with hM
    have hpos : 0 < 2 * (c₀ + W.time) := by
      have := hc0 x
      linarith only [this, ht]
    have hM0 : 0 < M := Nat.ceil_pos.2 hpos
    induction n generalizing x with
    | zero =>
      rw [pow_zero, prob_eq_tsum]
      refine le_trans (ENNReal.tsum_le_tsum fun l => ?_) (tsum_pathWeight hW x).le
      refine mul_le_of_le_one_right' ?_
      classical
      rw [Set.indicator_apply]
      split_ifs <;> simp
    | succ n ih =>
      set P : V → List (WalkStep ι V) → Prop := fun x l => M ≤ (visited cell x l).ncard with hP
      -- the first passage of `M` cells
      have hfirst : ∀ l₁ ∈ firstPassage (P x), (visited cell x l₁).ncard ≤ M := by
        intro l₁ hl₁
        rcases List.eq_nil_or_concat l₁ with rfl | ⟨l, s, rfl⟩
        · have : visited cell x ([] : List (WalkStep ι V)) = {cell x} := by
            ext z
            simp [visited, positions, eq_comm]
          rw [this, Set.ncard_singleton]
          exact hM0
        · rw [List.concat_eq_append] at hl₁ ⊢
          have h1 := hl₁.2 l.length (by simp)
          rw [List.take_left] at h1
          exact (ncard_visited_concat_le cell x l s).trans (not_le.1 h1)
      have hsplit := tsum_firstPassage W x (P x)
        ({l | (n + 1) * M < (visited cell x l).ncard}.indicator 1) fun l hl => by
          refine Set.indicator_of_notMem (fun h' => hl ?_) _
          exact (Nat.le_mul_of_pos_left M (Nat.succ_pos n)).trans (le_of_lt h')
      have hsplit1 := tsum_firstPassage W x (P x) ({l | P x l}.indicator 1) fun l hl =>
        Set.indicator_of_notMem (by simpa using hl) _
      have htot : ∑' l₁ : firstPassage (P x), stepsWeight W x l₁ ≤
          W.prob x {l | P x l} := by
        rw [prob_eq_tsum, hsplit1]
        refine ENNReal.tsum_le_tsum fun l₁ => le_of_eq ?_
        have h1 : ∀ l₂, {l | P x l}.indicator (1 : List (WalkStep ι V) → ℝ≥0∞) (l₁.1 ++ l₂) =
            1 := fun l₂ => by
          have h2 : P x (l₁.1 ++ l₂) := by
            refine l₁.2.1.trans (Set.ncard_le_ncard ?_ (finite_visited cell x _))
            rw [visited_append]
            exact Set.subset_union_left
          rw [Set.indicator_of_mem (show l₁.1 ++ l₂ ∈ {l | P x l} from h2), Pi.one_apply]
        simp only [h1, mul_one, tsum_pathWeight hW]
      have hhalf : W.prob x {l | P x l} ≤ 1 / 2 := by
        have h1 : (M : ℝ≥0∞) * W.prob x {l | P x l} ≤ ENNReal.ofReal (c₀ + W.time) := by
          refine le_trans ?_ (hmom x)
          rw [prob_eq_tsum, ← ENNReal.tsum_mul_left, lexpect]
          refine ENNReal.tsum_le_tsum fun l => ?_
          rw [mul_left_comm]
          refine mul_le_mul_right ?_ _
          by_cases hl : P x l
          · rw [Set.indicator_of_mem (show l ∈ {l | P x l} from hl), Pi.one_apply, mul_one]
            exact Nat.cast_le.2 hl
          · rw [Set.indicator_of_notMem (show l ∉ {l | P x l} from hl), mul_zero]
            exact zero_le
        have h2 : ENNReal.ofReal (c₀ + W.time) ≤ (M : ℝ≥0∞) * (1 / 2) := by
          have h3 : c₀ + W.time ≤ M * (1 / 2) := by
            have := Nat.le_ceil (2 * (c₀ + W.time))
            rw [← hM] at this
            linarith only [this]
          refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 hM0.ne')
          (ENNReal.natCast_ne_top _)).1 (h1.trans h2)
      rw [prob_eq_tsum, hsplit, pow_succ']
      refine le_trans (ENNReal.tsum_le_tsum (g := fun l₁ : firstPassage (P x) =>
        stepsWeight W x l₁ * (1 / 2) ^ n) fun l₁ => mul_le_mul_right ?_ _) ?_
      · refine le_trans (ENNReal.tsum_le_tsum fun l₂ => mul_le_mul_right ?_ _)
          ((prob_eq_tsum W (endpoint x l₁.1)
            {l | n * M < (visited cell (endpoint x l₁.1) l).ncard}).symm.le.trans (ih _))
        by_cases hl : (n + 1) * M < (visited cell x (l₁.1 ++ l₂)).ncard
        · have h1 := ncard_visited_append_le cell x l₁.1 l₂
          have h2 := hfirst _ l₁.2
          have h3 : n * M < (visited cell (endpoint x l₁.1) l₂).ncard := by
            rw [Nat.add_mul, one_mul] at hl
            omega
          rw [Set.indicator_of_mem (show l₁.1 ++ l₂ ∈
              {l | (n + 1) * M < (visited cell x l).ncard} from hl),
            Set.indicator_of_mem (show l₂ ∈
              {l | n * M < (visited cell (endpoint x l₁.1) l).ncard} from h3)]
          exact le_rfl
        · rw [Set.indicator_of_notMem (show l₁.1 ++ l₂ ∉
            {l | (n + 1) * M < (visited cell x l).ncard} from hl)]
          exact zero_le
      · rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (htot.trans hhalf) _
  refine ⟨hsum, htail, fun q hq => ⟨fun x => ?_, fun x n => ?_, fun z => ?_⟩⟩
  · -- the expected number of cells in `q` lifetimes
    have h1 : ∀ x, W.lexpectLifetimes q x (fun l => ((visited cell x l).ncard : ℝ≥0∞)) ≤
        q * ENNReal.ofReal (c₀ + W.time) := by
      induction q, hq using Nat.le_induction with
      | base =>
        intro x
        rw [lexpectLifetimes_one, Nat.cast_one, one_mul]
        exact hmom x
      | succ q hq ih =>
        intro x
        rw [lexpectLifetimes_succ, Nat.cast_add_one, add_comm (q : ℝ≥0∞), add_mul, one_mul]
        have h2 : ∀ l, W.lexpectLifetimes q (endpoint x l)
              (fun l' => ((visited cell x (l ++ l')).ncard : ℝ≥0∞)) ≤
            (visited cell x l).ncard + q * ENNReal.ofReal (c₀ + W.time) := by
          intro l
          refine le_trans ?_ (add_le_add le_rfl (ih (endpoint x l)))
          have h3 : ∑' L, W.lifetimesWeight q (endpoint x l) L *
              ((visited cell x l).ncard : ℝ≥0∞) = (visited cell x l).ncard := by
            rw [ENNReal.tsum_mul_right, tsum_lifetimesWeight hW, one_mul]
          conv_rhs => rw [← h3]
          unfold lexpectLifetimes
          rw [← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun L => ?_
          rw [← mul_add, ← Nat.cast_add]
          exact mul_le_mul_right (Nat.cast_le.2 (ncard_visited_append_le cell x l _)) _
        refine le_trans (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h2 l) _) ?_
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_pathWeight hW, one_mul]
        exact add_le_add (hmom x) le_rfl
    have h2 : ∑' z, W.lexpectLifetimes q x ({l | z ∈ visited cell x l}.indicator 1) =
        W.lexpectLifetimes q x (fun l => ((visited cell x l).ncard : ℝ≥0∞)) := by
      unfold lexpectLifetimes
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun L => by rw [ENNReal.tsum_mul_left, tsum_indicator_visited]
    rw [h2, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact h1 x
  · -- the tail in `q` lifetimes
    set M : ℕ := ⌈2 * (c₀ + W.time)⌉₊ with hM
    have h1 : ∀ (K m : ℕ) (β : ℝ≥0∞),
        (∀ y, W.lexpect y ({l | K < (visited cell y l).ncard}.indicator 1) ≤ β) → 1 ≤ m →
        ∀ y, W.lexpectLifetimes m y ({l | m * K < (visited cell y l).ncard}.indicator 1) ≤
          m * β := by
      intro K m β hβ hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro y
        rw [lexpectLifetimes_one, Nat.cast_one, one_mul, one_mul]
        exact hβ y
      | succ m hm ih =>
        intro y
        have hm1 : ((m + 1 : ℕ) : ℝ≥0∞) * β = β + m * β := by
          push_cast
          ring
        rw [lexpectLifetimes_succ, hm1]
        have h2 : ∀ l, W.lexpectLifetimes m (endpoint y l) (fun l' =>
              {l | (m + 1) * K < (visited cell y l).ncard}.indicator 1 (l ++ l')) ≤
            {l | K < (visited cell y l).ncard}.indicator 1 l + m * β := by
          intro l
          refine le_trans ?_ (add_le_add le_rfl (ih (endpoint y l)))
          have h3 : ∑' L, W.lifetimesWeight m (endpoint y l) L *
              {l | K < (visited cell y l).ncard}.indicator
                (1 : List (WalkStep ι V) → ℝ≥0∞) l =
              {l | K < (visited cell y l).ncard}.indicator 1 l := by
            rw [ENNReal.tsum_mul_right, tsum_lifetimesWeight hW, one_mul]
          conv_rhs => rw [← h3]
          unfold lexpectLifetimes
          rw [← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun L => ?_
          rw [← mul_add]
          refine mul_le_mul_right ?_ _
          dsimp only
          by_cases hb : (m + 1) * K < (visited cell y (l ++ L.flatten)).ncard
          · have h4 := ncard_visited_append_le cell y l L.flatten
            rw [Set.indicator_of_mem (show l ++ L.flatten ∈
              {l | (m + 1) * K < (visited cell y l).ncard} from hb), Pi.one_apply]
            by_cases h5 : K < (visited cell y l).ncard
            · rw [Set.indicator_of_mem (show l ∈ {l | K < (visited cell y l).ncard} from h5),
                Pi.one_apply]
              exact le_self_add
            have h6 : m * K < (visited cell (endpoint y l) L.flatten).ncard := by
              rw [Nat.add_mul, one_mul] at hb
              omega
            rw [Set.indicator_of_mem (show L.flatten ∈
              {l' | m * K < (visited cell (endpoint y l) l').ncard} from h6), Pi.one_apply]
            exact le_add_self
          · rw [Set.indicator_of_notMem (show l ++ L.flatten ∉
              {l | (m + 1) * K < (visited cell y l).ncard} from hb)]
            exact zero_le
        refine le_trans (ENNReal.tsum_le_tsum fun l => mul_le_mul_right (h2 l) _) ?_
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_pathWeight hW, one_mul]
        exact add_le_add (hβ y) le_rfl
    have h2 : ∀ y, W.lexpect y ({l | (n + q) * M < (visited cell y l).ncard}.indicator 1) ≤
        (1 / 2) ^ (n + q) := fun y => by
      refine le_trans (le_of_eq ?_) (htail y (n + q))
      rw [prob_eq_tsum, lexpect]
    have h3 := h1 ((n + q) * M) q _ h2 hq x
    rw [← Nat.mul_assoc] at h3
    refine h3.trans ?_
    have h4 : (q : ℝ≥0∞) * (1 / 2) ^ q ≤ 1 := by
      have h5 : (q : ℝ≥0∞) ≤ 2 ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
      refine (mul_le_mul_left h5 _).trans_eq ?_
      rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    rw [pow_add, mul_left_comm]
    exact mul_le_of_le_one_right' h4
  · -- the sum over the starts
    set ψ : V → ℝ≥0∞ := fun y => W.prob y {l | z ∈ visited cell y l} with hψ
    set u : ℕ → V → ℝ≥0∞ := fun m y =>
      W.lexpectLifetimes m y ({l | z ∈ visited cell y l}.indicator 1) with hu
    have hu1 : ∀ y, u 1 y = ψ y := fun y => by
      simp only [hu, hψ, lexpectLifetimes_one, prob_eq_tsum]
      rfl
    have hstep : ∀ m y, u (m + 1) y ≤ ψ y + W.lresolvent (u m) y := by
      intro m y
      simp only [hu, hψ, lexpectLifetimes_succ, prob_eq_tsum, lresolvent, lexpect]
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun l => ?_
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      have h3 : ∑' L, W.lifetimesWeight m (endpoint y l) L *
          {l | z ∈ visited cell y l}.indicator (1 : List (WalkStep ι V) → ℝ≥0∞) l =
          {l | z ∈ visited cell y l}.indicator 1 l := by
        rw [ENNReal.tsum_mul_right, tsum_lifetimesWeight hW, one_mul]
      conv_rhs => rw [← h3]
      unfold lexpectLifetimes
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun L => ?_
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      dsimp only
      by_cases hb : z ∈ visited cell y (l ++ L.flatten)
      · rw [Set.indicator_of_mem (show l ++ L.flatten ∈ {l | z ∈ visited cell y l} from hb),
          Pi.one_apply]
        rw [visited_append] at hb
        rcases hb with hb | hb
        · rw [Set.indicator_of_mem (show l ∈ {l | z ∈ visited cell y l} from hb), Pi.one_apply]
          exact le_self_add
        · rw [Set.indicator_of_mem (show L.flatten ∈
            {l' | z ∈ visited cell (endpoint y l) l'} from hb), Pi.one_apply]
          exact le_add_self
      · rw [Set.indicator_of_notMem (show l ++ L.flatten ∉ {l | z ∈ visited cell y l} from hb)]
        exact zero_le
    have hinv := (hI ι V W hW).1
    have hmain : ∀ m, 1 ≤ m → ∑' y, ENNReal.ofReal (W.mass y) * u m y ≤
        m * ∑' y, ENNReal.ofReal (W.mass y) * ψ y := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp only [hu1, Nat.cast_one, one_mul, le_refl]
      | succ m hm ih =>
        refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hstep m y) _).trans ?_
        simp only [mul_add]
        rw [ENNReal.tsum_add, hinv, Nat.cast_add_one, add_comm (m : ℝ≥0∞), add_mul, one_mul]
        exact add_le_add le_rfl ih
    refine (hmain q hq).trans (mul_le_mul_right ?_ _)
    have h1 := (hhit z).2
    simp only [hset] at h1
    exact h1

end HDHC
