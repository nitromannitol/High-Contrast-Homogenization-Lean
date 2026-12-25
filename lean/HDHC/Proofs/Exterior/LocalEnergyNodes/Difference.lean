module

public import HDHC.Proofs.Exterior.LocalEnergyNodes.Stopped

/-!
# The difference of a solution and the expected payoffs of the stopped problem

`u` is a voltage on the terminals with `|u| ≤ 1` that solves `(𝖠 + μm) u = μm (κ + c)` at the
terminals that lie in two cells of the box. Two stopped problems are used: the killing has the
payoff one in the first one, and `±1` with mean `κ` in the second one, which has the values of the
extension of `u` as payoffs on `K` and zero outside the box. With `z̃ = z₂ + c z₁` the difference
`w` of the extension of `u` and `z̃` vanishes on `K`, solves the equations at the continuing states
and satisfies `|w| ≤ 1`. The energy of `u` on a cell away from `K` is at most eight times the
entropy densities of the two problems plus twice the energy of `w`.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination
open scoped Classical

variable {d n b N : ℕ} (B : Finset (Fin d → ℤ)) (L : (Fin d → ℤ) → RefinedMap d n b N)
  (m : Contact d n → ℝ) (μ : ℝ) (K : Finset (B × InnerNode d b N))

/-- The values of the extension of `u` on the states. -/
noncomputable def volt (u : Contact d n → ℝ) : State n b N B → ℝ :=
  Sum.elim (fun x => u x.1) fun s => extend (L s.1.1) (cellVolt u s.1.1) (Sum.inr s.2)

/-- The mean of the killing payoff of the second problem. -/
def mean (κ : Contact d n → ℝ) : State n b N B → ℝ := Sum.elim (fun x => κ x.1) fun _ => 0

/-- The killing law of the first problem. -/
def killOne : State n b N B → Bool → ℝ := fun _ j => if j then 1 else 0

/-- The killing law of the second problem. -/
noncomputable def killTwo (κ : Contact d n → ℝ) : State n b N B → Bool → ℝ :=
  fun p j => if j then (1 + mean B κ p) / 2 else (1 - mean B κ p) / 2

/-- The first problem. -/
noncomputable abbrev first : ExitData (State n b N B) (Label B K) :=
  problem B L m μ K (killOne B)

/-- The second problem. -/
noncomputable abbrev second (κ : Contact d n → ℝ) : ExitData (State n b N B) (Label B K) :=
  problem B L m μ K (killTwo B κ)

/-- The payoff of the first problem. -/
def payOne : Label B K → ℝ := Sum.elim (fun _ => 0) fun j => if j then 1 else 0

/-- The payoff of the second problem. -/
noncomputable def payTwo (u : Contact d n → ℝ) : Label B K → ℝ :=
  Sum.elim (Sum.elim (fun s => volt B L u (.inr s.1)) fun _ => 0) fun j => if j then 1 else -1

/-- `z̃ = z₂ + c z₁`. -/
noncomputable def expected (κ : Contact d n → ℝ) (c : ℝ) (u : Contact d n → ℝ)
    (p : State n b N B) : ℝ :=
  (second B L m μ K κ).payoff (payTwo B L K u) p + c * (first B L m μ K).payoff (payOne B K) p

open Classical in
/-- `w = ũ - z̃`, and zero on the loose states. -/
noncomputable def diff (κ : Contact d n → ℝ) (c : ℝ) (u : Contact d n → ℝ)
    (p : State n b N B) : ℝ :=
  if Loose B L p then 0 else volt B L u p - expected B L m μ K κ c u p

variable {B L m μ K} {κ u : Contact d n → ℝ} {c : ℝ}

theorem volt_vtx (hL : ∀ z, IsNetwork (L z)) (z : B) (a : RefinedVertex d n b N) :
    volt B L u (vtx B z a) = extend (L z.1) (cellVolt u z.1) a := by
  rcases a with a | i
  · exact ((isNodeExtension_extend (hL z.1) (cellVolt u z.1)).eq_terminal a).symm
  · rfl

theorem isProbVector_killOne (p : State n b N B) : IsProbVector (killOne B p) :=
  ⟨fun j => by cases j <;> simp [killOne], by simp [killOne]⟩

theorem isProbVector_killTwo (hκ : ∀ x, |κ x| ≤ 1) (p : State n b N B) :
    IsProbVector (killTwo B κ p) := by
  have h : |mean B κ p| ≤ 1 := by
    rcases p with x | s
    exacts [hκ x.1, abs_zero.trans_le zero_le_one]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine ⟨fun j => ?_, ?_⟩
  · cases j <;> simp only [killTwo, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  · simp only [killTwo, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
    ring

theorem sum_killing (k : Bool → ℝ) (a : Label B K → ℝ) :
    ∑ i : Label B K, Sum.elim (fun _ => 0) k i * a i =
      k true * a (.inr true) + k false * a (.inr false) := by
  rw [Fintype.sum_sum_type]
  simp

variable (hL : ∀ z, IsNetwork (L z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (hκ : ∀ x, |κ x| ≤ 1)

include hL hm hμ in
theorem isRegular_first : (first B L m μ K).IsRegular :=
  isRegular_problem hL hm hμ isProbVector_killOne

include hL hm hμ hκ in
theorem isRegular_second : (second B L m μ K κ).IsRegular :=
  isRegular_problem hL hm hμ (isProbVector_killTwo hκ)

include hL hm hμ in
/-- On the loose states `z̃ = c`. -/
theorem expected_loose {p : State n b N B} (hp : Loose B L p) :
    expected B L m μ K κ c u p = c := by
  have h1 : (first B L m μ K).law p = Sum.elim (fun _ => 0) fun j => if j then 1 else 0 :=
    law_loose hL hm hμ (fun _ _ => rfl) hp
  have h2 : (second B L m μ K κ).law p = Sum.elim (fun _ => 0) fun _ => 1 / 2 := by
    refine law_loose hL hm hμ (fun q hq => ?_) hp
    rcases q with x | s
    · exact absurd hq not_false
    · funext j
      cases j <;> simp [killTwo, mean]
  simp only [expected, ExitData.payoff, h1, h2, sum_killing]
  simp [payOne, payTwo]

/-- At a stopped state that is not loose the payoff is the one of its label. -/
theorem payoff_stopped {k : State n b N B → Bool → ℝ} {p : State n b N B}
    (hp : p ∉ (problem B L m μ K k).cont) (h : ¬Loose B L p) (a : Label B K → ℝ) :
    (problem B L m μ K k).payoff a p = a (.inl (Sum.elim (fun _ => .inr ())
      (fun s => if h : s ∈ K then .inl ⟨s, h⟩ else .inr ()) p)) := by
  classical
  have h1 := (problem B L m μ K k).isSolution_law.stopped p hp
  simp only [ExitData.payoff, h1]
  simp only [problem, ite_eq_right h, ite_mul, one_mul, zero_mul]
  exact sum_ite_at _ a

/-- `w = 0` on the stopping nodes. -/
theorem diff_collar {s : B × InnerNode d b N} (hs : s ∈ K) :
    diff B L m μ K κ c u (.inr s) = 0 := by
  by_cases h : Loose B L (.inr s)
  · exact ite_eq_left h
  have hc : ∀ k, (.inr s : State n b N B) ∉ (problem B L m μ K k).cont := fun _ h' => h' hs
  rw [diff, ite_eq_right h, expected, payoff_stopped (hc _) h, payoff_stopped (hc _) h]
  simp only [Sum.elim_inr, dite_eq_left hs]
  simp [payOne, payTwo]

theorem abs_diff_stopped (hu : ∀ x, |u x| ≤ 1) {p : State n b N B}
    (hp : p ∉ (first B L m μ K).cont) : |diff B L m μ K κ c u p| ≤ 1 := by
  by_cases h : Loose B L p
  · rw [diff, ite_eq_left h, abs_zero]
    exact zero_le_one
  rcases p with x | s
  · rw [diff, ite_eq_right h, expected, payoff_stopped (show (.inl x : State n b N B) ∉
      (second B L m μ K κ).cont from hp) h, payoff_stopped hp h]
    simpa [payOne, payTwo, volt] using hu x.1
  · have hs : s ∈ K := not_not.1 hp
    rw [diff_collar hs, abs_zero]
    exact zero_le_one

include hL hm hμ hκ in
/-- The equation of `z̃`. -/
theorem expected_eqn {p : State n b N B} (hp : p ∈ (first B L m μ K).cont) :
    ∑ q, (rate B L p q : ℝ) * (expected B L m μ K κ c u p - expected B L m μ K κ c u q) +
      (first B L m μ K).kill p * (expected B L m μ K κ c u p - (mean B κ p + c)) = 0 := by
  have h1 := (isRegular_first hL hm hμ (K := K)).payoff_eqn (payOne B K) hp
  have h2 := (isRegular_second hL hm hμ hκ (K := K)).payoff_eqn (payTwo B L K u)
    (show p ∈ (second B L m μ K κ).cont from hp)
  have e1 : ∑ i, (first B L m μ K).killLaw p i * payOne B K i = 1 := by
    change ∑ i : Label B K, Sum.elim (fun _ => 0) (killOne B p) i * payOne B K i = 1
    rw [sum_killing]
    simp [killOne, payOne]
  have e2 : ∑ i, (second B L m μ K κ).killLaw p i * payTwo B L K u i = mean B κ p := by
    change ∑ i : Label B K, Sum.elim (fun _ => 0) (killTwo B κ p) i * payTwo B L K u i = _
    rw [sum_killing]
    simp only [killTwo, payTwo, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true]
    ring
  have hs : ∑ q, (rate B L p q : ℝ) *
        (expected B L m μ K κ c u p - expected B L m μ K κ c u q) =
      (∑ q, (rate B L p q : ℝ)) * expected B L m μ K κ c u p -
        ∑ q, (rate B L p q : ℝ) * (second B L m μ K κ).payoff (payTwo B L K u) q -
        c * ∑ q, (rate B L p q : ℝ) * (first B L m μ K).payoff (payOne B K) q := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [expected]
    ring
  rw [e1] at h1
  rw [e2] at h2
  change (∑ q, (rate B L p q : ℝ) + (first B L m μ K).kill p) * _ =
    ∑ q, (rate B L p q : ℝ) * _ + (first B L m μ K).kill p * _ at h1
  change (∑ q, (rate B L p q : ℝ) + (first B L m μ K).kill p) * _ =
    ∑ q, (rate B L p q : ℝ) * _ + (first B L m μ K).kill p * _ at h2
  rw [hs]
  simp only [expected]
  linear_combination h2 + c * h1

variable (heq : ∀ x : Contact d n, x ∈ innerContacts n (B : Set (Fin d → ℤ)) →
  glueSum (fun z a => (L z *ᵥ extend (L z) (cellVolt u z)) (Sum.inl a)) x +
    μ * m x * (u x - (κ x + c)) = 0)

include hL hm hμ heq in
/-- The equation of the extension of `u`. -/
theorem volt_eqn {p : State n b N B} (hp : p ∈ (first B L m μ K).cont) (h : ¬Loose B L p) :
    ∑ q, (rate B L p q : ℝ) * (volt B L u p - volt B L u q) +
      (first B L m μ K).kill p * (volt B L u p - (mean B κ p + c)) = 0 := by
  have hv : ∀ z : B, (fun a => volt B L u (vtx B z a)) = extend (L z.1) (cellVolt u z.1) :=
    fun z => funext (volt_vtx hL z)
  rcases p with x | ⟨z, i⟩
  · have hk : ((first B L m μ K).kill (.inl x) : ℝ) = μ * m x.1 :=
      Real.coe_toNNReal _ (mul_pos hμ (hm _)).le
    rw [sum_rate_mul_terminal B L hL _ x hp
      (fun z a => (L z *ᵥ extend (L z) (cellVolt u z)) (Sum.inl a)) (fun z a => by rw [hv]), hk]
    exact heq x.1 hp
  · have hg : Grounded (L z.1) (Sum.inr i) := not_not.1 h
    have hk : (first B L m μ K).kill (.inr (z, i)) = 0 := ite_eq_left hg
    rw [sum_rate_mul_node B L hL, hv, hk, NNReal.coe_zero, zero_mul, add_zero]
    exact (isNodeExtension_extend (hL z.1) _).eq_zero i

include hL hm hμ hκ heq in
/-- The equation of `w`. -/
theorem diff_eqn {p : State n b N B} (hp : p ∈ (first B L m μ K).cont) :
    ∑ q, (rate B L p q : ℝ) * (diff B L m μ K κ c u p - diff B L m μ K κ c u q) +
      (first B L m μ K).kill p * diff B L m μ K κ c u p = 0 := by
  by_cases h : Loose B L p
  · have h0 : diff B L m μ K κ c u p = 0 := ite_eq_left h
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hr : rate B L p q = 0
    · rw [hr, NNReal.coe_zero, zero_mul]
    · have h1 : diff B L m μ K κ c u q = 0 := ite_eq_left ((loose_iff_of_rate B L hr).1 h)
      rw [h1, sub_zero, mul_zero]
  have hd : ∀ q, ¬Loose B L q →
      diff B L m μ K κ c u q = volt B L u q - expected B L m μ K κ c u q :=
    fun q hq => ite_eq_right hq
  have h1 : ∑ q, (rate B L p q : ℝ) * (diff B L m μ K κ c u p - diff B L m μ K κ c u q) =
      ∑ q, (rate B L p q : ℝ) * (volt B L u p - volt B L u q) -
        ∑ q, (rate B L p q : ℝ) *
          (expected B L m μ K κ c u p - expected B L m μ K κ c u q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hr : rate B L p q = 0
    · simp [hr]
    · rw [hd p h, hd q (mt (loose_iff_of_rate B L hr).2 h)]
      ring
  rw [h1, hd p h]
  linear_combination volt_eqn (K := K) hL hm hμ heq hp h -
    expected_eqn (K := K) (c := c) (u := u) hL hm hμ hκ hp

include hL hm hμ hκ heq in
/-- The maximum principle for `w`. -/
theorem abs_diff_le (hu : ∀ x, |u x| ≤ 1) (p : State n b N B) :
    |diff B L m μ K κ c u p| ≤ 1 := by
  have key : ∀ σ : ℝ, |σ| = 1 → σ * diff B L m μ K κ c u p - 1 ≤ 0 := fun σ hσ => by
    refine (first B L m μ K).max_principle (fun q => σ * diff B L m μ K κ c u q - 1)
      (fun q hq => ?_) (fun q hq => ?_) p
    · have hc : q ∉ (first B L m μ K).cont := fun hc =>
        hq ⟨hc, reaches_problem B L m μ K hL hm hμ _ q⟩
      refine sub_nonpos.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, hσ, one_mul]
      exact abs_diff_stopped hu hc
    · have h := diff_eqn hL hm hμ hκ heq (K := K) hq.1
      have e : ∑ r, (rate B L q r : ℝ) * (σ * diff B L m μ K κ c u r - 1) =
          (∑ r, (rate B L q r : ℝ)) * (σ * diff B L m μ K κ c u q - 1) -
            σ * ∑ r, (rate B L q r : ℝ) *
              (diff B L m μ K κ c u q - diff B L m μ K κ c u r) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      change (∑ r, (rate B L q r : ℝ) + (first B L m μ K).kill q) * _ ≤
        ∑ r, (rate B L q r : ℝ) * _
      rw [e, eq_neg_of_add_eq_zero_left h]
      have h0 : (0 : ℝ) ≤ (first B L m μ K).kill q := NNReal.coe_nonneg _
      linear_combination h0
  have h1 := key 1 abs_one
  have h2 := key (-1) (by rw [abs_neg, abs_one])
  exact abs_le.2 ⟨by linarith, by linarith⟩

include hL in
theorem abs_volt_le (hu : ∀ x, |u x| ≤ 1) (p : State n b N B) : |volt B L u p| ≤ 1 := by
  rcases p with x | s
  exacts [hu x.1, abs_extend_le (hL s.1.1) (fun _ => hu _) _]

include hL hm hμ in
/-- `z̃ + w` is an extension of `u` on every cell. -/
theorem isNodeExtension_cell (z : B) :
    IsNodeExtension (L z.1) (cellVolt u z.1) fun a =>
      expected B L m μ K κ c u (vtx B z a) + diff B L m μ K κ c u (vtx B z a) := by
  set fh : RefinedVertex d n b N → ℝ := fun a =>
    expected B L m μ K κ c u (vtx B z a) + diff B L m μ K κ c u (vtx B z a) with hfh
  have hg : ∀ a, Grounded (L z.1) a → fh a = extend (L z.1) (cellVolt u z.1) a := fun a ha => by
    have h : ¬Loose B L (vtx B z a) := fun h => (loose_vtx B L z a).1 h ha
    change expected B L m μ K κ c u (vtx B z a) + diff B L m μ K κ c u (vtx B z a) = _
    rw [diff, ite_eq_right h, volt_vtx hL, add_sub_cancel]
  have hl : ∀ a, ¬Grounded (L z.1) a → fh a = c := fun a ha => by
    have h : Loose B L (vtx B z a) := (loose_vtx B L z a).2 ha
    change expected B L m μ K κ c u (vtx B z a) + diff B L m μ K κ c u (vtx B z a) = _
    rw [diff, ite_eq_left h, expected_loose hL hm hμ h, add_zero]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [hg _ (grounded_terminal x)]
    exact (isNodeExtension_extend (hL z.1) _).eq_terminal x
  change ∑ q, L z.1 (Sum.inr y) q * fh q = 0
  by_cases hy : Grounded (L z.1) (Sum.inr y)
  · have h1 : ∀ q ∈ Finset.univ, L z.1 (Sum.inr y) q * fh q =
        L z.1 (Sum.inr y) q * extend (L z.1) (cellVolt u z.1) q := fun q _ => by
      by_cases hq : Grounded (L z.1) q
      · rw [hg q hq]
      · rw [(eq_zero_of_grounded (hL z.1) hq hy).2, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl h1]
    exact (isNodeExtension_extend (hL z.1) (cellVolt u z.1)).eq_zero y
  · have h1 : ∀ q ∈ Finset.univ, L z.1 (Sum.inr y) q * fh q = L z.1 (Sum.inr y) q * c :=
      fun q _ => by
        by_cases hq : Grounded (L z.1) q
        · rw [(eq_zero_of_grounded (hL z.1) hy hq).1, zero_mul, zero_mul]
        · rw [hl q hq]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, (hL z.1).row_sum, zero_mul]

include hL hm hμ hκ in
/-- The energy of `u` on a cell all of whose states are continuing. -/
theorem energy_le (hu : ∀ x, |u x| ≤ 1) (hc : |c| ≤ 1) (z : B)
    (hz : ∀ a, vtx B z a ∈ (first B L m μ K).cont) :
    energy (elim (L z.1)) (cellVolt u z.1) ≤
      8 * ∑ a, ((first B L m μ K).entropy (vtx B z a) +
          (second B L m μ K κ).entropy (vtx B z a)) +
        2 * energy (L z.1) (fun a => diff B L m μ K κ c u (vtx B z a)) := by
  have h1 : ∀ i : Label B K, |payOne B K i| ≤ 1 := by
    rintro (i | j)
    · simp [payOne]
    · cases j <;> simp [payOne]
  have h2 : ∀ i : Label B K, |payTwo B L K u i| ≤ 1 := by
    rintro ((s | j) | j)
    · change |volt B L u (.inr s.1)| ≤ 1
      exact abs_volt_le hL hu _
    · simp [payTwo]
    · cases j <;> simp [payTwo]
  have hr : ∀ a a', a ≠ a' → -L z.1 a a' ≤ (rate B L (vtx B z a) (vtx B z a') : ℝ) :=
    fun a a' h => (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_rate B L z h))
  have h := ExitData.energy_le_entropy (isRegular_first hL hm hμ (K := K))
    (isRegular_second hL hm hμ hκ (K := K)) (hL z.1) (vtx_injective B z) hz hz hr hr h1 h2 hc
  rw [energy_extension (hL z.1) (isNodeExtension_cell (m := m) (μ := μ) (K := K) (κ := κ)
    (c := c) (u := u) hL hm hμ z)]
  have h3 := energy_add_le (hL z.1) (fun a => expected B L m μ K κ c u (vtx B z a))
    (fun a => diff B L m μ K κ c u (vtx B z a))
  refine h3.trans ?_
  change energy (L z.1) (fun a => expected B L m μ K κ c u (vtx B z a)) ≤ _ at h
  linarith only [h]

/-! ## The difference on the contacts and on the nodes of all cells -/

variable (B L m μ K)

open Classical in
/-- `w` on the terminals. -/
noncomputable def diffContact (κ : Contact d n → ℝ) (c : ℝ) (u : Contact d n → ℝ)
    (x : Contact d n) : ℝ :=
  if h : x ∈ boxContacts n B then diff B L m μ K κ c u (.inl ⟨x, h⟩) else 0

open Classical in
/-- `w` on the nodes of the cells. -/
noncomputable def diffNode (κ : Contact d n → ℝ) (c : ℝ) (u : Contact d n → ℝ)
    (z : Fin d → ℤ) (i : InnerNode d b N) : ℝ :=
  if h : z ∈ B then diff B L m μ K κ c u (.inr (⟨z, h⟩, i)) else 0

variable {B L m μ K}

theorem elim_diff (z : B) :
    Sum.elim (cellVolt (diffContact B L m μ K κ c u) z.1) (diffNode B L m μ K κ c u z.1) =
      fun a => diff B L m μ K κ c u (vtx B z a) := by
  funext a
  rcases a with a | i
  · exact dite_eq_left (mem_boxContacts.2 ⟨z.1, z.2, a, rfl⟩)
  · exact dite_eq_left z.2

include hL hm hμ hκ heq in
theorem diffNode_eqn (z : B) (i : InnerNode d b N) (hi : (z, i) ∉ K) :
    (L z.1 *ᵥ Sum.elim (cellVolt (diffContact B L m μ K κ c u) z.1)
      (diffNode B L m μ K κ c u z.1)) (Sum.inr i) = 0 := by
  rw [elim_diff, ← sum_rate_mul_node B L hL (diff B L m μ K κ c u)]
  have h := diff_eqn hL hm hμ hκ heq (K := K) (show (.inr (z, i)) ∈ (first B L m μ K).cont from hi)
  have h0 : ((first B L m μ K).kill (.inr (z, i)) : ℝ) *
      diff B L m μ K κ c u (.inr (z, i)) = 0 := by
    by_cases hg : Grounded (L z.1) (Sum.inr i)
    · have hk : (first B L m μ K).kill (.inr (z, i)) = 0 := ite_eq_left hg
      rw [hk, NNReal.coe_zero, zero_mul]
    · have h1 : diff B L m μ K κ c u (.inr (z, i)) = 0 := ite_eq_left hg
      rw [h1, mul_zero]
  rwa [h0, add_zero] at h

include hL hm hμ hκ heq in
theorem diffContact_eqn (x : Contact d n) (hx : x ∈ innerContacts n (B : Set (Fin d → ℤ))) :
    glueSum (fun z a => (L z *ᵥ Sum.elim (cellVolt (diffContact B L m μ K κ c u) z)
      (diffNode B L m μ K κ c u z)) (Sum.inl a)) x +
      μ * m x * diffContact B L m μ K κ c u x = 0 := by
  have hb : x ∈ boxContacts n B := mem_boxContacts_of_inner hx
  have h := diff_eqn hL hm hμ hκ heq (K := K)
    (show (.inl ⟨x, hb⟩) ∈ (first B L m μ K).cont from hx)
  have hk : ((first B L m μ K).kill (.inl ⟨x, hb⟩) : ℝ) = μ * m x :=
    Real.coe_toNNReal _ (mul_pos hμ (hm _)).le
  have hw : diffContact B L m μ K κ c u x = diff B L m μ K κ c u (.inl ⟨x, hb⟩) := dite_eq_left hb
  rw [hw, ← hk, ← sum_rate_mul_terminal B L hL (diff B L m μ K κ c u) ⟨x, hb⟩ hx
    (fun z a => (L z *ᵥ Sum.elim (cellVolt (diffContact B L m μ K κ c u) z)
      (diffNode B L m μ K κ c u z)) (Sum.inl a)) (fun z a => by rw [elim_diff])]
  exact h

end HDHC.ExtF.LocalEnergyNodes
