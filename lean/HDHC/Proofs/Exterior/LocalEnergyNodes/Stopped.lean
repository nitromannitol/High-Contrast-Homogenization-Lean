module

public import HDHC.Proofs.Exterior.BoxExit
public import HDHC.Proofs.Exterior.ExitEntropy
public import HDHC.Proofs.Exterior.LocalEnergyNodes.Extension
public import HDHC.Proofs.Walk.GlobalNetwork.Glue

/-!
# The stopped problem for networks with nodes

The terminals of the cells of a box and the new nodes of each cell form one finite chain. It is
stopped at the nodes of a set `K` and at the terminals that do not lie in two cells of the box, and
killed at the rate `μ m` at the other terminals. The nodes of a component without a terminal are
killed at the rate one, so that the set of continuing states does not depend on the sample, and in
`K` they stop with the law of the killing, so that all laws are constant on them.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination
open scoped Classical

variable {d n b N : ℕ} (B : Finset (Fin d → ℤ))

/-- The states: the terminals of the cells of `B` and, for each cell, its new nodes. -/
abbrev State (n b N : ℕ) (B : Finset (Fin d → ℤ)) := boxContacts n B ⊕ (B × InnerNode d b N)

/-- The state of a terminal or node of the cell `z`. -/
noncomputable def vtx (z : B) : RefinedVertex d n b N → State n b N B :=
  Sum.map (fun a => ⟨glue z.1 a, mem_boxContacts.2 ⟨z.1, z.2, a, rfl⟩⟩) (fun i => (z, i))

theorem vtx_injective (z : B) : Function.Injective (vtx (n := n) (b := b) (N := N) B z) :=
  Function.Injective.sumMap (fun _ _ h => W3.glue_injective z.1 (congrArg Subtype.val h))
    fun _ _ h => (Prod.mk.inj h).2

variable (L : (Fin d → ℤ) → RefinedMap d n b N)

open Classical in
/-- The rates of the joined network of the cells of `B`. -/
noncomputable def rate (p q : State n b N B) : ℝ≥0 :=
  ∑ z : B, ∑ a, ∑ a',
    if vtx B z a = p ∧ vtx B z a' = q ∧ a ≠ a' then (-L z.1 a a').toNNReal else 0

open Classical in
/-- The operator of the joined network is the sum of the maps of the cells. -/
theorem sum_rate_mul (hL : ∀ z, IsNetwork (L z)) (v : State n b N B → ℝ) (p : State n b N B) :
    ∑ q, (rate B L p q : ℝ) * (v p - v q) =
      ∑ z : B, ∑ a, if vtx B z a = p then (L z.1 *ᵥ fun a' => v (vtx B z a')) a else 0 := by
  simp only [rate, NNReal.coe_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  split
  next h =>
    have h1 : ∀ a', ∑ q, ((if vtx B z a = p ∧ vtx B z a' = q ∧ a ≠ a'
        then (-L z.1 a a').toNNReal else 0 : ℝ≥0) : ℝ) * (v p - v q) =
        L z.1 a a' * v (vtx B z a') - L z.1 a a' * v p := by
      intro a'
      rw [Finset.sum_eq_single (vtx B z a')]
      · by_cases ha : a = a'
        · subst ha
          rw [ite_eq_right (fun h' => h'.2.2 rfl), NNReal.coe_zero, zero_mul, h, sub_self]
        · rw [ite_eq_left ⟨h, rfl, ha⟩,
            Real.coe_toNNReal _ (neg_nonneg.2 ((hL z.1).offDiag_nonpos a a' ha))]
          ring
      · intro q _ hq
        rw [ite_eq_right (fun h' => hq h'.2.1.symm), NNReal.coe_zero, zero_mul]
      · simp
    rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_sub_distrib, ← Finset.sum_mul,
      (hL z.1).row_sum, zero_mul, sub_zero]
    rfl
  next h =>
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right (fun h' => h h'.1), NNReal.coe_zero, zero_mul]

theorem sum_rate_mul_node (hL : ∀ z, IsNetwork (L z)) (v : State n b N B → ℝ) (z : B)
    (i : InnerNode d b N) :
    ∑ q, (rate B L (.inr (z, i)) q : ℝ) * (v (.inr (z, i)) - v q) =
      (L z.1 *ᵥ fun a => v (vtx B z a)) (Sum.inr i) := by
  classical
  rw [sum_rate_mul B L hL, Finset.sum_eq_single z, Finset.sum_eq_single (Sum.inr i)]
  · exact ite_eq_left rfl
  · rintro (a | j) _ h
    · exact ite_eq_right fun e => Sum.inl_ne_inr e
    · exact ite_eq_right fun e => h (congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj e)).2)
  · simp
  · intro z' _ hz
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun e => ?_
    rcases a with a | j
    · exact Sum.inl_ne_inr e
    · exact hz (Prod.mk.inj (Sum.inr.inj e)).1
  · simp

/-- At a terminal that lies in two cells of `B` the operator is the glued sum. -/
theorem sum_rate_mul_terminal (hL : ∀ z, IsNetwork (L z)) (v : State n b N B → ℝ)
    (x : boxContacts n B) (hx : x.1 ∈ innerContacts n (B : Set (Fin d → ℤ)))
    (f : (Fin d → ℤ) → Terminal d n → ℝ)
    (hf : ∀ z : B, ∀ a, f z.1 a = (L z.1 *ᵥ fun a' => v (vtx B z a')) (Sum.inl a)) :
    ∑ q, (rate B L (.inl x) q : ℝ) * (v (.inl x) - v q) = glueSum f x.1 := by
  classical
  rw [sum_rate_mul B L hL, glueSum, tsum_eq_sum (s := B), ← Finset.sum_coe_sort B]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_sum_type]
    have h0 : ∑ i : InnerNode d b N, (if vtx B z (Sum.inr i) = .inl x then
        (L z.1 *ᵥ fun a' => v (vtx B z a')) (Sum.inr i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right fun e => Sum.inr_ne_inl e
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : vtx (b := b) (N := N) B z (Sum.inl a) = .inl x ↔ glue z.1 a = x.1 :=
      ⟨fun e => congrArg Subtype.val (Sum.inl.inj e), fun e => congrArg Sum.inl (Subtype.ext e)⟩
    rw [hf]
    exact if_congr h1 rfl rfl
  · intro z hz
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun e => hz (hx z a e)

/-! ## The stopped problem -/

/-- A node of a component without a terminal. -/
def Loose : State n b N B → Prop :=
  Sum.elim (fun _ => False) fun s => ¬Grounded (L s.1.1) (Sum.inr s.2)

theorem loose_vtx (z : B) (a : RefinedVertex d n b N) :
    Loose B L (vtx B z a) ↔ ¬Grounded (L z.1) a := by
  rcases a with a | i
  · exact iff_of_false not_false (not_not.2 (grounded_terminal a))
  · exact Iff.rfl

theorem ne_of_neg (hL : ∀ z, IsNetwork (L z)) {z : Fin d → ℤ} {a a' : RefinedVertex d n b N}
    (h : L z a a' < 0) : a ≠ a' := by
  classical
  rintro rfl
  have h1 : ∑ q, L z a q ≤ ∑ q, if q = a then L z a a else 0 :=
    Finset.sum_le_sum fun q _ => by
      split
      next e => rw [e]
      next e => exact (hL z).offDiag_nonpos a q (Ne.symm e)
  rw [(hL z).row_sum, Finset.sum_ite_eq' Finset.univ a fun _ => L z a a,
    ite_eq_left (Finset.mem_univ a)] at h1
  linarith

theorem le_rate (z : B) {a a' : RefinedVertex d n b N} (h : a ≠ a') :
    (-L z.1 a a').toNNReal ≤ rate B L (vtx B z a) (vtx B z a') := by
  classical
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ z))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a'))
  rw [ite_eq_left ⟨rfl, rfl, h⟩]

/-- There are no rates between the loose states and the others. -/
theorem loose_iff_of_rate {p q : State n b N B} (h : rate B L p q ≠ 0) :
    Loose B L p ↔ Loose B L q := by
  classical
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨a', -, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  by_cases e : vtx B z a = p ∧ vtx B z a' = q ∧ a ≠ a'
  swap
  · exact absurd (ite_eq_right e) ha'
  rw [ite_eq_left e] at ha'
  obtain ⟨rfl, rfl, -⟩ := e
  have h1 : L z.1 a a' < 0 := neg_pos.1 (Real.toNNReal_pos.1 (pos_iff_ne_zero.2 ha'))
  have h2 : Grounded (L z.1) a ↔ Grounded (L z.1) a' :=
    ⟨fun ⟨x, hx⟩ => ⟨x, .head (Or.inr h1) hx⟩, fun ⟨x, hx⟩ => ⟨x, .head (Or.inl h1) hx⟩⟩
  rw [loose_vtx, loose_vtx, h2]

/-- The labels: the stopping nodes, one label for the exterior, and the two killing labels. -/
abbrev Label (K : Finset (B × InnerNode d b N)) := (K ⊕ Unit) ⊕ Bool

variable (m : Contact d n → ℝ) (μ : ℝ) (K : Finset (B × InnerNode d b N))

/-- The sum of a function that is zero except at one point, for any way of deciding equality. -/
theorem sum_ite_at {ι : Type*} [Fintype ι] (l : ι) (a : ι → ℝ) {_ : ∀ x, Decidable (x = l)} :
    (∑ x, if x = l then a x else 0) = a l :=
  (Finset.sum_eq_single l (fun _ _ h => ite_eq_right h)
    fun h => absurd (Finset.mem_univ l) h).trans (ite_eq_left rfl)

open Classical in
/-- The stopped problem with the killing law `k`. -/
noncomputable def problem (k : State n b N B → Bool → ℝ) :
    ExitData (State n b N B) (Label B K) where
  cont := {p | Sum.elim (fun x => x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))) (fun s => s ∉ K) p}
  rate := rate B L
  kill := Sum.elim (fun x => (μ * m x.1).toNNReal)
    fun s => if Grounded (L s.1.1) (Sum.inr s.2) then 0 else 1
  stop p i :=
    if Loose B L p then Sum.elim (fun _ => 0) (k p) i
    else if i = .inl (Sum.elim (fun _ => .inr ())
      (fun s => if h : s ∈ K then .inl ⟨s, h⟩ else .inr ()) p) then 1 else 0
  killLaw p i := Sum.elim (fun _ => 0) (k p) i
  dflt i := if i = .inr true then 1 else 0

theorem reaches_problem (hL : ∀ z, IsNetwork (L z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    (k : State n b N B → Bool → ℝ) (p : State n b N B) : (problem B L m μ K k).Reaches p := by
  classical
  set E := problem B L m μ K k with hE
  have hterm : ∀ x : boxContacts n B, E.Reaches (.inl x) := fun x => by
    by_cases hx : (.inl x : State n b N B) ∈ E.cont
    · exact ⟨_, .refl, .inr (Real.toNNReal_pos.2 (mul_pos hμ (hm _)))⟩
    · exact ⟨_, .refl, .inl hx⟩
  rcases p with x | ⟨z, i⟩
  · exact hterm x
  by_cases hg : Grounded (L z.1) (Sum.inr i)
  swap
  · refine ⟨_, .refl, .inr ?_⟩
    change 0 < if Grounded (L z.1) (Sum.inr i) then (0 : ℝ≥0) else 1
    rw [ite_eq_right hg]
    exact one_pos
  obtain ⟨x, hx⟩ := exists_path (hL z.1) hg
  have key : ∀ a, Relation.ReflTransGen (fun a a' => L z.1 a a' < 0) a (Sum.inl x) →
      E.Reaches (vtx B z a) := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact hterm _
    | @head a a' hstep _ ih =>
      by_cases hc : vtx B z a ∈ E.cont
      swap
      · exact ⟨_, .refl, .inl hc⟩
      have hr : 0 < E.rate (vtx B z a) (vtx B z a') :=
        (Real.toNNReal_pos.2 (neg_pos.2 hstep)).trans_le (le_rate B L z (ne_of_neg L hL hstep))
      obtain ⟨y, hy, hend⟩ := ih
      exact ⟨y, .head ⟨hc, hr⟩ hy, hend⟩
  exact key _ hx

variable {B L m μ K}

theorem isRegular_problem (hL : ∀ z, IsNetwork (L z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    {k : State n b N B → Bool → ℝ} (hk : ∀ p, IsProbVector (k p)) :
    (problem B L m μ K k).IsRegular := by
  classical
  have hk' : ∀ p, IsProbVector (fun i : Label B K => Sum.elim (fun _ => 0) (k p) i) := fun p => by
    refine ⟨fun i => ?_, ?_⟩
    · rcases i with i | j
      exacts [le_rfl, (hk p).1 j]
    · rw [Fintype.sum_sum_type]
      simpa using (hk p).2
  have hδ : ∀ l : Label B K, IsProbVector (fun i => if i = l then (1 : ℝ) else 0) := fun l => by
    refine ⟨fun i => by positivity, ?_⟩
    exact sum_ite_at l fun _ => 1
  refine ⟨fun p => ?_, hk', hδ _, fun p _ => reaches_problem B L m μ K hL hm hμ k p⟩
  by_cases h : Loose B L p
  · simpa only [problem, ite_eq_left h] using hk' p
  · simpa only [problem, ite_eq_right h] using hδ _

/-- On the loose states all laws are the law of the killing. -/
theorem law_loose (hL : ∀ z, IsNetwork (L z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    {k : State n b N B → Bool → ℝ} {k₀ : Bool → ℝ} (hk : ∀ p, Loose B L p → k p = k₀)
    {p : State n b N B} (hp : Loose B L p) :
    (problem B L m μ K k).law p = Sum.elim (fun _ => 0) k₀ := by
  classical
  set E := problem B L m μ K k with hE
  set v : Label B K → ℝ := Sum.elim (fun _ => 0) k₀ with hv
  have hkl : ∀ x, Loose B L x → E.killLaw x = v := fun x hx => by
    funext i
    change Sum.elim (fun _ => (0 : ℝ)) (k x) i = v i
    rw [hk x hx]
  have hsol : E.IsSolution fun x => if Loose B L x then v else E.law x := by
    refine ⟨fun x hx => ?_, fun x _ h => absurd (reaches_problem B L m μ K hL hm hμ k x) h,
      fun x hx hr i => ?_⟩
    · split
      next h =>
        funext i
        change v i = if Loose B L x then Sum.elim (fun _ => (0 : ℝ)) (k x) i else _
        rw [ite_eq_left h, hk x h]
      next h => exact E.isSolution_law.stopped x hx
    by_cases h : Loose B L x
    · have h1 : ∀ y, (E.rate x y : ℝ) * (if Loose B L y then v else E.law y) i =
          (E.rate x y : ℝ) * v i := fun y => by
        by_cases h0 : E.rate x y = 0
        · rw [h0, NNReal.coe_zero, zero_mul, zero_mul]
        · rw [ite_eq_left ((loose_iff_of_rate B L h0).1 h)]
      rw [ite_eq_left h, Finset.sum_congr rfl fun y _ => h1 y, hkl x h, ExitData.total,
        add_mul, Finset.sum_mul]
    · have h1 : ∀ y, (E.rate x y : ℝ) * (if Loose B L y then v else E.law y) i =
          (E.rate x y : ℝ) * E.law y i := fun y => by
        by_cases h0 : E.rate x y = 0
        · rw [h0, NNReal.coe_zero, zero_mul, zero_mul]
        · rw [ite_eq_right (mt (loose_iff_of_rate B L h0).2 h)]
      rw [ite_eq_right h, Finset.sum_congr rfl fun y _ => h1 y]
      exact E.isSolution_law.eqn x hx hr i
  rw [← hsol.eq_law]
  exact ite_eq_left hp

end HDHC.ExtF.LocalEnergyNodes
