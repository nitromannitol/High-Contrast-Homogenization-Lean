module

public import HDHC.Proofs.Exterior.LocalEnergyNodes.Difference
public import HDHC.Proofs.Exterior.LocalEnergyRobin.EntropySum

/-!
# The sum of the entropy densities over the old and the new nodes

The entropy densities of a stopped problem are summed against the equilibrium function of a smaller
plate, extended to the new nodes for the transposed networks. At a new node the extended function
has no charge, and it vanishes at the stopping nodes and at the loose nodes. So the sum is at most
the logarithm of the number of labels times the sum of the energy of the plate and of the killing.
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination
open scoped Classical

/-! ## Values of the extension -/

section Extension

variable {X Y : Type*} [Fintype X] [Fintype Y] {T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ}

omit [Fintype X] [Fintype Y] in
/-- Grounding does not see the direction of the rates. -/
theorem grounded_transpose (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (p : X ⊕ Y) :
    Grounded Tᵀ p ↔ Grounded T p := by
  have h : Relation.SymmGen (fun a b => Tᵀ a b < 0) = Relation.SymmGen (fun a b => T a b < 0) := by
    funext a b
    exact propext or_comm
  change (∃ x, Relation.ReflTransGen (Relation.SymmGen fun a b => Tᵀ a b < 0) p (Sum.inl x)) ↔
    ∃ x, Relation.ReflTransGen (Relation.SymmGen fun a b => T a b < 0) p (Sum.inl x)
  rw [h]

theorem extend_zero : extend T (0 : X → ℝ) = 0 := by
  funext p
  simp [extend, restrict, mulVec_zero]

theorem extend_one (hT : IsNetwork T) {p : X ⊕ Y} (hp : Grounded T p) :
    extend T (fun _ => 1) p = 1 := by
  have : Nonempty X := hp.nonempty
  have hg : IsNodeExtension T (fun _ : X => (1 : ℝ)) (restrict T fun _ => 1) := by
    refine ⟨fun x => restrict_inl _ x, fun y => ?_⟩
    change (T *ᵥ restrict T fun _ => (1 : ℝ)) (Sum.inr y) = 0
    have h1 : (T *ᵥ fun _ => (1 : ℝ)) (Sum.inr y) = 0 := by
      simp only [mulVec, dotProduct, mul_one, hT.row_sum]
    rw [mulVec_restrict hT, h1, ite_self]
  have he := isNodeExtension_extend hT (fun _ : X => (1 : ℝ))
  have key : ∀ u v : X ⊕ Y → ℝ, IsNodeExtension T (fun _ : X => (1 : ℝ)) u →
      IsNodeExtension T (fun _ : X => (1 : ℝ)) v → (∀ q, ¬Grounded T q → u q = v q) →
      u p ≤ v p := by
    intro u v hu hv h0
    have h : IsNodeExtension T (0 : X → ℝ) (u - v) := by
      refine ⟨fun x => ?_, fun y => ?_⟩
      · rw [Pi.sub_apply, hu.eq_terminal, hv.eq_terminal, sub_self, Pi.zero_apply]
      · change (T *ᵥ (u - v)) (Sum.inr y) = 0
        have eu : (T *ᵥ u) (Sum.inr y) = 0 := hu.eq_zero y
        have ev : (T *ᵥ v) (Sum.inr y) = 0 := hv.eq_zero y
        rw [mulVec_sub, Pi.sub_apply, eu, ev, sub_zero]
    have h1 := le_of_extension hT h (r := 0) (fun _ => le_rfl)
      (fun q hq => by rw [Pi.sub_apply, h0 q hq, sub_self]) p
    exact sub_nonpos.1 h1
  have h0 : ∀ q, ¬Grounded T q → extend T (fun _ => 1) q = restrict T (fun _ => 1) q :=
    fun q hq => by rw [extend, restrict, restrict, ite_eq_right hq, ite_eq_right hq]
  refine (le_antisymm (key _ _ he hg h0) (key _ _ hg he fun q hq => (h0 q hq).symm)).trans ?_
  exact ite_eq_left hp

theorem extend_nonneg (hT : IsNetwork T) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (p : X ⊕ Y) :
    0 ≤ extend T f p := by
  by_cases hp : Grounded T p
  swap
  · rw [extend, restrict, ite_eq_right hp]
  have : Nonempty X := hp.nonempty
  have he := isNodeExtension_extend hT f
  have h : IsNodeExtension T (-f) (-extend T f) := by
    refine ⟨fun x => ?_, fun y => ?_⟩
    · rw [Pi.neg_apply, he.eq_terminal, Pi.neg_apply]
    · change (T *ᵥ -extend T f) (Sum.inr y) = 0
      have e : (T *ᵥ extend T f) (Sum.inr y) = 0 := he.eq_zero y
      rw [mulVec_neg, Pi.neg_apply, e, neg_zero]
  have h1 := le_of_extension hT h (r := 0) (fun x => neg_nonpos.2 (hf x))
    (fun q hq => by rw [Pi.neg_apply, extend, restrict, ite_eq_right hq, neg_zero]) p
  exact neg_nonpos.1 h1

end Extension

/-! ## The reversed rates -/

variable {d n b N : ℕ} {B : Finset (Fin d → ℤ)} {L : (Fin d → ℤ) → RefinedMap d n b N}

theorem rate_transpose (p q : State n b N B) :
    rate B (fun z => (L z)ᵀ) p q = rate B L q p := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  exact if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ rfl rfl

/-- The total rate out of a state is the sum of the diagonal entries. -/
theorem sum_rate (hL : ∀ z, IsNetwork (L z)) (p : State n b N B) :
    ∑ q, (rate B L p q : ℝ) = ∑ z : B, ∑ a, if vtx B z a = p then L z.1 a a else 0 := by
  have h0 : rate B L p p = 0 :=
    Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ =>
      ite_eq_right fun h => h.2.2 (vtx_injective B z (h.1.trans h.2.1.symm))
  have h := sum_rate_mul B L hL (fun q => if q = p then (1 : ℝ) else 0) p
  have h1 : ∑ q, (rate B L p q : ℝ) *
      ((if p = p then (1 : ℝ) else 0) - if q = p then (1 : ℝ) else 0) =
      ∑ q, (rate B L p q : ℝ) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q = p
    · rw [hq, h0, NNReal.coe_zero, zero_mul]
    · rw [ite_eq_left rfl, ite_eq_right hq, sub_zero, mul_one]
  rw [h1] at h
  refine h.trans (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => ?_)
  split
  next ha =>
    refine (Finset.sum_eq_single a (fun a' _ ha' => ?_) fun ha' =>
      absurd (Finset.mem_univ a) ha').trans ?_
    · dsimp only
      rw [ite_eq_right fun e => ha' (vtx_injective B z (e.trans ha.symm)), mul_zero]
    · dsimp only
      rw [ite_eq_left ha, mul_one]
  next => rfl

/-- The charge of `h` is the current of `h` for the transposed networks. -/
theorem sum_charge (hL : ∀ z, IsNetwork (L z)) (h : State n b N B → ℝ) (p : State n b N B) :
    ∑ q, h q * (rate B L q p : ℝ) - h p * ∑ q, (rate B L p q : ℝ) =
      -∑ q, (rate B (fun z => (L z)ᵀ) p q : ℝ) * (h p - h q) := by
  have e : ∑ q, (rate B L p q : ℝ) = ∑ q, (rate B (fun z => (L z)ᵀ) p q : ℝ) := by
    rw [sum_rate hL, sum_rate (L := fun z => (L z)ᵀ) fun z => (hL z).transpose]
    rfl
  rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [rate_transpose]
  ring

/-! ## The extended plate function -/

variable {A : (Fin d → ℤ) → CellMap d n} {B₁ B₂ : Finset (Fin d → ℤ)} {𝔥 : Contact d n → ℝ}

/-- The plate function vanishes on the cells outside the larger plate. -/
theorem cellVolt_plate_eq_zero (heq : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) B₂ 𝔥)
    {z : Fin d → ℤ} (hz : z ∉ B₂) : cellVolt 𝔥 z = 0 :=
  funext fun a => heq.zero _ fun h => hz (h z a rfl)

theorem plate_mem_unit (hL : ∀ z, IsNetwork (L z)) (hu : ∀ x, 0 ≤ 𝔥 x ∧ 𝔥 x ≤ 1)
    (p : State n b N B) :
    0 ≤ volt B (fun z => (L z)ᵀ) 𝔥 p ∧ volt B (fun z => (L z)ᵀ) 𝔥 p ≤ 1 := by
  rcases p with x | s
  · exact hu x.1
  have hT := (hL s.1.1).transpose
  refine ⟨extend_nonneg hT (fun a => (hu _).1) _, (le_abs_self _).trans ?_⟩
  exact abs_extend_le hT (fun a => abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (hu _).1, (hu _).2⟩)
    _

/-- The extended plate function has no charge except on the zero plate. -/
theorem plate_charge_le (hL : ∀ z, IsNetwork (L z)) (hA : ∀ z, IsNetwork (A z))
    (hAL : ∀ z, elim (L z) = A z) (h2 : B₂ ⊆ B)
    (hbox : contactsOf n (B₂ : Set (Fin d → ℤ)) ⊆ innerContacts n (B : Set (Fin d → ℤ)))
    (heq : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) B₂ 𝔥) (p : State n b N B) :
    ∑ q, volt B (fun z => (L z)ᵀ) 𝔥 q * (rate B L q p : ℝ) -
        volt B (fun z => (L z)ᵀ) 𝔥 p * ∑ q, (rate B L p q : ℝ) ≤
      Sum.elim (fun x => outerCharge A 𝔥 x.1) (fun _ => 0) p := by
  have hLt : ∀ z, IsNetwork (L z)ᵀ := fun z => (hL z).transpose
  set h := volt B (fun z => (L z)ᵀ) 𝔥 with hh
  have hcell : ∀ z : B, (fun a => h (vtx B z a)) = extend (L z.1)ᵀ (cellVolt 𝔥 z.1) :=
    fun z => funext fun a => volt_vtx (L := fun z => (L z)ᵀ) (u := 𝔥) hLt z a
  rcases p with x | ⟨z, i⟩
  swap
  · rw [sum_charge hL, sum_rate_mul_node B (fun z => (L z)ᵀ) hLt, hcell,
      show ((L z.1)ᵀ *ᵥ extend (L z.1)ᵀ (cellVolt 𝔥 z.1)) (Sum.inr i) = 0 from
        (isNodeExtension_extend (hLt z.1) _).eq_zero i, neg_zero]
    exact le_rfl
  by_cases hx : x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))
  · have hf : ∀ z : B, ∀ a, ((A z.1)ᵀ *ᵥ cellVolt 𝔥 z.1) a =
        ((L z.1)ᵀ *ᵥ fun a' => h (vtx B z a')) (Sum.inl a) := fun z a => by
      rw [hcell, mulVec_inl_of_extension (hLt z.1) (isNodeExtension_extend (hLt z.1) _),
        elim_transpose (hL z.1), hAL]
    rw [sum_charge hL, sum_rate_mul_terminal B (fun z => (L z)ᵀ) hLt h x hx
      (fun z => (A z)ᵀ *ᵥ cellVolt 𝔥 z) hf,
      ← W3.op_globalNet (A := fun z => (A z)ᵀ) fun z => (hA z).transpose]
    exact le_max_right _ _
  have h0 : h (.inl x) = 0 := by
    refine heq.zero _ fun hx' => hx fun z a hz => h2 (hx' z a hz)
  rw [h0, zero_mul, sub_zero]
  change _ ≤ outerCharge A 𝔥 x.1
  refine (le_of_eq (Finset.sum_eq_zero fun q _ => ?_)).trans (le_max_left _ _)
  by_cases hr : rate B L q (.inl x) = 0
  · rw [hr, NNReal.coe_zero, mul_zero]
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨a', -, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  by_cases e : vtx B z a = q ∧ vtx B z a' = .inl x ∧ a ≠ a'
  swap
  · exact absurd (ite_eq_right e) ha'
  have hzB : z.1 ∉ B₂ := fun hzB => by
    obtain ⟨-, e2, -⟩ := e
    rcases a' with a' | j
    · exact hx (hbox ⟨z.1, hzB, a', congrArg Subtype.val (Sum.inl.inj e2)⟩)
    · exact Sum.inr_ne_inl e2
  have hq : h q = 0 := by
    rw [← e.1, congrFun (hcell z) a, cellVolt_plate_eq_zero heq hzB, extend_zero, Pi.zero_apply]
  rw [hq, zero_mul]

/-! ## The sum of the densities -/

variable {m : Contact d n → ℝ} {μ : ℝ} {K : Finset (B × InnerNode d b N)}
  {k : State n b N B → Bool → ℝ} {k₀ : Bool → ℝ}

/-- There is no entropy at the loose states. -/
theorem entropy_loose (hL : ∀ z, IsNetwork (L z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    (hk : ∀ p, Loose B L p → k p = k₀) {p : State n b N B} (hp : Loose B L p) :
    (problem B L m μ K k).entropy p = 0 := by
  set E := problem B L m μ K k with hE
  have hD : ∀ a : Label B K → ℝ, relEntropy a a = 0 := fun a =>
    Finset.sum_eq_zero fun i _ => by
      by_cases h : a i = 0 <;> simp [h]
  have hlaw : E.law p = Sum.elim (fun _ => 0) k₀ := law_loose hL hm hμ hk hp
  have hkl : E.killLaw p = E.law p := by
    rw [hlaw]
    funext i
    change Sum.elim (fun _ => (0 : ℝ)) (k p) i = _
    rw [hk p hp]
  have h1 : ∀ q, (E.rate p q : ℝ) * relEntropy (E.law q) (E.law p) = 0 := fun q => by
    by_cases h0 : E.rate p q = 0
    · rw [h0, NNReal.coe_zero, zero_mul]
    have hq : E.law q = Sum.elim (fun _ => 0) k₀ :=
      law_loose hL hm hμ hk ((loose_iff_of_rate B L h0).1 hp)
    rw [hq, hlaw, hD, mul_zero]
  rw [ExitData.entropy]
  split
  next => rw [Finset.sum_eq_zero fun q _ => h1 q, hkl, hD, mul_zero, add_zero]
  next => rfl

/-- The sum of the densities against the extended plate function. -/
theorem sum_plate_entropy_le (hd : 1 ≤ d) (hL : ∀ z, IsNetwork (L z))
    (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z)) (hAL : ∀ z, elim (L z) = A z)
    (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (hk : ∀ p, IsProbVector (k p))
    (h2 : B₂ ⊆ B)
    (hbox : contactsOf n (B₂ : Set (Fin d → ℤ)) ⊆ innerContacts n (B : Set (Fin d → ℤ)))
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    (heq : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) B₂ 𝔥) (hK : ∀ s ∈ K, s.1.1 ∉ B₂) :
    ∑ p, volt B (fun z => (L z)ᵀ) 𝔥 p * (problem B L m μ K k).entropy p ≤
      Real.log (K.card + 3) * ((∑' z : (B₂ : Set (Fin d → ℤ)), cellE A z.1 𝔥) +
        μ * ∑ z ∈ B₂, ∑ a, m (glue z a)) := by
  have hLt : ∀ z, IsNetwork (L z)ᵀ := fun z => (hL z).transpose
  set E := problem B L m μ K k with hE
  set h := volt B (fun z => (L z)ᵀ) 𝔥 with hh
  have hu := IsEquilibrium.mem_unit hd hA hi B₂.finite_toSet h12 heq
  have hreg : E.IsRegular := isRegular_problem hL hm hμ hk
  have hcard : Fintype.card (Label B K) = K.card + 3 := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit, Fintype.card_bool]
  have hcard0 : (0 : ℝ) < Fintype.card (Label B K) := by
    rw [hcard]
    positivity
  have hcard1 : (Fintype.card (Label B K) : ℝ) = K.card + 3 := by
    rw [hcard]
    push_cast
    rfl
  set q : Label B K → ℝ := fun _ => (Fintype.card (Label B K) : ℝ)⁻¹ with hq
  have hq1 : IsProbVector q := by
    refine ⟨fun _ => (inv_pos.2 hcard0).le, ?_⟩
    rw [hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard0.ne']
  have hD : ∀ a : Label B K → ℝ, IsProbVector a → relEntropy a q ≤ Real.log (K.card + 3) := by
    intro a ha
    have := relEntropy_le_log ha (q := q) (inv_pos.2 hcard0) fun _ _ => le_rfl
    rwa [one_div, inv_inv, hcard1] at this
  have hlog : 0 ≤ Real.log (K.card + 3) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) K.card])
  have hzero : ∀ p ∉ E.cont, h p = 0 := by
    rintro (x | s) hp
    · exact heq.zero _ fun hx' => hp fun z a hz => h2 (hx' z a hz)
    have hs : s ∈ K := by
      by_contra hs
      exact hp hs
    change extend (L s.1.1)ᵀ (cellVolt 𝔥 s.1.1) (Sum.inr s.2) = 0
    rw [cellVolt_plate_eq_zero heq (hK s hs), extend_zero, Pi.zero_apply]
  have hmain := hreg.sum_mul_entropy_le hq1 (fun _ => inv_pos.2 hcard0) (h := h)
    (ν := Sum.elim (fun x => outerCharge A 𝔥 x.1) fun _ => 0)
    (fun p => (plate_mem_unit hL hu p).1) hzero
    (plate_charge_le hL hA hAL h2 hbox heq)
  refine hmain.trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    have h0 : ∀ x, 0 ≤ outerCharge A 𝔥 x := fun x => le_max_left _ _
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (hD _ (hreg.law _)) (h0 _)).trans ?_
    rw [← Finset.sum_mul, mul_comm (Real.log _)]
    refine mul_le_mul_of_nonneg_right ?_ hlog
    rw [Finset.sum_coe_sort (boxContacts n B) fun x => outerCharge A 𝔥 x]
    exact sum_le_hasSum _ (fun x _ => h0 x)
      (IsEquilibrium.hasSum_outerCharge hd hA hi B₂.finite_toSet h12 heq)
  have hmass0 : ∀ x : boxContacts n B, 0 ≤ h (.inl x) * (μ * m x.1) := fun x =>
    mul_nonneg (hu x.1).1 (mul_pos hμ (hm _)).le
  have hnode : ∀ s : B × InnerNode d b N, h (.inr s) * (E.kill (.inr s) : ℝ) = 0 := by
    intro s
    have e : E.kill (.inr s) = if Grounded (L s.1.1) (Sum.inr s.2) then 0 else 1 := rfl
    rw [e]
    split
    next => rw [NNReal.coe_zero, mul_zero]
    next hg =>
      have h0 : h (.inr s) = 0 := by
        change restrict (L s.1.1)ᵀ _ (Sum.inr s.2) = 0
        exact ite_eq_right (mt (grounded_transpose _ _).1 hg)
      rw [h0, zero_mul]
  have hkill : ∑ p, h p * (E.kill p : ℝ) ≤ μ * ∑ z ∈ B₂, ∑ a, m (glue z a) := by
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun s _ => hnode s, add_zero]
    have e : ∀ x : boxContacts n B, (E.kill (.inl x) : ℝ) = μ * m x.1 := fun x =>
      Real.coe_toNNReal _ (mul_pos hμ (hm _)).le
    simp only [e]
    change ∑ x : boxContacts n B, 𝔥 x.1 * (μ * m x.1) ≤ _
    rw [Finset.sum_coe_sort (boxContacts n B) fun x => 𝔥 x * (μ * m x)]
    have hsub : boxContacts n B₂ ⊆ boxContacts n B := fun x hx => by
      obtain ⟨z, hz, a, ha⟩ := mem_boxContacts.1 hx
      exact mem_boxContacts.2 ⟨z, h2 hz, a, ha⟩
    rw [← Finset.sum_subset hsub fun x _ hx => by
      rw [heq.zero x fun hx' => hx (mem_boxContacts_of_inner hx'), zero_mul]]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_boxContacts_le (fun x => (hm x).le) B₂) hμ.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_left (mul_pos hμ (hm x)).le (hu x).2
  refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hD _ (hreg.killLaw p))
    (mul_nonneg (plate_mem_unit hL hu p).1 (NNReal.coe_nonneg _))).trans ?_
  rw [← Finset.sum_mul, mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_right hkill hlog

/-! ## Sums over the cells -/

/-- The sum of `F` over the old and new nodes of the cell `z`. -/
noncomputable def cellSum (F : State n b N B → ℝ) (z : Fin d → ℤ) : ℝ :=
  if hz : z ∈ B then ∑ a, F (vtx B ⟨z, hz⟩ a) else 0

theorem cellSum_nonneg {F : State n b N B → ℝ} (hF : ∀ p, 0 ≤ F p) (z : Fin d → ℤ) :
    0 ≤ cellSum F z := by
  rw [cellSum]
  split
  exacts [Finset.sum_nonneg fun a _ => hF _, le_rfl]

/-- A terminal lies in two cells and a new node in one. -/
theorem sum_cellSum_le {F h : State n b N B → ℝ} (hF : ∀ p, 0 ≤ F p) (hh : ∀ p, 0 ≤ h p)
    (h1B : B₁ ⊆ B) (h1 : ∀ x : boxContacts n B, x.1 ∈ boxContacts n B₁ → h (.inl x) = 1)
    (h2 : ∀ s : B × InnerNode d b N, s.1.1 ∈ B₁ → h (.inr s) * F (.inr s) = F (.inr s)) :
    ∑ z ∈ B₁, cellSum F z ≤ 2 * ∑ p, h p * F p := by
  let G : Contact d n → ℝ := fun x => if hx : x ∈ boxContacts n B then F (.inl ⟨x, hx⟩) else 0
  let H : (Fin d → ℤ) → ℝ := fun z =>
    if hz : z ∈ B then ∑ i, h (.inr (⟨z, hz⟩, i)) * F (.inr (⟨z, hz⟩, i)) else 0
  have hG : ∀ x, 0 ≤ G x := fun x => by
    simp only [G]
    split
    exacts [hF _, le_rfl]
  have hH : ∀ z, 0 ≤ H z := fun z => by
    simp only [H]
    split
    exacts [Finset.sum_nonneg fun i _ => mul_nonneg (hh _) (hF _), le_rfl]
  have hsplit : ∀ z ∈ B₁, cellSum F z = (∑ a, G (glue z a)) + H z := by
    intro z hz
    have hzB := h1B hz
    rw [cellSum, dite_eq_left hzB, Fintype.sum_sum_type]
    simp only [H, dite_eq_left hzB]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hx : glue z a ∈ boxContacts n B := mem_boxContacts.2 ⟨z, hzB, a, rfl⟩
      simp only [G, dite_eq_left hx]
      rfl
    · exact Finset.sum_congr rfl fun i _ => (h2 (⟨z, hzB⟩, i) hz).symm
  have hterm : ∑ z ∈ B₁, ∑ a, G (glue z a) ≤
      2 * ∑ x : boxContacts n B, h (.inl x) * F (.inl x) := by
    refine (sum_cells_le hG B₁).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    let G' : Contact d n → ℝ := fun x =>
      if hx : x ∈ boxContacts n B then h (.inl ⟨x, hx⟩) * F (.inl ⟨x, hx⟩) else 0
    have e : ∑ x : boxContacts n B, h (.inl x) * F (.inl x) = ∑ x ∈ boxContacts n B, G' x := by
      rw [← Finset.sum_coe_sort (boxContacts n B) G']
      exact Finset.sum_congr rfl fun x _ => by simp only [G', dite_eq_left x.2, Subtype.coe_eta]
    have hsub : boxContacts n B₁ ⊆ boxContacts n B := fun x hx => by
      obtain ⟨z, hz, a, ha⟩ := mem_boxContacts.1 hx
      exact mem_boxContacts.2 ⟨z, h1B hz, a, ha⟩
    rw [e]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_)
    · have hx' := hsub hx
      simp only [G, G', dite_eq_left hx']
      rw [h1 ⟨x, hx'⟩ hx, one_mul]
    · simp only [G']
      split <;> exact mul_nonneg (hh _) (hF _)
  have hnode : ∑ z ∈ B₁, H z ≤ ∑ s : B × InnerNode d b N, h (.inr s) * F (.inr s) := by
    have hsub : ∑ z ∈ B₁, H z ≤ ∑ z ∈ B, H z :=
      Finset.sum_le_sum_of_subset_of_nonneg h1B fun z _ _ => hH z
    refine hsub.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort B H]
    exact Finset.sum_congr rfl fun z _ => by simp only [H, dite_eq_left z.2, Subtype.coe_eta]
  have h0 : 0 ≤ ∑ s : B × InnerNode d b N, h (.inr s) * F (.inr s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hh _) (hF _)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    Fintype.sum_sum_type (fun p => h p * F p)]
  linarith only [hterm, hnode, h0]

/-- The sum of the entropy densities over the old and new nodes of the cells of the small plate. -/
theorem sum_cellSum_entropy_le (hd : 1 ≤ d) (hL : ∀ z, IsNetwork (L z))
    (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z)) (hAL : ∀ z, elim (L z) = A z)
    (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (hk : ∀ p, IsProbVector (k p))
    (hkl : ∀ p, Loose B L p → k p = k₀) (h2 : B₂ ⊆ B)
    (hbox : contactsOf n (B₂ : Set (Fin d → ℤ)) ⊆ innerContacts n (B : Set (Fin d → ℤ)))
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    (heq : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) B₂ 𝔥) (hK : ∀ s ∈ K, s.1.1 ∉ B₂) :
    ∑ z ∈ B₁, cellSum (problem B L m μ K k).entropy z ≤
      2 * (Real.log (K.card + 3) * ((∑' z : (B₂ : Set (Fin d → ℤ)), cellE A z.1 𝔥) +
        μ * ∑ z ∈ B₂, ∑ a, m (glue z a))) := by
  have hu := IsEquilibrium.mem_unit hd hA hi B₂.finite_toSet h12 heq
  have hreg : (problem B L m μ K k).IsRegular := isRegular_problem hL hm hμ hk
  have hnb : ∀ z ∈ B₁, z ∈ latticeNbhd 1 (B₁ : Set (Fin d → ℤ)) := fun z hz =>
    ⟨z, hz, fun i => by simp⟩
  have h1B : B₁ ⊆ B := fun z hz => by
    have hx : glue z (⟨⟨0, hd⟩, true, fun _ => 0⟩ : Terminal d n) ∈
        contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) := ⟨z, hnb z hz, _, rfl⟩
    exact h2 (h12 hx z _ rfl)
  refine (sum_cellSum_le (h := volt B (fun z => (L z)ᵀ) 𝔥) hreg.entropy_nonneg
    (fun p => (plate_mem_unit hL hu p).1) h1B ?_ ?_).trans
      (mul_le_mul_of_nonneg_left (sum_plate_entropy_le hd hL hA hi hAL hm hμ hk h2 hbox h12
        heq hK) two_pos.le)
  · intro x hx
    obtain ⟨z, hz, a, ha⟩ := mem_boxContacts.1 hx
    exact heq.one _ ⟨z, hnb z hz, a, ha⟩
  · intro s hs
    by_cases hg : Grounded (L s.1.1) (Sum.inr s.2)
    swap
    · rw [entropy_loose hL hm hμ hkl (p := .inr s) hg, mul_zero]
    have h1 : cellVolt 𝔥 s.1.1 = fun _ => 1 :=
      funext fun a => heq.one _ ⟨_, hnb _ hs, a, rfl⟩
    have h0 : volt B (fun z => (L z)ᵀ) 𝔥 (.inr s) = 1 := by
      change extend (L s.1.1)ᵀ (cellVolt 𝔥 s.1.1) (Sum.inr s.2) = 1
      rw [h1]
      exact extend_one (hL s.1.1).transpose ((grounded_transpose _ _).2 hg)
    rw [h0, one_mul]

end HDHC.ExtF.LocalEnergyNodes
