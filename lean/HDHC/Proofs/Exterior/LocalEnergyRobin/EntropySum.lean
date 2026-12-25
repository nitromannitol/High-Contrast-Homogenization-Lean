module

public import HDHC.Proofs.Exterior.BoxExit
public import HDHC.Proofs.Exterior.EquilibriumCharge
public import HDHC.Proofs.Exterior.ExitEntropy

/-!
# The sum of the entropy densities in a box

The entropy densities of the exit problem of a box are summed against the equilibrium function of a
smaller plate. The sum is at most the integral of a relative entropy against the outer charge, with
a term from the killing. The reference vector has mass one half at the two killing labels, and its
other half is distributed among the exits by their norms in `L²` of the charge. So the number of
exits does not enter, only the sum of the norms.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace HDHC.ExtF

/-! ## The reference vector -/

/-- For a family of probability vectors and a measure `ν` there is a positive reference vector for
which the integral of the relative entropy only depends on the mass of `ν` and on the sum of the
norms of the entries in `L²(ν)`. -/
theorem exists_reference {V X : Type*} [Fintype V] [Fintype X] [Nonempty X]
    {p : V → X ⊕ Bool → ℝ} (hp : ∀ x, IsProbVector (p x)) {ν : V → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    ∃ q : X ⊕ Bool → ℝ, IsProbVector q ∧ (∀ i, 0 < q i) ∧ (∀ b, q (.inr b) = 1 / 4) ∧
      ∑ x, ν x * relEntropy (p x) q ≤ 1 + (∑ x, ν x) *
        Real.log (8 + 4 * (∑ i, √(∑ x, ν x * p x (.inl i) ^ 2)) ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w : X → ℝ, ∀ i, w i = √(∑ x, ν x * p x (.inl i) ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hw]
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ i, w i := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨L, hL⟩ : ∃ L, L = 8 + 4 * N ^ 2 := ⟨_, rfl⟩
  rw [← hL]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by rw [hw]; exact Real.sqrt_nonneg _
  have hN0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun i _ => hw0 i
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hL4 : 4 ≤ L := by nlinarith only [hL, sq_nonneg N]
  have hL0 : 0 < L := by linarith only [hL4]
  have hN1 : 0 < 2 * (1 + N) := by linarith only [hN0]
  obtain ⟨r, hr⟩ : ∃ r : X → ℝ, ∀ i, r i = ((Fintype.card X : ℝ)⁻¹ + w i) / (2 * (1 + N)) :=
    ⟨_, fun _ => rfl⟩
  have hr0 : ∀ i, 0 < r i := fun i => by
    rw [hr]
    exact div_pos (add_pos_of_pos_of_nonneg (inv_pos.2 hcard) (hw0 i)) hN1
  have hr1 : ∑ i, r i = 1 / 2 := by
    simp only [hr]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← hN, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', div_eq_div_iff hN1.ne' two_ne_zero]
    ring
  have hwr : ∀ i, w i ^ 2 / (r i * L) ≤ 2 * (1 + N) / L * w i := fun i => by
    have h : w i ≤ 2 * (1 + N) * r i := by
      rw [hr, mul_div_cancel₀ _ hN1.ne']
      exact le_add_of_nonneg_left (inv_pos.2 hcard).le
    rw [div_le_iff₀ (mul_pos (hr0 i) hL0)]
    have e : 2 * (1 + N) / L * w i * (r i * L) = w i * (2 * (1 + N) * r i) := by
      field_simp
    rw [e, sq]
    exact mul_le_mul_of_nonneg_left h (hw0 i)
  refine ⟨Sum.elim r fun _ => 1 / 4, ⟨?_, ?_⟩, ?_, fun _ => rfl, ?_⟩
  · rintro (i | b)
    exacts [(hr0 i).le, by norm_num]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hr1, Fintype.sum_bool]
    norm_num
  · rintro (i | b)
    exacts [hr0 i, by norm_num]
  have hx : ∀ x, relEntropy (p x) (Sum.elim r fun _ => 1 / 4) ≤
      Real.log L + ∑ i, p x (.inl i) ^ 2 / (r i * L) := by
    intro x
    have h1 : ∀ i ∈ Finset.univ, p x (.inl i) * Real.log (p x (.inl i) / r i) ≤
        p x (.inl i) * Real.log L + p x (.inl i) ^ 2 / (r i * L) := by
      intro i _
      rcases ((hp x).1 (.inl i)).eq_or_lt with h0 | h0
      · simp [← h0]
      have ht : 0 < p x (.inl i) / r i := div_pos h0 (hr0 i)
      have h2 := Real.log_le_sub_one_of_pos (div_pos ht hL0)
      rw [Real.log_div ht.ne' hL0.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h0.le
      have e : p x (.inl i) * (p x (.inl i) / r i / L) = p x (.inl i) ^ 2 / (r i * L) := by
        rw [div_div, ← mul_div_assoc, sq]
      rw [mul_sub, mul_sub, e] at h3
      linarith only [h3, h0]
    have h2 : ∀ b ∈ Finset.univ, p x (.inr b) * Real.log (p x (.inr b) / (1 / 4)) ≤
        p x (.inr b) * Real.log L := by
      intro b _
      rcases ((hp x).1 (.inr b)).eq_or_lt with h0 | h0
      · simp [← h0]
      have h3 : p x (.inr b) ≤ 1 :=
        (hp x).2 ▸ Finset.single_le_sum (fun j _ => (hp x).1 j) (Finset.mem_univ _)
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) h0.le
      linarith only [h3, hL4]
    have h3 := add_le_add (Finset.sum_le_sum h1) (Finset.sum_le_sum h2)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h3
    have h4 := (hp x).2
    rw [Fintype.sum_sum_type] at h4
    rw [relEntropy, Fintype.sum_sum_type]
    refine h3.trans_eq ?_
    linear_combination Real.log L * h4
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hx x) (hν x)
  have h2 : ∑ x, ν x * ∑ i, p x (.inl i) ^ 2 / (r i * L) = ∑ i, w i ^ 2 / (r i * L) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (sq_nonneg _)),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => (mul_div_assoc _ _ _).symm
  have h3 : ∑ i, w i ^ 2 / (r i * L) ≤ 1 := by
    refine (Finset.sum_le_sum fun i _ => hwr i).trans ?_
    rw [← Finset.mul_sum, ← hN, div_mul_eq_mul_div, div_le_one hL0]
    nlinarith only [hL, sq_nonneg (N - 1)]
  simp only [mul_add, Finset.sum_add_distrib] at h1
  rw [h2, ← Finset.sum_mul] at h1
  linarith only [h1, h3]

/-! ## The exit problem of a box -/

variable {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ} {μ : ℝ}
  {B : Finset (Fin d → ℤ)} {k : Contact d n → Bool → ℝ}

theorem boxData_isRegular (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (hk : ∀ x b, 0 ≤ k x b)
    (hk1 : ∀ x, k x true + k x false = 1) : (boxData A m μ B k).IsRegular where
  stop x := by
    classical
    refine ⟨fun i => ?_, by simp [boxData]⟩
    simp only [boxData]
    split_ifs <;> norm_num
  killLaw x := by
    refine ⟨?_, by simp [boxData, hk1]⟩
    rintro (i | b)
    exacts [le_rfl, hk _ _]
  dflt := by
    refine ⟨fun i => ?_, by simp [boxData]⟩
    simp only [boxData]
    split_ifs <;> norm_num
  reaches x _ := ⟨x, .refl, .inr (Real.toNNReal_pos.2 (mul_pos hμ (hm _)))⟩

/-- The exit probabilities do not depend on the law of the label at a killing. -/
theorem boxData_law_inl (x i : boxContacts n B) :
    (boxData A m μ B k).law x (.inl i) = boxExit A m μ B x.1 i.1 := by
  rw [boxExit, dite_eq_left ⟨x.2, i.2⟩]
  rfl

/-- The chain does not leave the box at a terminal inside. -/
theorem boxExit_inner (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (x i : boxContacts n B)
    (hi : i.1 ∈ innerContacts n (B : Set (Fin d → ℤ))) : boxExit A m μ B x.1 i.1 = 0 := by
  classical
  let E := boxData A m μ B fun _ b => if b then 1 else 0
  have hE : E.IsRegular := boxData_isRegular hm hμ (fun _ b => by cases b <;> simp) fun _ => by simp
  rw [← boxData_law_inl (k := fun _ b => if b then 1 else 0)]
  refine le_antisymm ?_ ((hE.law x).1 _)
  refine E.max_principle (fun y => E.law y (.inl i)) (fun y hy => ?_) (fun y hy => ?_) x
  · have hc : y ∉ E.cont := fun hc => hy ⟨hc, hE.reaches y hc⟩
    have hne : i ≠ y := fun h => hc (h ▸ hi)
    have h : E.law y (.inl i) = E.stop y (.inl i) :=
      congrFun (E.isSolution_law.stopped y hc) (.inl i)
    refine (h.trans ?_).le
    simp [E, boxData, hne]
  · have h := E.isSolution_law.eqn y hy.1 hy.2 (.inl i)
    have h0 : E.killLaw y (.inl i) = 0 := rfl
    rw [h0, mul_zero, add_zero] at h
    exact h.le

theorem totalRate_inner {x : Contact d n} (hx : x ∈ innerContacts n (B : Set (Fin d → ℤ))) :
    (globalNet A).totalRate x =
      ((∑ y : boxContacts n B, ∑ z ∈ B, (globalNet A).rate z x y.1 : ℝ≥0) : ℝ≥0∞) := by
  rw [RateNetwork.totalRate, tsum_eq_sum (s := B ×ˢ boxContacts n B)]
  · rw [Finset.sum_product, Finset.sum_comm,
      Finset.sum_coe_sort (boxContacts n B) fun y => ∑ z ∈ B, (globalNet A).rate z x y]
    push_cast
    rfl
  · rintro ⟨z, y⟩ he
    refine ENNReal.coe_eq_zero.2 (by_contra fun h => he ?_)
    obtain ⟨a, b, ha, hb⟩ := W3.exists_glue_of_rate_ne_zero h
    have hz : z ∈ B := hx z a ha
    exact Finset.mem_product.2 ⟨hz, mem_boxContacts.2 ⟨z, hz, b, hb⟩⟩

/-- The charge of `𝔥` in the box, for the reversed rates, is at most the outer charge. -/
theorem boxData_charge_le (hA : ∀ z, IsNetwork (A z)) {𝔥 : Contact d n → ℝ} (h0 : ∀ x, 0 ≤ 𝔥 x)
    (h1 : ∀ x ∉ innerContacts n (B : Set (Fin d → ℤ)), 𝔥 x = 0) (x : boxContacts n B) :
    ∑ z : boxContacts n B, 𝔥 z.1 * ((boxData A m μ B k).rate z x : ℝ) -
      𝔥 x.1 * ∑ y, ((boxData A m μ B k).rate x y : ℝ) ≤ outerCharge A 𝔥 x.1 := by
  classical
  have hT : ∀ c x y, (globalNet A).rate c y x = (globalNet fun z => (A z)ᵀ).rate c x y :=
    fun c x y => by rw [← W3.globalNet_transpose]; rfl
  have e : ∀ z : boxContacts n B, ((boxData A m μ B k).rate z x : ℝ) =
      ((∑ c ∈ B, (globalNet fun z => (A z)ᵀ).rate c x.1 z.1 : ℝ≥0) : ℝ) := fun z =>
    congrArg NNReal.toReal (Finset.sum_congr rfl fun c _ => hT c x.1 z.1)
  refine le_max_of_le_right ?_
  simp only [e]
  by_cases hx : x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))
  · have hb := (W3.isRegular_globalNet hA).balance x.1
    rw [W3.globalNet_transpose, totalRate_inner hx, totalRate_inner hx, ENNReal.coe_inj] at hb
    have hb' := congrArg NNReal.toReal hb
    rw [NNReal.coe_sum, NNReal.coe_sum] at hb'
    have hr : ∑ y, ((boxData A m μ B k).rate x y : ℝ) =
        ∑ y : boxContacts n B, ((∑ z ∈ B, (globalNet A).rate z x.1 y.1 : ℝ≥0) : ℝ) := rfl
    rw [hr, hb', op_globalNet_inner 𝔥 hx, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun y _ => by ring).le
  · have hs : Summable fun c : (Fin d → ℤ) × Contact d n =>
        ((globalNet fun z => (A z)ᵀ).rate c.1 x.1 c.2 : ℝ) * 𝔥 c.2 :=
      summable_of_hasFiniteSupport ((W3.finite_out_globalNet (A := fun z => (A z)ᵀ) x.1).subset
        fun c hc h => hc (by simp only [h, NNReal.coe_zero, zero_mul]))
    have hop : -(globalNet fun z => (A z)ᵀ).op 𝔥 x.1 =
        ∑' c : (Fin d → ℤ) × Contact d n,
          ((globalNet fun z => (A z)ᵀ).rate c.1 x.1 c.2 : ℝ) * 𝔥 c.2 := by
      rw [RateNetwork.op, ← tsum_neg]
      exact tsum_congr fun c => by rw [h1 x.1 hx]; ring
    rw [hop, h1 x.1 hx, zero_mul, sub_zero]
    refine le_trans (le_of_eq ?_) (hs.sum_le_tsum (B ×ˢ boxContacts n B)
      fun c _ => mul_nonneg (NNReal.coe_nonneg _) (h0 _))
    rw [Finset.sum_product, Finset.sum_comm, Finset.sum_coe_sort (boxContacts n B) fun y => 𝔥 y *
      ((∑ c ∈ B, (globalNet fun z => (A z)ᵀ).rate c x.1 y : ℝ≥0) : ℝ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [NNReal.coe_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-! ## Sums over cells and sums over terminals -/

/-- A terminal lies in two cells. -/
theorem sum_cells_le {F : Contact d n → ℝ} (hF : ∀ x, 0 ≤ F x) (B : Finset (Fin d → ℤ)) :
    ∑ z ∈ B, ∑ a, F (glue z a) ≤ 2 * ∑ x ∈ boxContacts n B, F x := by
  classical
  let f : (Fin d → ℤ) → Terminal d n → ℝ := fun z a => if z ∈ B then F (glue z a) else 0
  have h1 : ∀ x, glueSum f x = ∑ z ∈ B, ∑ a, if glue z a = x then f z a else 0 := fun x =>
    tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => by simp [f, hz]
  have h2 : ∀ x, glueSum f x ≤ 2 * F x := by
    intro x
    have h : ∀ z a, glue z a = x → f z a ≤ F x := by
      rintro z a rfl
      simp only [f]
      split_ifs
      exacts [le_rfl, hF _]
    rw [W3.glueSum_eq, two_mul]
    exact add_le_add (h _ _ (W3.glue_posTerm x)) (h _ _ (W3.glue_negTerm x))
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun (x : Contact d n) _ => h2 x)
  simp only [h1]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_boxContacts.2 ⟨z, hz, a, rfl⟩)]
  simp [f, hz]

theorem sum_boxContacts_le {F : Contact d n → ℝ} (hF : ∀ x, 0 ≤ F x) (B : Finset (Fin d → ℤ)) :
    ∑ x ∈ boxContacts n B, F x ≤ ∑ z ∈ B, ∑ a, F (glue z a) := by
  classical
  rw [← Finset.sum_product' B Finset.univ fun z (a : Terminal d n) => F (glue z a)]
  have h : ∀ x ∈ boxContacts n B, F x ≤
      ∑ p ∈ B ×ˢ (Finset.univ : Finset (Terminal d n)) with glue p.1 p.2 = x,
        F (glue p.1 p.2) := by
    intro x hx
    obtain ⟨z, hz, a, rfl⟩ := mem_boxContacts.1 hx
    have hmem : (z, a) ∈ (B ×ˢ (Finset.univ : Finset (Terminal d n))).filter
        fun p => glue p.1 p.2 = glue z a :=
      Finset.mem_filter.2 ⟨Finset.mk_mem_product hz (Finset.mem_univ a), rfl⟩
    exact Finset.single_le_sum (f := fun p : (Fin d → ℤ) × Terminal d n => F (glue p.1 p.2))
      (fun p _ => hF _) hmem
  refine (Finset.sum_le_sum h).trans_eq (Finset.sum_fiberwise_of_maps_to ?_ _)
  exact fun p hp => mem_boxContacts.2 ⟨p.1, (Finset.mem_product.1 hp).1, p.2, rfl⟩

/-! ## The sum of the densities -/

/-- The entropy density of the exit problem of the box, as a function of all terminals. -/
noncomputable def boxEntropy (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ)
    (B : Finset (Fin d → ℤ)) (k : Contact d n → Bool → ℝ) (x : Contact d n) : ℝ := by
  classical exact if h : x ∈ boxContacts n B then (boxData A m μ B k).entropy ⟨x, h⟩ else 0

theorem boxEntropy_coe (x : boxContacts n B) :
    boxEntropy A m μ B k x.1 = (boxData A m μ B k).entropy x := by
  rw [boxEntropy, dite_eq_left x.2]

theorem boxEntropy_nonneg (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (hk : ∀ x b, 0 ≤ k x b)
    (hk1 : ∀ x, k x true + k x false = 1) (x : Contact d n) : 0 ≤ boxEntropy A m μ B k x := by
  classical
  rw [boxEntropy]
  split_ifs
  exacts [(boxData_isRegular hm hμ hk hk1).entropy_nonneg _, le_rfl]

/-- The sum of the entropy densities in the cells of `B₁`. The numbers on the right are the total
charge of the equilibrium function, the sum of the norms of the exit laws and the killing in
`B₂`. -/
theorem sum_boxEntropy_le (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (hm : ∀ x, 0 < m x) (hμ : 0 < μ) (hk : ∀ x b, 0 ≤ k x b)
    (hk1 : ∀ x, k x true + k x false = 1) {B₁ B₂ : Finset (Fin d → ℤ)} (h2 : B₂ ⊆ B)
    (h12 : contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) ⊆
      innerContacts n (B₂ : Set (Fin d → ℤ)))
    {𝔥 : Contact d n → ℝ} (h : IsEquilibrium A (B₁ : Set (Fin d → ℤ)) (B₂ : Set (Fin d → ℤ)) 𝔥) :
    ∑ z ∈ B₁, ∑ a, boxEntropy A m μ B k (glue z a) ≤
      2 * (1 + (∑' x, outerCharge A 𝔥 x) * Real.log (8 + 4 *
        (∑' i : ↥(contactsOf n (B : Set (Fin d → ℤ)) \ innerContacts n (B : Set (Fin d → ℤ))),
          √(∑' x, outerCharge A 𝔥 x * boxExit A m μ B x i ^ 2)) ^ 2) +
        Real.log 4 * (μ * ∑ z ∈ B₂, ∑ a, m (glue z a))) := by
  classical
  have hu := IsEquilibrium.mem_unit hd hA hi B₂.finite_toSet h12 h
  have hν := IsEquilibrium.outerCharge_eq_zero hd hA hi B₂.finite_toSet h12 h
  have hν0 : ∀ x, 0 ≤ outerCharge A 𝔥 x := fun x => le_max_left _ _
  have hE := boxData_isRegular (A := A) (B := B) hm hμ hk hk1
  have hin : ∀ x ∉ innerContacts n (B : Set (Fin d → ℤ)), 𝔥 x = 0 := fun x hx =>
    h.zero x fun hx' => hx fun z a hz => h2 (hx' z a hz)
  have h1B : boxContacts n B₁ ⊆ boxContacts n B := fun x hx => by
    obtain ⟨z, hz, a, ha⟩ := mem_boxContacts.1 hx
    have hx' : x ∈ contactsOf n (latticeNbhd 1 (B₁ : Set (Fin d → ℤ))) :=
      ⟨z, ⟨z, hz, fun i => by simp⟩, a, ha⟩
    exact mem_boxContacts.2 ⟨z, h2 (h12 hx' z a ha), a, ha⟩
  have h2B : ∀ x ∉ boxContacts n B, outerCharge A 𝔥 x = 0 := fun x hx => hν x fun hx' => by
    obtain ⟨z, hz, a, ha⟩ := hx'.1
    exact hx (mem_boxContacts.2 ⟨z, h2 hz, a, ha⟩)
  have hent := boxEntropy_nonneg (A := A) (B := B) hm hμ hk hk1
  -- from cells to terminals, with the weight `𝔥`
  have hstart : ∑ z ∈ B₁, ∑ a, boxEntropy A m μ B k (glue z a) ≤
      2 * ∑ x : boxContacts n B, 𝔥 x.1 * (boxData A m μ B k).entropy x := by
    refine (sum_cells_le hent B₁).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    have e : ∑ x : boxContacts n B, 𝔥 x.1 * (boxData A m μ B k).entropy x =
        ∑ x ∈ boxContacts n B, 𝔥 x * boxEntropy A m μ B k x := by
      rw [← Finset.sum_coe_sort (boxContacts n B) fun x => 𝔥 x * boxEntropy A m μ B k x]
      exact Finset.sum_congr rfl fun x _ => by rw [boxEntropy_coe]
    rw [e]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg h1B fun x _ _ => mul_nonneg (hu x).1 (hent x))
    obtain ⟨z, hz, a, ha⟩ := mem_boxContacts.1 hx
    rw [h.one x ⟨z, ⟨z, hz, fun i => by simp⟩, a, ha⟩, one_mul]
  refine hstart.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  -- the sum of the norms
  have hsum : ∀ F : Contact d n → ℝ, ∑' x, outerCharge A 𝔥 x * F x =
      ∑ x : boxContacts n B, outerCharge A 𝔥 x.1 * F x.1 := fun F => by
    rw [Finset.sum_coe_sort (boxContacts n B) fun x => outerCharge A 𝔥 x * F x]
    exact tsum_eq_sum fun x hx => by rw [h2B x hx, zero_mul]
  have hc : ∑' x, outerCharge A 𝔥 x = ∑ x : boxContacts n B, outerCharge A 𝔥 x.1 := by
    simpa using hsum fun _ => 1
  have hN : ∑' i : ↥(contactsOf n (B : Set (Fin d → ℤ)) \ innerContacts n (B : Set (Fin d → ℤ))),
      √(∑' x, outerCharge A 𝔥 x * boxExit A m μ B x i ^ 2) = ∑ i : boxContacts n B,
        √(∑ x : boxContacts n B, outerCharge A 𝔥 x.1 *
          (boxData A m μ B k).law x (.inl i) ^ 2) := by
    rw [tsum_subtype _ fun i => √(∑' x, outerCharge A 𝔥 x * boxExit A m μ B x i ^ 2),
      tsum_eq_sum (s := boxContacts n B) fun i hi => Set.indicator_of_notMem (fun hi' => hi (by
        have := hi'.1
        rwa [← coe_boxContacts] at this)) _, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [boxData_law_inl]
    by_cases hi' : i.1 ∈ innerContacts n (B : Set (Fin d → ℤ))
    · rw [Set.indicator_of_notMem fun h => h.2 hi']
      simp [boxExit_inner hm hμ _ i hi']
    · have hi2 : i.1 ∈ contactsOf n (B : Set (Fin d → ℤ)) \ innerContacts n (B : Set (Fin d → ℤ)) :=
        ⟨by rw [← coe_boxContacts]; exact i.2, hi'⟩
      rw [Set.indicator_of_mem hi2, hsum]
  -- the killing
  have hmass : ∑ x : boxContacts n B, 𝔥 x.1 * (μ * m x.1) ≤ μ * ∑ z ∈ B₂, ∑ a, m (glue z a) := by
    rw [Finset.sum_coe_sort (boxContacts n B) fun x => 𝔥 x * (μ * m x)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_boxContacts_le (fun x => (hm x).le) B₂)
      hμ.le)
    rw [Finset.mul_sum]
    have hsub : boxContacts n B₂ ⊆ boxContacts n B := fun x hx => by
      obtain ⟨z, hz, a, ha⟩ := mem_boxContacts.1 hx
      exact mem_boxContacts.2 ⟨z, h2 hz, a, ha⟩
    rw [← Finset.sum_subset hsub fun x _ hx => by
      rw [h.zero x fun hx' => hx (mem_boxContacts_of_inner hx'), zero_mul]]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_left (mul_pos hμ (hm x)).le (hu x).2
  have hmass0 : 0 ≤ Real.log 4 * (μ * ∑ z ∈ B₂, ∑ a, m (glue z a)) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hμ.le
      (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun a _ => (hm _).le))
  rw [hN, hc]
  rcases isEmpty_or_nonempty (boxContacts n B) with hem | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, add_zero]
    linarith only [hmass0]
  obtain ⟨q, hq, hq0, hq4, hle⟩ := exists_reference (fun x => hE.law x)
    (ν := fun x : boxContacts n B => outerCharge A 𝔥 x.1) fun x => hν0 x.1
  have hmain := hE.sum_mul_entropy_le hq hq0 (h := fun x => 𝔥 x.1)
    (ν := fun x => outerCharge A 𝔥 x.1) (fun x => (hu x.1).1) (fun x hx => hin x.1 hx)
    (boxData_charge_le hA (fun x => (hu x).1) hin)
  refine hmain.trans (add_le_add hle ?_)
  have hkill : ∀ x : boxContacts n B, ((boxData A m μ B k).kill x : ℝ) = μ * m x.1 := fun x =>
    Real.coe_toNNReal _ (mul_pos hμ (hm _)).le
  have hD : ∀ x : boxContacts n B,
      relEntropy ((boxData A m μ B k).killLaw x) q ≤ Real.log 4 := fun x => by
    have := relEntropy_le_log (hE.killLaw x) (q := q) (c := 1 / 4) (by norm_num) (by
      rintro (i | b) hb
      exacts [absurd rfl hb, (hq4 b).ge])
    rwa [one_div_one_div] at this
  refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x)
    (mul_nonneg (hu x.1).1 (NNReal.coe_nonneg _))) ?_
  rw [← Finset.sum_mul, mul_comm (Real.log 4)]
  simp only [hkill]
  exact mul_le_mul_of_nonneg_right hmass (Real.log_nonneg (by norm_num))

end HDHC.ExtF
