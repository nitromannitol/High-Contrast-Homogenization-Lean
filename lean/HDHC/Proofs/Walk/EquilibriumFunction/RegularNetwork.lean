module

public import HDHC.Defs.Walk.Chain

/-!
# Finite sums, balance and the energy identity on a regular network

Helpers for `EquilibriumFunction.Stmt`, and for the plates (5.2), lemma `w:plate`. They hold for
every regular network:

* at a terminal, `op` and `gamma` are finite sums;
* balance: `Σ j_c(x, y) g(x) = Σ j_c(x, y) g(y)` for every `g ≥ 0`;
* `Σ_x Γ(v)(x) = E(v)` for every `v`;
* `Σ_x v(x) 𝖠v(x) = E(v)` for every `v` with finite support.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.W3

open RateNetwork

variable {ι V : Type*} {L : RateNetwork ι V}

/-- The cells and terminals reached from `x`, as a finite set. -/
noncomputable def outSet (hL : L.IsRegular) (x : V) : Finset (ι × V) := (hL.finite_out x).toFinset

theorem rate_eq_zero_of_notMem_outSet (hL : L.IsRegular) {x : V} {e : ι × V}
    (he : e ∉ outSet hL x) : L.rate e.1 x e.2 = 0 := by
  simpa [outSet] using he

theorem op_eq_sum (hL : L.IsRegular) (v : V → ℝ) (x : V) :
    L.op v x = ∑ e ∈ outSet hL x, (L.rate e.1 x e.2 : ℝ) * (v x - v e.2) :=
  tsum_eq_sum fun e he => by simp [rate_eq_zero_of_notMem_outSet hL he]

theorem gamma_eq_sum (hL : L.IsRegular) (v : V → ℝ) (x : V) :
    L.gamma v x = 1 / 2 * ∑ e ∈ outSet hL x, (L.rate e.1 x e.2 : ℝ) * (v x - v e.2) ^ 2 := by
  rw [RateNetwork.gamma, tsum_eq_sum (s := outSet hL x) fun e he => by
    simp [rate_eq_zero_of_notMem_outSet hL he]]

theorem gamma_nonneg (v : V → ℝ) (x : V) : 0 ≤ L.gamma v x :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))

theorem op_add (hL : L.IsRegular) (u v : V → ℝ) (x : V) :
    L.op (u + v) x = L.op u x + L.op v x := by
  simp only [op_eq_sum hL, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem op_sub (hL : L.IsRegular) (u v : V → ℝ) (x : V) :
    L.op (u - v) x = L.op u x - L.op v x := by
  simp only [op_eq_sum hL, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem op_sum (hL : L.IsRegular) {κ : Type*} (s : Finset κ) (u : κ → V → ℝ) (x : V) :
    L.op (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, L.op (u i) x := by
  simp only [op_eq_sum hL]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib, Finset.mul_sum]

theorem op_const_mul (hL : L.IsRegular) (a : ℝ) (v : V → ℝ) (x : V) :
    L.op (fun y => a * v y) x = a * L.op v x := by
  simp only [op_eq_sum hL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Balance, in summed form. -/
theorem tsum_rate_mul_source_eq_target (hL : L.IsRegular) (g : V → ℝ≥0∞) :
    ∑' p : V × (ι × V), (L.rate p.2.1 p.1 p.2.2 : ℝ≥0∞) * g p.1 =
      ∑' p : V × (ι × V), (L.rate p.2.1 p.1 p.2.2 : ℝ≥0∞) * g p.2.2 := by
  let σ : V × (ι × V) ≃ V × (ι × V) :=
    { toFun := fun p => (p.2.2, (p.2.1, p.1))
      invFun := fun p => (p.2.2, (p.2.1, p.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← σ.tsum_eq fun p => (L.rate p.2.1 p.1 p.2.2 : ℝ≥0∞) * g p.2.2,
    ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  simp only [σ, Equiv.coe_fn_mk]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  congr 1
  exact hL.balance x

theorem energySum_eq_tsum_prod (v : V → ℝ) :
    L.energySum v = ∑' p : V × (ι × V),
      ENNReal.ofReal (1 / 2 * (L.rate p.2.1 p.1 p.2.2 : ℝ) * (v p.1 - v p.2.2) ^ 2) := by
  simp only [energySum, cellEnergy, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

/-- `Σ_x Γ(v)(x) = E(v)`. -/
theorem tsum_ofReal_gamma (hL : L.IsRegular) (v : V → ℝ) :
    ∑' x, ENNReal.ofReal (L.gamma v x) = L.energySum v := by
  rw [energySum_eq_tsum_prod, ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  dsimp only
  rw [gamma_eq_sum hL, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    tsum_eq_sum (s := outSet hL x) fun e he => by
      simp [rate_eq_zero_of_notMem_outSet hL he]]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]

/-- The edges with a positive rate that have an end in `F` form a finite set. -/
theorem finite_edges (hL : L.IsRegular) {F : Set V} (hF : F.Finite) :
    {p : V × (ι × V) | L.rate p.2.1 p.1 p.2.2 ≠ 0 ∧ (p.1 ∈ F ∨ p.2.2 ∈ F)}.Finite := by
  have h1 : (⋃ x ∈ F, (fun e : ι × V => (x, e)) '' {e | L.rate e.1 x e.2 ≠ 0}).Finite :=
    hF.biUnion fun x _ => (hL.finite_out x).image _
  have h2 : (⋃ y ∈ F, (fun e : ι × V => (e.2, (e.1, y))) '' {e | L.rate e.1 e.2 y ≠ 0}).Finite :=
    hF.biUnion fun y _ => (hL.finite_in y).image _
  refine (h1.union h2).subset ?_
  rintro ⟨x, c, y⟩ ⟨hr, hx | hy⟩
  · exact Or.inl (Set.mem_biUnion hx ⟨(c, y), hr, rfl⟩)
  · exact Or.inr (Set.mem_biUnion hy ⟨(c, x), hr, rfl⟩)

/-- For `v` with finite support, `E(v) < ∞` and `Σ_x v 𝖠v = E(v)`. -/
theorem energy_identity (hL : L.IsRegular) {v : V → ℝ} {F : Finset V} (hv : ∀ x ∉ F, v x = 0) :
    L.energySum v ≠ ∞ ∧ ∑ x ∈ F, v x * L.op v x = (L.energySum v).toReal := by
  classical
  set S : Finset (V × (ι × V)) := (finite_edges hL F.finite_toSet).toFinset with hS
  have hout : ∀ p : V × (ι × V), p ∉ S → L.rate p.2.1 p.1 p.2.2 = 0 ∨ v p.1 = 0 ∧ v p.2.2 = 0 := by
    intro p hp
    by_cases hr : L.rate p.2.1 p.1 p.2.2 = 0
    · exact Or.inl hr
    · simp only [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_coe, not_and,
        not_or] at hp
      exact Or.inr ⟨hv _ (hp hr).1, hv _ (hp hr).2⟩
  have hE : L.energySum v = ENNReal.ofReal
      (∑ p ∈ S, 1 / 2 * (L.rate p.2.1 p.1 p.2.2 : ℝ) * (v p.1 - v p.2.2) ^ 2) := by
    rw [energySum_eq_tsum_prod, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine tsum_eq_sum fun p hp => ?_
    rcases hout p hp with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  have hbal : ∑ p ∈ S, (L.rate p.2.1 p.1 p.2.2 : ℝ) * v p.1 ^ 2 =
      ∑ p ∈ S, (L.rate p.2.1 p.1 p.2.2 : ℝ) * v p.2.2 ^ 2 := by
    have key : ∀ g : V × (ι × V) → V, (∀ p, p ∉ S → L.rate p.2.1 p.1 p.2.2 = 0 ∨ v (g p) = 0) →
        ∑' p : V × (ι × V), (L.rate p.2.1 p.1 p.2.2 : ℝ≥0∞) * ENNReal.ofReal (v (g p) ^ 2) =
          ENNReal.ofReal (∑ p ∈ S, (L.rate p.2.1 p.1 p.2.2 : ℝ) * v (g p) ^ 2) := by
      intro g hg
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
        tsum_eq_sum (s := S) fun p hp => by
          rcases hg p hp with h | h <;> simp [h]]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    have h := tsum_rate_mul_source_eq_target hL fun y => ENNReal.ofReal (v y ^ 2)
    rw [key (fun p => p.1) fun p hp => (hout p hp).imp_right And.left,
      key (fun p => p.2.2) fun p hp => (hout p hp).imp_right And.right] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)).1 h
  have hop : ∑ x ∈ F, v x * L.op v x =
      ∑ p ∈ S, v p.1 * ((L.rate p.2.1 p.1 p.2.2 : ℝ) * (v p.1 - v p.2.2)) := by
    have h1 : ∑ x ∈ F, v x * L.op v x = ∑ p ∈ F.sigma (outSet hL),
        v p.1 * ((L.rate p.2.1 p.1 p.2.2 : ℝ) * (v p.1 - v p.2.2)) := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun x _ => by rw [op_eq_sum hL, Finset.mul_sum]
    rw [h1]
    refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1, p.2)) ?_ ?_ ?_ fun _ _ _ => rfl
    · rintro ⟨x, e⟩ hp hne
      simp only [Finset.mem_sigma] at hp
      simp only [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_coe]
      refine ⟨fun h => hne ?_, Or.inl hp.1⟩
      simp [h]
    · rintro ⟨x, e⟩ _ _ ⟨x', e'⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rintro ⟨x, e⟩ hp hne
      have hx : x ∈ F := by
        by_contra h
        exact hne (by simp [hv x h])
      have he : e ∈ outSet hL x := by
        by_contra h
        exact hne (by simp [rate_eq_zero_of_notMem_outSet hL h])
      exact ⟨⟨x, e⟩, Finset.mem_sigma.2 ⟨hx, he⟩, hne, rfl⟩
  refine ⟨hE ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hE, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity), hop, ← sub_eq_zero,
    ← Finset.sum_sub_distrib]
  have : ∀ p ∈ S, v p.1 * ((L.rate p.2.1 p.1 p.2.2 : ℝ) * (v p.1 - v p.2.2)) -
      1 / 2 * (L.rate p.2.1 p.1 p.2.2 : ℝ) * (v p.1 - v p.2.2) ^ 2 =
      1 / 2 * ((L.rate p.2.1 p.1 p.2.2 : ℝ) * v p.1 ^ 2 -
        (L.rate p.2.1 p.1 p.2.2 : ℝ) * v p.2.2 ^ 2) := fun p _ => by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_sub_distrib, hbal, sub_self,
    mul_zero]

/-- On an infinite network on which only constants have zero energy, a function with finite support
and `Σ_x v 𝖠v ≤ 0` vanishes. -/
theorem eq_zero_of_sum_mul_op_nonpos [Infinite V] (hL : L.IsRegular)
    (hconst : ∀ v : V → ℝ, L.energySum v = 0 → ∀ x y, v x = v y) {v : V → ℝ} {F : Finset V}
    (hv : ∀ x ∉ F, v x = 0) (h : ∑ x ∈ F, v x * L.op v x ≤ 0) : v = 0 := by
  obtain ⟨hfin, heq⟩ := energy_identity hL hv
  have h0 : L.energySum v = 0 := by
    rw [heq] at h
    have := le_antisymm h ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).1 this).resolve_right hfin
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset F
  funext x
  rw [hconst v h0 x y, hv y hy, Pi.zero_apply]

/-- The maximum principle: `v ≤ 0` if `v⁺` has finite support and `𝖠v ≤ 0` where `v > 0`. -/
theorem le_zero_of_op_nonpos [Infinite V] (hL : L.IsRegular)
    (hconst : ∀ v : V → ℝ, L.energySum v = 0 → ∀ x y, v x = v y) {v : V → ℝ} {F : Finset V}
    (hv : ∀ x ∉ F, v x ≤ 0) (h : ∀ x, 0 < v x → L.op v x ≤ 0) (x : V) : v x ≤ 0 := by
  set w : V → ℝ := fun y => max (v y) 0 with hw
  have hw0 : ∀ y ∉ F, w y = 0 := fun y hy => max_eq_right (hv y hy)
  have : w = 0 := by
    refine eq_zero_of_sum_mul_op_nonpos hL hconst hw0 (Finset.sum_nonpos fun y _ => ?_)
    rcases le_or_gt (v y) 0 with hy | hy
    · simp [hw, max_eq_right hy]
    · have hwy : w y = v y := max_eq_left hy.le
      have hle : L.op w y ≤ L.op v y := by
        rw [op_eq_sum hL, op_eq_sum hL]
        refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        rw [hwy]
        exact sub_le_sub_left (le_max_left _ _) _
      rw [hwy]
      exact mul_nonpos_of_nonneg_of_nonpos hy.le (hle.trans (h y hy))
  have := congrFun this x
  exact (le_max_left (v x) 0).trans this.le

end HDHC.W3
