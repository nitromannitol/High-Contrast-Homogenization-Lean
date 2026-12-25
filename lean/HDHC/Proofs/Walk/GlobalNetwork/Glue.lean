module

public import HDHC.Defs.Walk.Space
public import HDHC.Defs.Network.Facts

/-!
# The two cells of a terminal, and the rates of the joined network

Helpers for `GlobalNetwork.Stmt`.

* A contact is the terminal of exactly two pairs (cell, terminal of the cell).
* `glueSum f x` is the sum of the two values of `f`.
* A function on `ℤ^d` that does not change under the unit shifts is constant.
* The energy, the total rate and the operator of the joined network, by cells.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.W3

variable {d n : ℕ}

/-- The name of the contact `x` in the cell `x.1`, on a positive face. -/
def posTerm (x : Contact d n) : Terminal d n := ⟨x.2.1, true, x.2.2⟩

/-- The name of the contact `x` in the neighbor cell, on a negative face. -/
def negTerm (x : Contact d n) : Terminal d n := ⟨x.2.1, false, x.2.2⟩

/-- The second cell of the contact `x`. -/
def nextCell (x : Contact d n) : Fin d → ℤ := x.1 + Pi.single x.2.1 1

theorem ne_nextCell (x : Contact d n) : x.1 ≠ nextCell x := by
  intro h
  have := congrFun h x.2.1
  simp [nextCell] at this

theorem glue_injective (z : Fin d → ℤ) : Function.Injective (glue (n := n) z) := by
  rintro ⟨i, p, s⟩ ⟨j, q, t⟩ h
  simp only [glue, Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h2
  obtain rfl := eq_of_heq h3
  suffices p = q by rw [this]
  have h4 := congrFun h1 i
  cases p <;> cases q <;> simp at h4 ⊢
  all_goals omega

theorem glue_posTerm (x : Contact d n) : glue x.1 (posTerm x) = x := by
  simp [glue, posTerm]

theorem glue_negTerm (x : Contact d n) : glue (nextCell x) (negTerm x) = x := by
  simp [glue, negTerm, nextCell]

theorem glue_eq_iff (z : Fin d → ℤ) (a : Terminal d n) (x : Contact d n) :
    glue z a = x ↔ z = x.1 ∧ a = posTerm x ∨ z = nextCell x ∧ a = negTerm x := by
  constructor
  · rintro rfl
    obtain ⟨i, p, s⟩ := a
    cases p
    · refine Or.inr ⟨?_, rfl⟩
      simp [glue, nextCell]
    · exact Or.inl ⟨by simp [glue], rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [glue_posTerm x, glue_negTerm x]

/-- A sum over the pairs (cell, terminal) of a contact has two terms. -/
theorem tsum_glue_fiber {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (f : (Fin d → ℤ) → Terminal d n → M) (x : Contact d n) :
    ∑' z, ∑ a, (if glue z a = x then f z a else 0) =
      f x.1 (posTerm x) + f (nextCell x) (negTerm x) := by
  classical
  have h1 : ∀ a, glue x.1 a = x ↔ a = posTerm x := fun a => by
    simp [glue_eq_iff, ne_nextCell x]
  have h2 : ∀ a, glue (nextCell x) a = x ↔ a = negTerm x := fun a => by
    simp [glue_eq_iff, (ne_nextCell x).symm]
  rw [tsum_eq_sum (s := {x.1, nextCell x}), Finset.sum_pair (ne_nextCell x)]
  · simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (by simp [glue_eq_iff, hz.1, hz.2])

theorem glueSum_eq (f : (Fin d → ℤ) → Terminal d n → ℝ) (x : Contact d n) :
    glueSum f x = f x.1 (posTerm x) + f (nextCell x) (negTerm x) :=
  tsum_glue_fiber f x

/-- Neighbors share a terminal. -/
theorem glue_shared (z : Fin d → ℤ) (i : Fin d) (s : {j : Fin d // j ≠ i} → Fin (3 ^ n)) :
    glue z ⟨i, true, s⟩ = glue (z + Pi.single i 1) ⟨i, false, s⟩ := by
  simp [glue]

/-- A function on the lattice that is invariant under the unit shifts is constant. -/
theorem eq_of_forall_unit_shift {α : Type*} (c : (Fin d → ℤ) → α)
    (h : ∀ z i, c (z + Pi.single i 1) = c z) (z z' : Fin d → ℤ) : c z = c z' := by
  let G : AddSubgroup (Fin d → ℤ) :=
    { carrier := {w | ∀ z, c (z + w) = c z}
      zero_mem' := fun z => by rw [add_zero]
      add_mem' := fun {a b} ha hb z => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha z => by rw [← ha (z + -a), neg_add_cancel_right] }
  have hG : z' - z ∈ G := by
    rw [← Finset.univ_sum_single (z' - z)]
    refine sum_mem fun i _ => ?_
    have h1 : (Pi.single i 1 : Fin d → ℤ) ∈ G := fun w => h w i
    have h2 := G.zsmul_mem h1 ((z' - z) i)
    rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h2
  have := hG z
  rwa [add_sub_cancel, eq_comm] at this

theorem mem_latticeBox {k : ℕ} {z z' : Fin d → ℤ} :
    z' ∈ latticeBox k z ↔ ∀ i, z i - k ≤ z' i ∧ z' i ≤ z i + k := by
  simp [latticeBox, Finset.mem_Icc, Pi.le_def, forall_and]

theorem glue_fst_mem (z : Fin d → ℤ) (a : Terminal d n) : (glue z a).1 ∈ latticeBox 1 z := by
  rw [mem_latticeBox]
  intro i
  obtain ⟨j, p, s⟩ := a
  cases p
  · have h1 : (glue z (⟨j, false, s⟩ : Terminal d n)).1 = z - Pi.single j 1 := rfl
    rw [h1, Pi.sub_apply]
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hij]; omega
  · have h1 : (glue z (⟨j, true, s⟩ : Terminal d n)).1 = z := rfl
    rw [h1]; omega

/-! ## Rates -/

variable {A : (Fin d → ℤ) → CellMap d n}

theorem coe_rate_eq (z : Fin d → ℤ) (hA : IsNetwork (A z)) (x y : Contact d n) :
    ((globalNet A).rate z x y : ℝ) =
      ∑ a, ∑ b, if glue z a = x ∧ glue z b = y ∧ a ≠ b then -A z a b else 0 := by
  simp only [globalNet, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · exact Real.coe_toNNReal _ (neg_nonneg.2 (hA.offDiag_nonpos a b h.2.2))
  · rfl

theorem exists_glue_of_rate_ne_zero {z : Fin d → ℤ} {x y : Contact d n}
    (h : (globalNet A).rate z x y ≠ 0) : ∃ a b, glue z a = x ∧ glue z b = y := by
  by_contra hc
  refine h (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right fun h' => ?_)
  exact hc ⟨a, b, h'.1, h'.2.1⟩

theorem coe_rate_ennreal (z : Fin d → ℤ) (x y : Contact d n) :
    ((globalNet A).rate z x y : ℝ≥0∞) =
      ∑ a, ∑ b, if glue z a = x ∧ glue z b = y ∧ a ≠ b then ENNReal.ofReal (-A z a b) else 0 := by
  simp only [globalNet, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rfl
  · rfl

/-- A sum against the rates of one cell is a sum over its pairs of terminals. -/
theorem tsum_rate_mul (z : Fin d → ℤ)
    (g : Contact d n → Contact d n → ℝ≥0∞) :
    ∑' p : Contact d n × Contact d n, ((globalNet A).rate z p.1 p.2 : ℝ≥0∞) * g p.1 p.2 =
      ∑ a, ∑ b, if a ≠ b then ENNReal.ofReal (-A z a b) * g (glue z a) (glue z b) else 0 := by
  classical
  simp only [coe_rate_ennreal, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tsum_eq_single (glue z a, glue z b)]
  · by_cases h : a = b <;> simp [h]
  · rintro ⟨x, y⟩ h
    rw [ite_eq_right, zero_mul]
    rintro ⟨rfl, rfl, _⟩
    exact h rfl

/-- The energy of one cell of the joined network is the energy of the cell map. -/
theorem cellEnergy_globalNet (z : Fin d → ℤ) (hA : IsNetwork (A z)) (v : Contact d n → ℝ) :
    (globalNet A).cellEnergy z v = ENNReal.ofReal (cellE A z v) := by
  have h1 : (globalNet A).cellEnergy z v = ∑' p : Contact d n × Contact d n,
      ((globalNet A).rate z p.1 p.2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 * (v p.1 - v p.2) ^ 2) := by
    refine tsum_congr fun p => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 1
    ring
  have h2 : ∀ a b : Terminal d n, (if a ≠ b then
        ENNReal.ofReal (-A z a b) *
          ENNReal.ofReal (1 / 2 * (v (glue z a) - v (glue z b)) ^ 2) else 0) =
      ENNReal.ofReal (1 / 2 * (-A z a b * (v (glue z a) - v (glue z b)) ^ 2)) := by
    intro a b
    split_ifs with h
    · rw [← ENNReal.ofReal_mul (neg_nonneg.2 (hA.offDiag_nonpos a b h))]
      congr 1
      ring
    · rw [not_not.1 h]
      simp
  have h3 : ∀ a b : Terminal d n,
      0 ≤ 1 / 2 * (-A z a b * (v (glue z a) - v (glue z b)) ^ 2) := by
    intro a b
    by_cases h : a = b
    · simp [h]
    · exact mul_nonneg (by norm_num)
        (mul_nonneg (neg_nonneg.2 (hA.offDiag_nonpos a b h)) (sq_nonneg _))
  rw [h1, tsum_rate_mul z fun x y => ENNReal.ofReal (1 / 2 * (v x - v y) ^ 2)]
  simp only [h2]
  rw [cellE, hA.energy_eq]
  simp only [Real.norm_eq_abs, sq_abs, cellVolt, Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => h3 a b]
  exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_sum_of_nonneg fun b _ => h3 a b).symm

theorem finite_out_globalNet (x : Contact d n) :
    {e : (Fin d → ℤ) × Contact d n | (globalNet A).rate e.1 x e.2 ≠ 0}.Finite := by
  refine ((({x.1, nextCell x} : Finset (Fin d → ℤ)).finite_toSet).biUnion fun z _ =>
    (Set.finite_range (glue (n := n) z)).image fun y => (z, y)).subset ?_
  rintro ⟨z, y⟩ h
  obtain ⟨a, b, ha, hb⟩ := exists_glue_of_rate_ne_zero h
  refine Set.mem_biUnion (x := z) ?_ ⟨y, ⟨b, hb⟩, rfl⟩
  rcases (glue_eq_iff z a x).1 ha with h | h <;> simp [h.1]

theorem globalNet_transpose (A : (Fin d → ℤ) → CellMap d n) :
    (globalNet A).transpose = globalNet fun z => (A z)ᵀ := by
  simp only [globalNet, RateNetwork.transpose, RateNetwork.mk.injEq]
  funext z x y
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ rfl rfl

theorem totalRate_globalNet (hA : ∀ z, IsNetwork (A z)) (x : Contact d n) :
    (globalNet A).totalRate x =
      ENNReal.ofReal (A x.1 (posTerm x) (posTerm x)) +
        ENNReal.ofReal (A (nextCell x) (negTerm x) (negTerm x)) := by
  classical
  rw [← tsum_glue_fiber (fun z a => ENNReal.ofReal (A z a a)) x, RateNetwork.totalRate,
    ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  have h1 : ∑' y, ((globalNet A).rate z x y : ℝ≥0∞) =
      ∑' p : Contact d n × Contact d n,
        ((globalNet A).rate z p.1 p.2 : ℝ≥0∞) * (if p.1 = x then 1 else 0) := by
    symm
    rw [ENNReal.tsum_prod', tsum_eq_single x fun x' hx' => by simp [hx']]
    simp
  rw [h1, tsum_rate_mul z fun x' _ => if x' = x then 1 else 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have h2 : ∑ b, -A z a b = 0 := by rw [Finset.sum_neg_distrib, (hA z).row_sum a, neg_zero]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at h2
    have h3 : A z a a = ∑ b ∈ Finset.univ.erase a, -A z a b := by linarith only [h2]
    rw [h3, ENNReal.ofReal_sum_of_nonneg fun b hb =>
      neg_nonneg.2 ((hA z).offDiag_nonpos a b (Finset.ne_of_mem_erase hb).symm),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ a), ite_eq_right (by simp), add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ite_eq_left (Finset.ne_of_mem_erase hb).symm, mul_one]
  · simp

theorem isRegular_globalNet (hA : ∀ z, IsNetwork (A z)) : (globalNet A).IsRegular where
  finite_out := finite_out_globalNet
  finite_in x := by
    have := finite_out_globalNet (A := fun z => (A z)ᵀ) x
    rwa [← globalNet_transpose] at this
  rate_self z x := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right fun h => ?_
    exact h.2.2 (glue_injective z (h.1.trans h.2.1.symm))
  balance x := by
    rw [totalRate_globalNet hA, globalNet_transpose,
      totalRate_globalNet (A := fun z => (A z)ᵀ) fun z => (hA z).transpose]
    rfl

theorem op_globalNet (hA : ∀ z, IsNetwork (A z)) (v : Contact d n → ℝ) (x : Contact d n) :
    (globalNet A).op v x = glueSum (fun z => A z *ᵥ cellVolt v z) x := by
  classical
  have hs : Summable fun e : (Fin d → ℤ) × Contact d n =>
      ((globalNet A).rate e.1 x e.2 : ℝ) * (v x - v e.2) := by
    refine summable_of_hasFiniteSupport ((finite_out_globalNet (A := A) x).subset fun e he => ?_)
    intro h
    exact he (by simp [h])
  rw [RateNetwork.op, hs.tsum_prod, glueSum]
  refine tsum_congr fun z => ?_
  have h1 : ∑' y, ((globalNet A).rate z x y : ℝ) * (v x - v y) =
      ∑ a, ∑ b, if glue z a = x ∧ a ≠ b then -A z a b * (v x - v (glue z b)) else 0 := by
    simp only [coe_rate_eq z (hA z), Finset.sum_mul]
    have hs1 : ∀ a b : Terminal d n, Summable fun y =>
        (if glue z a = x ∧ glue z b = y ∧ a ≠ b then -A z a b else 0) * (v x - v y) := by
      intro a b
      refine summable_of_ne_finset_zero (s := {glue z b}) fun y hy => ?_
      rw [ite_eq_right, zero_mul]
      rintro ⟨_, h, _⟩
      exact hy (by simp [h])
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hs1 a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => hs1 a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tsum_eq_single (glue z b)]
    · simp only [true_and]
      split_ifs <;> simp
    · intro y hy
      rw [ite_eq_right, zero_mul]
      rintro ⟨_, h, _⟩
      exact hy h.symm
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · have h2 : (A z *ᵥ cellVolt v z) a = ∑ b, -A z a b * (v x - v (glue z b)) := by
      have h3 : ∑ b, -A z a b * (v x - v (glue z b)) =
          ∑ b, (A z a b * v (glue z b) - A z a b * v x) :=
        Finset.sum_congr rfl fun b _ => by ring
      rw [h3, Finset.sum_sub_distrib, ← Finset.sum_mul, (hA z).row_sum a, zero_mul, sub_zero]
      rfl
    rw [h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_right (by simp), h, sub_self, mul_zero]
    · rw [ite_eq_left ⟨h, hab⟩]
  · exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h' => h h'.1

end HDHC.W3
