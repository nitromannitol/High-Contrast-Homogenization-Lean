module

public import HDHC.Proofs.Walk.SquareIdentity.Rate
public import HDHC.Statements.Walk.SquareIdentity

/-!
# The square identity

Target `SquareIdentity.Stmt`.

`Γ_{Lᵀ}(v) - v Lᵀv = -½ Lᵀ(v²)`, then `⟨g, Lᵀ f⟩ = ⟨f, L g⟩` by balance, and
`Γ_L(h) - (h - a) L h = -½ L((h - a)²)`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {ι V : Type*} {L : RateNetwork ι V}

/-- The rate families with a factor which vanishes unless one of the two ends is in the finite set
`S` are summable. -/
private theorem summable_of_ends (hL : L.IsRegular) {S : Set V} (hS : S.Finite)
    (F : V × ι × V → ℝ)
    (hF : ∀ p, F p ≠ 0 → (L.rate p.2.1 p.1 p.2.2 ≠ 0 ∨ L.rate p.2.1 p.2.2 p.1 ≠ 0) ∧
      (p.1 ∈ S ∨ p.2.2 ∈ S)) : Summable F := by
  refine summable_of_hasFiniteSupport ?_
  have h1 : (⋃ x ∈ S, (fun e : ι × V => (x, e.1, e.2)) ''
      ({e : ι × V | L.rate e.1 x e.2 ≠ 0} ∪ {e : ι × V | L.rate e.1 e.2 x ≠ 0})).Finite :=
    hS.biUnion fun x _ => ((hL.finite_out x).union (hL.finite_in x)).image _
  have h2 : (⋃ y ∈ S, (fun e : ι × V => (e.2, e.1, y)) ''
      ({e : ι × V | L.rate e.1 y e.2 ≠ 0} ∪ {e : ι × V | L.rate e.1 e.2 y ≠ 0})).Finite :=
    hS.biUnion fun y _ => ((hL.finite_out y).union (hL.finite_in y)).image _
  refine (h1.union h2).subset fun p hp => ?_
  obtain ⟨hr, hx | hy⟩ := hF p hp
  · exact Or.inl (Set.mem_biUnion hx ⟨(p.2.1, p.2.2), hr, rfl⟩)
  · exact Or.inr (Set.mem_biUnion hy ⟨(p.2.1, p.1), hr.symm, rfl⟩)

/-- `⟨g, Lᵀ f⟩ = ⟨f, L g⟩` if `f` or `g` has finite support. -/
theorem tsum_mul_transpose_op (hL : L.IsRegular) (f g : V → ℝ)
    (hfin : f.support.Finite ∨ g.support.Finite) :
    ∑' x, g x * L.transpose.op f x = ∑' x, f x * L.op g x := by
  obtain ⟨S, hS, hf0⟩ : ∃ S : Set V, S.Finite ∧ ((∀ x ∉ S, f x = 0) ∨ ∀ x ∉ S, g x = 0) := by
    rcases hfin with h | h
    · exact ⟨_, h, Or.inl fun x hx => Function.notMem_support.1 hx⟩
    · exact ⟨_, h, Or.inr fun x hx => Function.notMem_support.1 hx⟩
  have hends : ∀ x y : V, ∀ a b : ℝ, (a = f x ∨ a = f y) → (b = g x ∨ b = g y) →
      (a = f x → b = g x → x ∈ S) → (a = f y → b = g y → y ∈ S) → a * b ≠ 0 →
      x ∈ S ∨ y ∈ S := by
    intro x y a b ha hb h1 h2 hab
    by_contra h
    rw [not_or] at h
    rcases hf0 with hf0 | hg0
    · refine left_ne_zero_of_mul hab ?_
      rcases ha with rfl | rfl
      · exact hf0 x h.1
      · exact hf0 y h.2
    · refine right_ne_zero_of_mul hab ?_
      rcases hb with rfl | rfl
      · exact hg0 x h.1
      · exact hg0 y h.2
  have hdiag : ∀ x, f x * g x ≠ 0 → x ∈ S := by
    intro x hx
    by_contra h
    rcases hf0 with hf0 | hg0
    · exact left_ne_zero_of_mul hx (hf0 x h)
    · exact right_ne_zero_of_mul hx (hg0 x h)
  have hoff : ∀ x y, f x * g y ≠ 0 → x ∈ S ∨ y ∈ S := by
    intro x y hxy
    rcases hf0 with hf0 | hg0
    · exact Or.inl (by_contra fun h => left_ne_zero_of_mul hxy (hf0 x h))
    · exact Or.inr (by_contra fun h => right_ne_zero_of_mul hxy (hg0 y h))
  -- the four families
  set A₁ : V × ι × V → ℝ := fun p => (L.rate p.2.1 p.2.2 p.1 : ℝ) * (f p.1 * g p.1) with hA₁
  set A₂ : V × ι × V → ℝ := fun p => (L.rate p.2.1 p.2.2 p.1 : ℝ) * (f p.2.2 * g p.1) with hA₂
  set B₁ : V × ι × V → ℝ := fun p => (L.rate p.2.1 p.1 p.2.2 : ℝ) * (f p.1 * g p.1) with hB₁
  set B₂ : V × ι × V → ℝ := fun p => (L.rate p.2.1 p.1 p.2.2 : ℝ) * (f p.1 * g p.2.2) with hB₂
  have hr : ∀ {r : ℝ≥0} {t : ℝ}, (r : ℝ) * t ≠ 0 → r ≠ 0 ∧ t ≠ 0 := fun h =>
    ⟨fun h0 => left_ne_zero_of_mul h (by simp [h0]), right_ne_zero_of_mul h⟩
  have sA₁ : Summable A₁ := summable_of_ends hL hS _ fun p hp =>
    ⟨Or.inr (hr hp).1, Or.inl (hdiag _ (hr hp).2)⟩
  have sB₁ : Summable B₁ := summable_of_ends hL hS _ fun p hp =>
    ⟨Or.inl (hr hp).1, Or.inl (hdiag _ (hr hp).2)⟩
  have sA₂ : Summable A₂ := summable_of_ends hL hS _ fun p hp =>
    ⟨Or.inr (hr hp).1, (hoff _ _ (hr hp).2).symm⟩
  have sB₂ : Summable B₂ := summable_of_ends hL hS _ fun p hp =>
    ⟨Or.inl (hr hp).1, hoff _ _ (hr hp).2⟩
  have hsum : ∀ F : V × ι × V → ℝ, Summable F → ∑' p, F p = ∑' x, ∑' e : ι × V, F (x, e) :=
    fun F hF => hF.tsum_prod' fun x => hF.prod_factor x
  have h1 : ∑' x, g x * L.transpose.op f x = ∑' p, A₁ p - ∑' p, A₂ p := by
    rw [← sA₁.tsum_sub sA₂, hsum _ (sA₁.sub sA₂)]
    refine tsum_congr fun x => ?_
    rw [RateNetwork.op, ← tsum_mul_left]
    refine tsum_congr fun e => ?_
    simp only [hA₁, hA₂, RateNetwork.transpose]
    ring
  have h2 : ∑' x, f x * L.op g x = ∑' p, B₁ p - ∑' p, B₂ p := by
    rw [← sB₁.tsum_sub sB₂, hsum _ (sB₁.sub sB₂)]
    refine tsum_congr fun x => ?_
    rw [RateNetwork.op, ← tsum_mul_left]
    refine tsum_congr fun e => ?_
    simp only [hB₁, hB₂]
    ring
  have h3 : ∑' p, A₁ p = ∑' p, B₁ p := by
    rw [hsum _ sA₁, hsum _ sB₁]
    refine tsum_congr fun x => ?_
    simp only [hA₁, hB₁]
    rw [tsum_mul_right, tsum_mul_right]
    congr 1
    have h4 : ∀ M : RateNetwork ι V, (M.totalRate x).toReal = ∑' e : ι × V,
        (M.rate e.1 x e.2 : ℝ) := fun M => by
      rw [RateNetwork.totalRate, ENNReal.tsum_toReal_eq fun _ => ENNReal.coe_ne_top]
      rfl
    have h5 := h4 L.transpose
    rw [← hL.balance x, h4 L] at h5
    exact h5.symm
  have h6 : ∑' p, A₂ p = ∑' p, B₂ p := by
    let σ : V × ι × V ≃ V × ι × V :=
      { toFun := fun p => (p.2.2, p.2.1, p.1)
        invFun := fun p => (p.2.2, p.2.1, p.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← σ.tsum_eq B₂]
    refine tsum_congr fun p => ?_
    simp only [σ, hA₂, hB₂, Equiv.coe_fn_mk]
  rw [h1, h2, h3, h6]

end WalkW5

theorem SquareIdentity.proof : SquareIdentity.Stmt := by
  intro ι V _ _ L hL h v a hfin
  set g : V → ℝ := fun y => (h y - a) ^ 2 with hg
  have hLT := WalkW5.isRegular_transpose hL
  -- `Γ_L(h) - (h - a) L h = -½ L g`
  have hpt : ∀ x, L.gamma h x - (h x - a) * L.op h x = -(1 / 2) * L.op g x := by
    intro x
    have h1 : L.gamma h x = L.gamma (fun y => h y - a) x := by
      simp only [RateNetwork.gamma, sub_sub_sub_cancel_right]
    have h2 : L.op (fun y => h y - a) x = L.op h x := by
      simp only [RateNetwork.op, sub_sub_sub_cancel_right]
    rw [h1, WalkW5.gamma_eq_op hL, h2, hg]
    ring
  have h2 : -(1 / 2) * ∑' x, v x ^ 2 * L.op g x =
      ∑' x, v x ^ 2 * (L.gamma h x - (h x - a) * L.op h x) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by rw [hpt]; ring
  have h1 : ∑' x, (h x - a) ^ 2 * (L.transpose.gamma v x - v x * L.transpose.op v x) =
      -(1 / 2) * ∑' x, v x ^ 2 * L.op g x := by
    have h3 : ∀ x, (h x - a) ^ 2 * (L.transpose.gamma v x - v x * L.transpose.op v x) =
        -(1 / 2) * (g x * L.transpose.op (fun y => v y ^ 2) x) := by
      intro x
      rw [WalkW5.gamma_eq_op hLT, hg]
      ring
    rw [tsum_congr h3, tsum_mul_left, WalkW5.tsum_mul_transpose_op hL]
    rcases hfin with hv | hh
    · refine Or.inl (hv.subset fun x hx h0 => hx ?_)
      simp [h0]
    · refine Or.inr (hh.subset fun x hx h0 => hx ?_)
      simp [hg, h0]
  -- the two sums over `x` are finite
  obtain ⟨hs1, hs2⟩ : Summable (fun x => v x ^ 2 * L.gamma h x) ∧
      Summable (fun x => v x ^ 2 * ((h x - a) * L.op h x)) := by
    rcases hfin with hv | hh
    · constructor <;>
      · refine summable_of_hasFiniteSupport (hv.subset fun x hx h0 => hx ?_)
        simp [h0]
    · constructor
      · have h3 : ((fun x => h x - a).support ∪ ⋃ y ∈ (fun x => h x - a).support,
            (fun e : ι × V => e.2) '' {e : ι × V | L.rate e.1 e.2 y ≠ 0}).Finite :=
          hh.union (hh.biUnion fun y _ => (hL.finite_in y).image _)
        refine summable_of_hasFiniteSupport (h3.subset fun x hx => ?_)
        by_contra h4
        rw [Set.mem_union, not_or] at h4
        refine hx (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
          ((tsum_congr fun e => ?_).trans tsum_zero)))
        by_cases h5 : L.rate e.1 x e.2 = 0
        · simp [h5]
        have hx0 : h x - a = 0 := Function.notMem_support.1 h4.1
        have hy0 : h e.2 - a = 0 := by
          by_contra h6
          exact h4.2 (Set.mem_biUnion (x := e.2) h6 ⟨(e.1, x), h5, rfl⟩)
        rw [show h x - h e.2 = 0 by linarith, zero_pow two_ne_zero, mul_zero]
      · refine summable_of_hasFiniteSupport (hh.subset fun x hx h0 => hx ?_)
        simp only at h0
        simp [h0]
  have hsplit : ∀ x, v x ^ 2 * (L.gamma h x - (h x - a) * L.op h x) =
      v x ^ 2 * L.gamma h x - v x ^ 2 * ((h x - a) * L.op h x) := fun x => mul_sub _ _ _
  refine ⟨h1, h2, fun hpos => ?_, fun hzero => ?_⟩
  · rw [h1, h2, tsum_congr hsplit]
    refine (hs1.sub hs2).tsum_le_tsum (fun x => sub_le_self _ ?_) hs1
    rcases eq_or_ne (v x) 0 with h0 | h0
    · simp [h0]
    · exact mul_nonneg (sq_nonneg _) (hpos x h0)
  · rw [h1, h2]
    refine tsum_congr fun x => ?_
    rcases eq_or_ne (v x) 0 with h0 | h0
    · simp [h0]
    · rw [hzero x h0, sub_zero]

end HDHC
