module

public import HDHC.Proofs.Network.PriceAttained.Algebra
public import HDHC.Statements.Network.PriceAttained
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The dual energy is finite and attained

Target `PriceAttained.Stmt`.

The equation `S s = k` is solved through the injective map `v ↦ S v + (Σ v) 1`. For a solution `s`,
`2 ⟨k, f⟩ - S(f) = S(s) - S(f - s)`.
-/

@[expose] public section

open Matrix

namespace HDHC

namespace PriceN2

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

/-- For an irreducible network the equation `S s = k` has a solution if `k` has total zero. -/
theorem exists_symPart_solution (hn : IsNetwork Λ) (hi : IsIrreducible Λ) {k : X → ℝ}
    (hk : IsZeroTotal k) : ∃ s : X → ℝ, symPart Λ *ᵥ s = k := by
  let T : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun v => symPart Λ *ᵥ v + fun _ => ∑ y, v y
      map_add' := fun v w => by
        funext x
        simp only [mulVec_add, Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v => by
        funext x
        simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          RingHom.id_apply]
        ring }
  have hT : ∀ v, T v = symPart Λ *ᵥ v + fun _ => ∑ y, v y := fun _ => rfl
  have htot : ∀ v, ∑ x, T v x = Fintype.card X * ∑ y, v y := fun v => by
    simp only [hT, Pi.add_apply, Finset.sum_add_distrib]
    rw [isZeroTotal_symPart_mulVec hn v]
    simp
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    funext x
    have hcard : (Fintype.card X : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨x⟩).ne'
    have hsum : ∑ y, v y = 0 := by
      have h1 := htot v
      rw [hv] at h1
      simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hcard
    have hS : symPart Λ *ᵥ v = 0 := by
      rw [hT, hsum] at hv
      rwa [show (fun _ : X => (0 : ℝ)) = 0 from rfl, add_zero] at hv
    have hc : ∀ y, v y = v x := fun y => hi v (by rw [energy_eq_dot_symPart, hS,
      dotProduct_zero]) y x
    rw [Finset.sum_congr rfl fun y _ => hc y] at hsum
    simpa [hcard] using hsum
  obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 hinj k
  refine ⟨s, ?_⟩
  have hsum : ∑ y, s y = 0 := by
    cases isEmpty_or_nonempty X
    · simp
    · have h1 := htot s
      rw [hs, hk] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [hT, hsum] at hs
  rwa [show (fun _ : X => (0 : ℝ)) = 0 from rfl, add_zero] at hs

/-- The supremum in the dual energy of `S s` is a maximum, with the value `S(s)`. -/
theorem isGreatest_dualEnergy (hn : IsNetwork Λ) (s : X → ℝ) :
    IsGreatest (Set.range fun f : X → ℝ => 2 * ((symPart Λ *ᵥ s) ⬝ᵥ f) - energy Λ f)
      (energy Λ s) := by
  have h : ∀ f : X → ℝ, 2 * ((symPart Λ *ᵥ s) ⬝ᵥ f) - energy Λ f =
      energy Λ s - energy Λ (f - s) := fun f => by
    rw [energy_sub, dotProduct_comm]
    ring
  refine ⟨⟨s, ?_⟩, ?_⟩
  · simp only [h, sub_self, energy_zero_vec, sub_zero]
  · rintro _ ⟨f, rfl⟩
    simp only [h]
    exact sub_le_self _ (hn.energy_nonneg _)

theorem dualEnergy_symPart_mulVec (hn : IsNetwork Λ) (s : X → ℝ) :
    dualEnergy Λ (symPart Λ *ᵥ s) = energy Λ s :=
  (isGreatest_dualEnergy hn s).csSup_eq

/-- The price through a solution of `S s = h - 𝖪 f`. -/
theorem price_eq_of_solution (hn : IsNetwork Λ) {f h s : X → ℝ}
    (hs : symPart Λ *ᵥ s = h - antiPart Λ *ᵥ f) : price Λ f h = energy Λ f + energy Λ s := by
  rw [price, ← hs, dualEnergy_symPart_mulVec hn]

/-- A solution of `S s = h - 𝖪 f` exists for a current `h` of total zero. -/
theorem exists_price_solution (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ) {h : X → ℝ}
    (hh : IsZeroTotal h) : ∃ s : X → ℝ, symPart Λ *ᵥ s = h - antiPart Λ *ᵥ f :=
  exists_symPart_solution hn hi (isZeroTotal_sub hh (isZeroTotal_antiPart_mulVec hn f))

end PriceN2

open PriceN2 in
theorem PriceAttained.proof : PriceAttained.Stmt := by
  intro X _ Λ hn hi k hk
  obtain ⟨s₀, hs₀⟩ := exists_symPart_solution hn hi hk
  have hval : ∀ s : X → ℝ, symPart Λ *ᵥ s = k →
      dualEnergy Λ k = energy Λ s ∧ dualEnergy Λ k = k ⬝ᵥ s := by
    intro s hs
    have h1 : dualEnergy Λ k = energy Λ s := by rw [← hs, dualEnergy_symPart_mulVec hn]
    exact ⟨h1, by rw [h1, energy_eq_dot_symPart, hs, dotProduct_comm]⟩
  refine ⟨?_, ⟨s₀, hs₀⟩, hval, fun s s' hs hs' => ?_, fun h0 => ?_⟩
  · rw [← hs₀]
    exact (isGreatest_dualEnergy hn s₀).bddAbove
  · have h1 : energy Λ (s' - s) = 0 := by
      rw [energy_eq_dot_symPart, mulVec_sub, hs, hs', sub_self, dotProduct_zero]
    cases isEmpty_or_nonempty X with
    | inl _ => exact ⟨0, fun x => isEmptyElim x⟩
    | inr h =>
      obtain ⟨x₀⟩ := h
      refine ⟨s' x₀ - s x₀, fun x => ?_⟩
      have h2 := hi _ h1 x x₀
      simp only [Pi.sub_apply] at h2
      linear_combination h2
  · have h1 : energy Λ s₀ = 0 := by rw [← (hval s₀ hs₀).1, h0]
    cases isEmpty_or_nonempty X with
    | inl _ => exact Subsingleton.elim _ _
    | inr h =>
      obtain ⟨x₀⟩ := h
      have h2 : s₀ = fun _ => s₀ x₀ := funext fun x => hi _ h1 x x₀
      rw [← hs₀, h2, symPart_mulVec_const hn]

end HDHC
