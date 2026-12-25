module

public import HDHC.Proofs.Network.PriceValues
public import HDHC.Statements.Network.PriceDuality
public import Mathlib.Analysis.Real.Sqrt

/-!
# The price is dual to itself

Target `PriceDuality.Stmt`, node (2.4), item 1.

With `S s = h - 𝖪 f` and `S t = k - 𝖪 v` the pairing is `⟨f, S t⟩ + ⟨s, S v⟩`, and the inequality
is the Cauchy-Schwarz inequality on the product of two copies of the energy form. The maximum is
attained at a multiple of `(s, S f + 𝖪 s)`.
-/

@[expose] public section

open Matrix

namespace HDHC

namespace PriceN2

variable {X : Type*} [Fintype X] {Λ : Matrix X X ℝ}

theorem price_nonneg (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f : X → ℝ) {h : X → ℝ}
    (hh : IsZeroTotal h) : 0 ≤ price Λ f h := by
  obtain ⟨s, hs⟩ := exists_price_solution hn hi f hh
  rw [price_eq_of_solution hn hs]
  exact add_nonneg (hn.energy_nonneg f) (hn.energy_nonneg s)

/-- `𝒥(X, Y)² ≤ 𝒬(X) 𝒬(Y)`. -/
theorem sq_pairPairing_le (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (f v : X → ℝ) {h k : X → ℝ}
    (hh : IsZeroTotal h) (hk : IsZeroTotal k) :
    pairPairing f h v k ^ 2 ≤ price Λ f h * price Λ v k := by
  obtain ⟨s, hs⟩ := exists_price_solution hn hi f hh
  obtain ⟨t, ht⟩ := exists_price_solution hn hi v hk
  have hh' : h = symPart Λ *ᵥ s + antiPart Λ *ᵥ f := by rw [hs, sub_add_cancel]
  have hk' : k = symPart Λ *ᵥ t + antiPart Λ *ᵥ v := by rw [ht, sub_add_cancel]
  have hJ : pairPairing f h v k =
      f ⬝ᵥ (symPart Λ *ᵥ t) + s ⬝ᵥ (symPart Λ *ᵥ v) := by
    rw [pairPairing, hh', hk', dotProduct_add, add_dotProduct, dot_antiPart_comm Λ f v,
      dotProduct_comm (symPart Λ *ᵥ s), dot_symPart_comm Λ v s,
      dotProduct_comm (antiPart Λ *ᵥ f)]
    ring
  rw [hJ, price_eq_of_solution hn hs, price_eq_of_solution hn ht]
  have hq : ∀ x : ℝ, 0 ≤ (energy Λ t + energy Λ v) * (x * x) +
      2 * (f ⬝ᵥ (symPart Λ *ᵥ t) + s ⬝ᵥ (symPart Λ *ᵥ v)) * x +
      (energy Λ f + energy Λ s) := by
    intro x
    have h1 := hn.energy_nonneg (f + x • t)
    have h2 := hn.energy_nonneg (s + x • v)
    rw [energy_add, energy_smul_vec, mulVec_smul, dotProduct_smul, smul_eq_mul] at h1 h2
    linear_combination h1 + h2
  have h3 := discrim_le_zero hq
  rw [discrim] at h3
  nlinarith

theorem price_smul_pair (hn : IsNetwork Λ) (hi : IsIrreducible Λ) (c : ℝ) (f : X → ℝ) {h : X → ℝ}
    (hh : IsZeroTotal h) : price Λ (c • f) (c • h) = c ^ 2 * price Λ f h := by
  obtain ⟨s, hs⟩ := exists_price_solution hn hi f hh
  rw [price_eq_of_solution hn hs, price_eq_of_solution (s := c • s) hn (by
    rw [mulVec_smul, mulVec_smul, hs, smul_sub]), energy_smul_vec, energy_smul_vec, mul_add]

end PriceN2

open PriceN2 in
theorem PriceDuality.proof : PriceDuality.Stmt := by
  intro X _ Λ hn hi f h hh
  have h0 := price_nonneg hn hi f hh
  obtain ⟨s, hs⟩ := exists_price_solution hn hi f hh
  have hP := price_eq_of_solution hn hs
  refine ⟨h0, ⟨?_, ?_⟩, ?_, fun v k hk => sq_pairPairing_le hn hi f v hh hk⟩
  · -- the maximum is attained
    set g := symPart Λ *ᵥ f + antiPart Λ *ᵥ s with hg
    have hgz : IsZeroTotal g :=
      isZeroTotal_add (isZeroTotal_symPart_mulVec hn f) (isZeroTotal_antiPart_mulVec hn s)
    have hQ : price Λ s g = price Λ f h := by
      rw [hP, price_eq_of_solution (s := f) hn (by rw [hg, add_sub_cancel_right]), add_comm]
    have hJ : pairPairing f h s g = price Λ f h := by
      have hh' : h = symPart Λ *ᵥ s + antiPart Λ *ᵥ f := by rw [hs, sub_add_cancel]
      rw [hP, pairPairing, hg, hh', energy_eq_dot_symPart, energy_eq_dot_symPart,
        dotProduct_add, add_dotProduct, dot_antiPart_comm Λ f s,
        dotProduct_comm (symPart Λ *ᵥ s), dotProduct_comm (antiPart Λ *ᵥ f)]
      ring
    rcases h0.eq_or_lt with h1 | h1
    · refine ⟨0, 0, by simp [IsZeroTotal], ?_, ?_⟩
      · have h2 := price_smul_pair hn hi 0 s hgz
        rw [zero_smul, zero_smul, zero_pow two_ne_zero, zero_mul] at h2
        rw [h2]
        exact zero_le_one
      · rw [← h1]
        simp [pairPairing]
    · set c := (√(price Λ f h))⁻¹ with hc
      have hr : √(price Λ f h) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
      have hr2 : √(price Λ f h) ^ 2 = price Λ f h := Real.sq_sqrt h0
      refine ⟨c • s, c • g, isZeroTotal_smul hgz c, ?_, ?_⟩
      · rw [price_smul_pair hn hi c s hgz, hQ, hc, inv_pow, hr2, inv_mul_cancel₀ h1.ne']
      · have h2 : pairPairing f h (c • s) (c • g) = c * pairPairing f h s g := by
          simp only [pairPairing, dotProduct_smul, smul_eq_mul, mul_add]
        rw [h2, hJ, mul_pow, hc, inv_pow, hr2]
        field_simp
  · rintro r ⟨v, k, hk, hle, rfl⟩
    exact (sq_pairPairing_le hn hi f v hh hk).trans (mul_le_of_le_one_right h0 hle)
  · have h1 : h - Λ *ᵥ f = symPart Λ *ᵥ (s - f) := by
      rw [mulVec_sub, hs, mulVec_eq_parts Λ f]
      abel
    have h2 : h + Λᵀ *ᵥ f = symPart Λ *ᵥ (s + f) := by
      rw [mulVec_add, hs, transpose_mulVec_eq_parts]
      abel
    rw [hP, h1, h2, dualEnergy_symPart_mulVec hn, dualEnergy_symPart_mulVec hn, energy_sub,
      energy_add]
    ring

end HDHC
