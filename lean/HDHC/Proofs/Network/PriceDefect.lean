module

public import HDHC.Proofs.Network.PriceAttained
public import HDHC.Statements.Network.PriceDefect

/-!
# The defect of a current is controlled by the price

Target `PriceDefect.Stmt`, used, node (2.4), item 5.

With `S s = h - 𝖪 f` one has `h - Λ f = S (s - f)`, and `S(s - f) ≤ 2 S(s) + 2 S(f)`.
-/

@[expose] public section

open Matrix

namespace HDHC

open PriceN2 in
theorem PriceDefect.proof : PriceDefect.Stmt := by
  intro X _ Λ hn hi f h z hh
  obtain ⟨s, hs⟩ := exists_price_solution hn hi f hh
  have h1 : h - Λ *ᵥ f = symPart Λ *ᵥ (s - f) := by
    rw [mulVec_sub, hs, mulVec_eq_parts Λ f]
    abel
  have h2 : energy Λ (s - f) ≤ 2 * (energy Λ f + energy Λ s) := by
    have h3 := hn.energy_nonneg (s + f)
    rw [energy_add] at h3
    rw [energy_sub]
    linarith
  rw [price_eq_of_solution hn hs, h1, dotProduct_comm, dot_symPart_comm]
  refine (sq_dot_symPart_le hn (s - f) z).trans ?_
  exact mul_le_mul_of_nonneg_right h2 (hn.energy_nonneg z)

end HDHC
