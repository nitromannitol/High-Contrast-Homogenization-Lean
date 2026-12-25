module

public import HDHC.Proofs.Network.PriceAttained
public import HDHC.Statements.Network.PriceExchange

/-!
# The exchange of a pair

Target `PriceExchange.Stmt`, node (2.4), item 2.

All identities follow from `Λ = S + 𝖪`, `Λᵀ = S - 𝖪`, the skewness of `𝖪`, and
`‖S v‖²_{S⁻¹} = S(v)`.
-/

@[expose] public section

open Matrix

namespace HDHC

open PriceN2 in
theorem PriceExchange.proof : PriceExchange.Stmt := by
  intro X _ Λ hn _ f h s fp fm hh hs hfp hfm
  have hsum : fp + fm = f := by
    rw [hfp, hfm]
    module
  have hdiff : fp - fm = s := by
    rw [hfp, hfm]
    module
  have hcur : Λ *ᵥ fp - Λᵀ *ᵥ fm = h := by
    have h1 : Λ *ᵥ fp - Λᵀ *ᵥ fm =
        symPart Λ *ᵥ (fp - fm) + antiPart Λ *ᵥ (fp + fm) := by
      rw [mulVec_eq_parts Λ fp, transpose_mulVec_eq_parts, mulVec_sub, mulVec_add]
      abel
    rw [h1, hdiff, hsum, hs, sub_add_cancel]
  have hcur' : Λ *ᵥ fp + Λᵀ *ᵥ fm = symPart Λ *ᵥ f + antiPart Λ *ᵥ s := by
    have h1 : Λ *ᵥ fp + Λᵀ *ᵥ fm =
        symPart Λ *ᵥ (fp + fm) + antiPart Λ *ᵥ (fp - fm) := by
      rw [mulVec_eq_parts Λ fp, transpose_mulVec_eq_parts, mulVec_add, mulVec_sub]
      abel
    rw [h1, hdiff, hsum]
  have hprice : price Λ f h = energy Λ f + energy Λ s := price_eq_of_solution hn hs
  have hdual : price Λ s (symPart Λ *ᵥ f + antiPart Λ *ᵥ s) = energy Λ s + energy Λ f :=
    price_eq_of_solution hn (add_sub_cancel_right _ _).symm
  refine ⟨hsum.symm, hcur.symm, ?_, ?_, ?_, ?_⟩
  · rw [hcur']
    exact isZeroTotal_add (isZeroTotal_symPart_mulVec hn f) (isZeroTotal_antiPart_mulVec hn s)
  · have hh' : h = symPart Λ *ᵥ s + antiPart Λ *ᵥ f := by rw [hs, sub_add_cancel]
    rw [hdiff, hcur', hprice, pairPairing, hh', energy_eq_dot_symPart,
      energy_eq_dot_symPart, dotProduct_add, add_dotProduct, dot_antiPart_comm Λ f s,
      dotProduct_comm (symPart Λ *ᵥ s), dotProduct_comm (antiPart Λ *ᵥ f)]
    ring
  · rw [hdiff, hcur', hdual, hprice, add_comm]
  · have h1 : f = fp + fm := hsum.symm
    have h2 : s = fp - fm := hdiff.symm
    rw [hprice, h1, h2, energy_add, energy_sub]
    ring

end HDHC
