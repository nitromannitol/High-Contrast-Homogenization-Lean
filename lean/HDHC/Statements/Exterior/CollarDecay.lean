module

public import HDHC.Defs.Exterior.ThinBox

/-!
# Decay behind a collar of stopped nodes

Proof of E39 for `U < R`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (10.9), with `k₀ = 20` steps. `𝒯` is a network with nodes as in `HasNodes`. The voltage `w` on
the terminals, with an extension `wh z` to the nodes of each cell, is at most one; it is zero at
the nodes of depth at most `k(√U)` in the cells of the collar `𝖡₄(y) \ 𝖡₃(y)`; and it solves the
equation at the terminals inside `𝖡₆(y)` and at all other nodes of its cells. Then the energy in
`𝖡₃(y)` is at most `C H_*^C U^{-27/4}`. The components of `𝒯` without a terminal need not be
removed. -/
def CollarDecay.Stmt : Prop :=
  ∀ q : ThinConst, q.IsValid → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
      ∀ (N : ℕ) (T : S → RefinedMap 4 n q.b N),
        (∀ᵐ x ∂D.V.law, ∀ z,
          IsNodeNetwork (√D.F.U) (q.c₄ * D.V.weight (x z) ^ q.c₄) (T (x z)) (D.F.net (x z))) →
        ∀ᵐ x ∂D.V.law, ∀ (y : Vec 4) (h : ℝ), (∀ z ∈ D.box 6 y, D.V.weight (x z) ≤ h) →
          let L : (Fin 4 → ℤ) → RefinedMap 4 n q.b N := fun z =>
            if D.side then (D.F.U⁻¹ • T (x z))ᵀ else D.F.U⁻¹ • T (x z)
          ∀ (w : Contact 4 n → ℝ) (wh : (Fin 4 → ℤ) → InnerNode 4 q.b N → ℝ),
            (∀ c, |w c| ≤ 1) → (∀ z i, |wh z i| ≤ 1) →
            (∀ z ∈ D.box 4 y, z ∉ D.box 3 y → ∀ i, i.depth ≤ nodeDepth (√D.F.U) → wh z i = 0) →
            (∀ z ∈ D.box 6 y, ∀ i,
              (z ∈ D.box 4 y → z ∉ D.box 3 y → nodeDepth (√D.F.U) < i.depth) →
              (L z *ᵥ Sum.elim (cellVolt w z) (wh z)) (Sum.inr i) = 0) →
            (∀ c ∈ innerContacts n (D.box 6 y),
              glueSum (fun z a => (L z *ᵥ Sum.elim (cellVolt w z) (wh z)) (Sum.inl a)) c +
                D.t⁻¹ * D.m x c * w c = 0) →
            ∑' z : D.box 3 y, energy (L z.1) (Sum.elim (cellVolt w z.1) (wh z.1)) ≤
              C * h ^ C * D.F.U ^ (-(27 / 4) : ℝ)

end HDHC
