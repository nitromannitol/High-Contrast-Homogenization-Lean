module

public import HDHC.Defs.Network.Class
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The maps at all levels, from one map

Node P4.1-core, the part that does not mention the coefficient.
-/

@[expose] public section

namespace HDHC

/-- P4.1-core for one map: at fixed mesh and top level `R` there is one family of maps
`net p i`, indexed by the paths `p` of levels below `R`, such that
* `net p i` is a Borel function of the map at level `R`, and `net [] i` is that map;
* if the map at level `R` is in the class with the constant `2^i`, then the map at the end of a path
  with `k` steps is in the class with the constant `c_k (2^i)^{c_k}`;
* the map at the end of a path compares with the one before it as in (4.3), with the numerical
  constants given there.

The numbers `c_k` depend on `d` and `k` only. The path of a vertex determines its map, so adding
vertices to a tree of levels does not change the maps already built. -/
def LevelNetworks.Stmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℕ → ℝ, (∀ k, 1 ≤ c k) ∧
    ∀ (n : ℕ) (R : ℝ), 1 ≤ R →
      ∃ net : List ℝ → ℕ → CellMap d n → CellMap d n,
        (∀ p i, Measurable (net p i)) ∧ (∀ i Λ, net [] i Λ = Λ) ∧
        ∀ (i : ℕ) (Λ : CellMap d n), InClass (√R) (2 ^ i) Λ →
          ∀ p : List ℝ, IsLevelPath R p →
            InClass (√(pathLevel R p)) (c p.length * ((2 : ℝ) ^ i) ^ c p.length) (net p i Λ) ∧
            IsIrreducible (net p i Λ) ∧
            ∀ U : ℝ, 1 ≤ U → U < pathLevel R p →
              (∀ f : Terminal d n → ℝ,
                energy (net (U :: p) i Λ) f ≤
                  128 * √(pathLevel R p / U) * energy (net p i Λ) f ∧
                energy (net p i Λ) f ≤
                  128 * √(pathLevel R p / U) * energy (net (U :: p) i Λ) f) ∧
              (∀ z f : Terminal d n → ℝ,
                |pairing (net (U :: p) i Λ) z f + pairing (net p i Λ) f z| ≤
                  12 * √(√(pathLevel R p / U)) *
                    √(energy (net p i Λ) z * energy (net (U :: p) i Λ) f)) ∧
              ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
                price (net (U :: p) i Λ) f h ≤
                  2000 * √(pathLevel R p / U) * price (net p i Λ) f h ∧
                price (net p i Λ) f h ≤
                  2000 * √(pathLevel R p / U) * price (net (U :: p) i Λ) f h

end HDHC
