module

public import HDHC.Defs.Compact.Level

/-!
# Chains of reductions
-/

@[expose] public section


namespace HDHC

/-- D3, N3: class constants of chains. The networks come from `LevelNetworks`, with the index `i`
least such that `2^i ≥ c H^c`; the mean matrices of the lower levels from `LimitVoltage` and
`MeanPrice`. -/
def ChainExistence.Stmt : Prop :=
  ∀ (d : ℕ) (𝔟 : CompactBase), 3 ≤ d → 2000 ≤ 𝔟.compare → ∃ cN, IsChainConst d 𝔟 cN

end HDHC
