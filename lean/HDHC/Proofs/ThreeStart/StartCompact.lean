module

public import HDHC.Statements.ThreeStart.StartCompact
public import HDHC.Statements.Compact.CompactStart
public import HDHC.Proofs.ThreeStart.StartFlat

/-!
# The start of the induction, d = 3

Target `StartCompact.Stmt`.

`CompactStart` (C13b) with `β = 4`, `e = 1/2`, `s = 3`, `b₀ = 1/2`: the flat estimate is
`StartFlat`, and DEC is `LevelDecay` with `a = 1/4`, `θ₀ = 5`.

The statement `CompactStart` is a hypothesis.
-/

public section

namespace HDHC

/-- **T3.4**: `𝒞(4, 2)` for `d = 3` with the shape exponent `1/2`. -/
theorem StartCompact.proof_of (hstart : CompactStart.Stmt) : StartCompact.Stmt := by
  intro 𝔟 E₀ hE₀
  refine hstart 3 𝔟 E₀ 4 (1 / 2) 3 (1 / 2) le_rfl hE₀
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (fun c hc => StartFlat.proof 𝔟 c hc) fun c hc => ⟨1 / 4, 5, by norm_num, by norm_num, ?_⟩
  refine LevelDecay.proof 3 𝔟 c (1 / 4) 5 le_rfl hc (by norm_num) ?_ (by norm_num)
  exact lt_min (by norm_num) (by norm_num)

end HDHC
