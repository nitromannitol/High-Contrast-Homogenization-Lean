module

public import HDHC.Bridge.Descendants

/-!
# Proof of `HDHC.DescendantTranspose.Stmt`: the descendant bound for `𝐚ᵀ`

The form `A(Q)` of `𝐚ᵀ` at `(p, q)` is that of `𝐚` at `(p, -q)`, and the right side of the bound is
even in `q`. The proof is `HDHC.DescendantTranspose` of `Bridge/Descendants`.
-/

public section

namespace HDHC

theorem DescendantTranspose.proof : DescendantTranspose.Stmt := DescendantTranspose

end HDHC
