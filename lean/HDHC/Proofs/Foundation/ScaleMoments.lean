module

public import HDHC.Bridge.ScaleMoments

/-!
# Proof of `HDHC.ScaleMoments.Stmt`: the moments of the random scale

The tail bound of (P3) is summed over the levels `(2K)^j`, with `C₀ = 3n + (n + 3/2)² / 2 + 2`. The
proof is `HDHC.ScaleMoments` of `Bridge/ScaleMoments`.
-/

public section

namespace HDHC

theorem ScaleMoments.proof : ScaleMoments.Stmt := ScaleMoments

end HDHC
