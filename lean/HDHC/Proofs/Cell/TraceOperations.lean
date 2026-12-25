module

public import HDHC.Statements.Cell.TraceOperations
public import HDHC.Proofs.Cell.TraceOperations.Product
public import HDHC.Proofs.Cell.TraceOperations.Truncation

/-!
# Traces of products and of truncations

Target: `HDHC.TraceOperations.Stmt`, from `HDHC.TraceExists.Stmt`.
-/

public section

namespace HDHC

/-- **Traces of products and of truncations**, from the bound of the trace. -/
theorem TraceOperations.proof_of (hT : TraceExists.Stmt) : TraceOperations.Stmt :=
  fun _ _ hO _ _ hu =>
    ⟨fun _ _ hψ => CellC2.exists_mul_lipschitz hO hu hψ,
      fun c => CellC2.exists_max_sub hT hO hu c⟩

end HDHC
