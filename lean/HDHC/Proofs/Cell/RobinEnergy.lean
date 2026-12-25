module

public import HDHC.Proofs.Cell.RobinNetwork.Map
public import HDHC.Statements.Cell.RobinEnergy

/-!
# `HDHC.RobinEnergy.Stmt`: the energy of the Robin map

The forward problem, `ForwardExtension.Stmt`, is a hypothesis.
-/

public section

open MeasureTheory Matrix

namespace HDHC

theorem RobinEnergy.proof_of (hF : ForwardExtension.Stmt) : RobinEnergy.Stmt := by
  intro d _ O hO a ha X _ 𝒦 h𝒦 Λ hΛ f u g h
  exact ⟨C3.robin_apply hF hO ha h𝒦 hΛ h, C3.robin_energy hF hO ha h𝒦 hΛ h⟩

end HDHC
