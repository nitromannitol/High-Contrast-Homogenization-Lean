module

public import HDHC.Statements.Network.ContrastReductionMeasurable
public import HDHC.Statements.Network.LevelNetworks
public import HDHC.Statements.Network.ReductionNoObstruction
public import HDHC.Statements.Network.ReductionPrices
import HDHC.Proofs.Network.ContrastReduction.Closed
import HDHC.Proofs.Network.CyclicPotential
import HDHC.Proofs.Network.Levels
import HDHC.Proofs.Network.Measurable
import HDHC.Proofs.Network.MeasurableSelection
import HDHC.Proofs.Network.NoObstruction
import HDHC.Proofs.Network.PerturbedMinimizer
import HDHC.Proofs.Network.PriceDefect
import HDHC.Proofs.Network.PriceDuality
import HDHC.Proofs.Network.PriceValues
import HDHC.Proofs.Network.Prices
import HDHC.Proofs.Network.ReductionClosed

/-!
# The contact networks without open hypotheses

The four assemblies of this part are applied to the proofs of their lemmas.
-/

public section

namespace HDHC

theorem ReductionNoObstruction.proof : ReductionNoObstruction.Stmt :=
  ReductionNoObstruction_of CyclicPotential.proof PerturbedMinimizer.proof

theorem ContrastReductionMeasurable.proof : ContrastReductionMeasurable.Stmt :=
  ContrastReductionMeasurable_of ContrastReduction.proof MeasurableSelection.proof
    ReductionClosed.proof

theorem ReductionPrices.proof : ReductionPrices.Stmt :=
  ReductionPrices_of PriceDuality.proof PriceValues.proof PriceDefect.proof

/-- The networks of all levels, measurable in the cell map. -/
theorem LevelNetworks.proof : LevelNetworks.Stmt :=
  LevelNetworks_of ContrastReductionMeasurable.proof ReductionPrices.proof

end HDHC
