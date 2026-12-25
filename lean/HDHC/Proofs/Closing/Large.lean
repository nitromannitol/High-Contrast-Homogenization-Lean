module

public import HDHC.Proofs.Closing.Strips
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Compact.LocalPrices
public import HDHC.Proofs.Exterior.BandPrice
public import HDHC.Proofs.Exterior.BandTail
public import HDHC.Proofs.Exterior.LargeLevels
public import HDHC.Proofs.Exterior.RampExistence
public import HDHC.Proofs.Exterior.ReturnedMean
public import HDHC.Proofs.Exterior.StripFlat
public import HDHC.Proofs.Exterior.StripSlope
public import HDHC.Proofs.Exterior.TrialDifference
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Walk.Closing

/-! Statements whose conditional theorems have only proved hypotheses by now. Written by a script. -/

public section

namespace HDHC

theorem LargeLevels.proof : LargeLevels.Stmt :=
  largeLevels_of ChainExistence.proof LevelEnvironment.proof StartSolutions.proof MeanPrice.proof
    CubeIdentity.proof MeanComparison.proof LocalPrices.proof TailFour.proof RampExistence.proof
    TrialDifference.proof TrialMeasurable.proof StripLocal.proof StripSlope.proof StripFlat.proof
    ReturnedMean.proof BandPrice.proof BandTail.proof

end HDHC
