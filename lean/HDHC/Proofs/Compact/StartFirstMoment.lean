module

public import HDHC.Proofs.Compact.StartFirstMoment.Assembly
public import HDHC.Proofs.Compact.CutCorrection
public import HDHC.Proofs.Compact.FieldRegularity
public import HDHC.Proofs.Compact.FieldIdentities
public import HDHC.Proofs.Compact.LocalPriceMeans

/-!
# `StartFirstMoment`: the start of the walk in first moment

Target `StartFirstMoment.Stmt`.
-/

public section

namespace HDHC

theorem StartFirstMoment.proof : StartFirstMoment.Stmt :=
  K9.startFirstMoment_of (CutCorrection.proof_of FieldRegularity.proof) FieldBounds.proof
    FieldIdentities.proof LocalPriceMeans.proof

end HDHC
