# Choices made in the Lean statements

A statement in Lean has to fix some points that prose can leave open. These are the choices made here. None of them
changes a constant.

1. **The expected matrix is finite.** Each bound on `Θ_L` also says that the expected matrix of the cube is finite and
   positive definite.
2. **The function `Ψ` is nondecreasing.** It need not be strictly increasing, so the upper bounds hold for more
   functions. In the proof of the lower bound the function is strictly increasing, but the statement does not say so.
3. **The competitors.** The matrix of a cube can be described in two ways: with smooth compactly supported competitors,
   or with `u` in `H¹₀` and fluxes of zero divergence and zero normal trace. The statements in `audit/` use the first
   and the proofs in `lean/` the second. That both give the same infimum is proved in
   [`Energy.lean`](../audit/HDHCAudit/Dictionary/Energy.lean).
4. **Fields up to null sets.** The symmetric part of the field is positive definite almost everywhere, not necessarily at
   every point. For an upper bound this admits more fields.
5. **Infima.** The minima in the definition of the contrast are written as infima. That they are attained is not part of
   the four theorems.
6. **The order of two choices in the proof.** The measurable rule for the networks is chosen before the side of the cube,
   so one rule serves every side. This concerns a step of the proof, not the four theorems.
