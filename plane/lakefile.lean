import Lake
open Lake DSL

/-! The two-dimensional upper bound of *The sample size of a random conductor at high contrast*.
This is the only package of the repository that depends on `HighContrastHomogenization`. Files
here are not Lean modules, because that library is not modular; they may import the modules of
`../lean`. -/

package «HDHCPlane» where
  enableArtifactCache := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

require «HDHC» from "../lean"

/- `HighContrastHomogenization` pins the commit before this one; both packages of this repository build it on this commit. -/
require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

require «HighContrastHomogenization» from git
  "https://github.com/scottnarmstrong/HighContrastHomogenization" @ "7a13dbcd8d6609264a713373f5c69ceeac870472"

@[default_target]
lean_lib «HDHCPlane» where
  globs := #[.submodules `HDHCPlane]
