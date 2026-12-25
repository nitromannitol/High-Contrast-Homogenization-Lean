import Lake
open Lake DSL

/-! Lean formalization of the paper *The sample size of a random conductor at high contrast*.
Dependencies: Mathlib and `CoarseGraining` (library `Homogenization`), pinned to exact commits.
The two-dimensional theorem, which also needs `HighContrastHomogenization`, is in the separate
package `../plane`. -/

package «HDHC» where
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

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

@[default_target]
lean_lib «HDHC» where
  globs := #[.andSubmodules `HDHC]
