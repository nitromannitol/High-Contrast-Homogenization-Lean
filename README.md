# The sample size of a random conductor at high contrast, in Lean 4

[![Build](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/build.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/build.yml)
[![Comparator](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml)

A random conductor is a random field of matrices on `ℝ^d`. On a large cube it behaves almost like a constant matrix.
How large must the cube be when the contrast `Π` of the conductor is high? This repository proves, in Lean 4 with
Mathlib, that a side of order `Π` is enough in dimension four and higher, that almost the same holds in dimension
three, and that a power of `Π` is enough in the plane. It also proves that a side smaller than order `Π` is not
enough in general.

The mathematics is by Scott Armstrong, Ahmed Bou-Rabee, Tuomo Kuusi and Amélie Loher.

## Where it stands

- **Proved:** all four main theorems, with no assumption beyond those in their statements. The only axioms are Lean's
  three standard ones, `propext`, `Classical.choice` and `Quot.sound`.
- **Not refereed:** AI agents, some working for Scott Armstrong and some for Ahmed Bou-Rabee, wrote the Lean statements
  and the proofs. No person has checked them yet. Lean checks the proofs. Whether the statements say what they should is
  for the reader to judge.
- **Start reading at** [`audit/HDHCAudit/Challenge/`](audit/HDHCAudit/Challenge). There each theorem is stated with
  Mathlib alone, one short file each. The definitions are in
  [`Vocabulary.lean`](audit/HDHCAudit/Vocabulary.lean) and [`RandomScale.lean`](audit/HDHCAudit/RandomScale.lean).

## The theorems

`Q_L` is the cube of side `L` centred at the origin, and `Θ_L` is the contrast of its expected coarse-grained
matrix. `Θ_L = 1` means that no contrast is left.

| Dimension | Bound for every odd `L ≥ 1` | Statement |
|---|---|---|
| `d ≥ 4` | `Θ_L − 1 ≤ C Π / L` | [`upperBoundHigh`](audit/HDHCAudit/Challenge/UpperBoundHigh.lean) |
| `d = 3` | `Θ_L − 1 ≤ C Π^(1+ε) / L`, for every `ε > 0` | [`upperBoundThree`](audit/HDHCAudit/Challenge/UpperBoundThree.lean) |
| `d = 2` | `Θ_L − 1 ≤ C Π^p / L`, for some `p ≥ 1` | [`upperBoundPlane`](audit/HDHCAudit/Challenge/UpperBoundPlane.lean) |
| `d ≥ 2` | for every `Π ≥ 3` some field has `Θ_L − 1 ≥ Π / (128 L)` | [`lowerBound`](audit/HDHCAudit/Challenge/LowerBound.lean) |

**What is assumed of the field.** Its law is invariant under integer translations. Its restrictions to sets at distance
at least one, in the maximum norm, are independent. On large scales it satisfies a coarse ellipticity bound with exponent `γ` in `[0, 1)`,
from a random scale on, whose tail is controlled by a constant `K > 1`. The field need not be symmetric or uniformly
elliptic.

**What the constants depend on.** For `d ≥ 4`: `C ≤ (2K)^C₀`, where `C₀` depends on `d` and `γ` only. For
`d = 3`: the same, where `C₀` depends on `ε` and `γ` only. For `d = 2`: `p` depends on `γ` only, and `C`
on `γ` and `K`. Each upper bound also says from which side on the cubes of side `3^j` have `Θ ≤ 1 + σ`, for
`0 < σ ≤ 1`: at most `C Π / σ`, with the power of `Π` from the table.

The exact assumptions are in [`audit/README.md`](audit/README.md). The choices made in the Lean statements are listed in
[`docs/CHOICES.md`](docs/CHOICES.md).

## What has been checked

| Check | What it does | State |
|---|---|---|
| Full build, on our own machine | compiles every file here, and what they use of the two libraries below, from source, and checks the axioms of the four theorems | passed on this version before it was published |
| Comparator, on our own machine | checks with two kernels that each statement over Mathlib alone is the one which is proved | all four theorems accepted, on the same version |
| Build on GitHub's machines | the same as the first row | see the first badge |
| Comparator on GitHub's machines | the same as the second row, one job for each theorem | see the second badge |
| Statements | compared with the mathematics by reading | by AI agents only |

Mathlib is taken as built and not checked again as a whole. Both runs on GitHub are started by hand. A badge shows the
last run that has ended, and "no status" means that none has ended yet.

## What is in the folders

| Folder | Content |
|---|---|
| [`audit/`](audit) | the four theorems stated with Mathlib alone, and their proofs from the two folders below |
| [`lean/`](lean) | the lower bound and the upper bounds for `d ≥ 4` and `d = 3` |
| [`plane/`](plane) | the upper bound for `d = 2` |

It builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and on two libraries,
[CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining) and, for the plane only,
[HighContrastHomogenization](https://github.com/scottnarmstrong/HighContrastHomogenization). In comments of the
Lean files, "the paper" and "the text" mean the written proof by the four authors named above, which is not in this
repository. Labels such as `C14`, `(6.13)` or `l:pair` are names of its steps.

## How to check it yourself

```sh
cd audit && lake exe cache get && lake build
cd plane && lake exe cache get && lake build     # the plane, from the folder audit
```

The first build also compiles the libraries. On one machine everything together took about an hour and a half and 24 GB
of disk. How to run the comparator is in [`audit/README.md`](audit/README.md).

## License

Apache 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). To cite the code, see [`CITATION.cff`](CITATION.cff).
