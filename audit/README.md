# The main theorems, stated with Mathlib only

This folder states the four main theorems with definitions built on Mathlib alone, and checks those statements against the
proofs in `../lean` and `../plane`.

[![Comparator](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml)

## The four theorems

The coefficient field `a` on `ℝ^d` is measurable, its symmetric part `s` is positive definite almost everywhere, and
`a` and `s⁻¹` are locally essentially bounded. It need not be symmetric or uniformly elliptic. The assumptions are:

* **(P1)** the law of the field is invariant under integer translations;
* **(P2)** restrictions of the field to Borel sets at distance at least one, in the maximum norm, are independent;
* **(P3)** almost surely, for every `m ∈ ℤ` with `t = 3^m ≥ S` and every triadic descendant `Q`, of side `r`, of the
  cube of side `t` centred at the origin, `A(Q) ≤ (t/r)^γ E₀`. Here `A(Q)` is the variational matrix of the cube, `E₀`
  is a symmetric positive definite `2d × 2d` matrix, `0 ≤ γ < 1`, and `S ≥ 0` is a random scale with
  `ℙ(S > t) ≤ 1/Ψ(t)` for `t > 0`, where `Ψ ≥ 1` is nondecreasing and `tΨ(t) ≤ Ψ(Kt)` for `t ≥ 1`, with `K > 1`.

`Π` is the reference contrast of `E₀`. `Θ_L` is the contrast of the expected matrix `𝔼A(Q_L)`, where `Q_L` is the cube
of side `L` centred at the origin. `L_σ` is the least `3^m`, `m ≥ 0`, from which on `Θ_{3^j} ≤ 1 + σ`, and `∞` if
there is none.

In the three upper bounds the field and the scale `S` live on any probability space, so `S` may have randomness of its
own. Each bound says that for every odd `L ≥ 1` the expected matrix `𝔼A(Q_L)` is finite and positive definite and
`Θ_L − 1 ≤ X/L`, and that `L_σ ≤ X/σ` for every `0 < σ ≤ 1`. The constants in `X` are chosen before the probability
space, the field, `E₀`, `Ψ`, `S`, `L` and `σ`.

* [`upperBoundHigh`](HDHCAudit/Challenge/UpperBoundHigh.lean), `d ≥ 4`: `X = CΠ`, where `C ≤ (2K)^{C₀}` and `C₀`
  depends on `d` and `γ` only.
* [`upperBoundThree`](HDHCAudit/Challenge/UpperBoundThree.lean), `d = 3`: for every `ε > 0`, `X = CΠ^{1+ε}`, where
  `C ≤ (2K)^{C₀}` and `C₀` depends on `ε` and `γ` only.
* [`upperBoundPlane`](HDHCAudit/Challenge/UpperBoundPlane.lean), `d = 2`: `X = CΠ^p`, where `p ≥ 1` depends on `γ`
  only and `C` on `γ` and `K`.
* [`lowerBound`](HDHCAudit/Challenge/LowerBound.lean), `d ≥ 2`: for every `0 ≤ γ < 1`, `K > 1` and `ϖ ≥ 3` there is
  a field, invariant under integer translations, such that for some `E₀`, `Ψ` and `S` the law concentrated on it
  satisfies (P1)–(P3) with `Π = ϖ`, and for every odd `L ≥ 1` the expected matrix is finite and positive definite and
  `Θ_L − 1 ≥ ϖ/(128L)`.

## What was checked

For each theorem, [leanprover/comparator](https://github.com/leanprover/comparator) checks that the statement and every
definition below it are the same in the challenge and in the solution, that only `propext`, `Classical.choice` and
`Quot.sound` are used, and that both the Lean kernel and the nanoda kernel accept the proof. All four ran on
this version, on our own machine, before it was published, and were accepted. GitHub's machines repeat them in public;
the badge above shows the last run that has ended.

The output for the three upper bounds contains the line "The `ring` tactic failed to close the goal". It is a suggestion of
Lean and not an error: at line 69 of `../lean/HDHC/Proofs/Exterior/PlatePrice/Patches.lean`, `ring` falls back to
`ring_nf`, and the proof is complete.

Before the comparator runs, every file of this repository, and what they use of the two libraries, is compiled from source;
only Mathlib comes from its cache. The comparator exports each theorem together with every declaration that it depends on, and both kernels check that
whole export. So the declarations of Mathlib and of the libraries that the proofs use are checked again in both kernels,
and the rest of Mathlib is not.

## What a reader should know

* `HDHCAudit/Vocabulary.lean` and the challenges were written from the introduction of the paper. Their writer knew
  cell-level definitions of `../lean` from earlier proofs, but had not opened its main statements or `Defs`. The norm in
  (P2) was fixed afterwards, after the comparison with `HDHC`. They are therefore not independent of `../lean`.
* `HDHCAudit/RandomScale.lean`, with (P1)–(P3) for a scale on any probability space, was written from the introduction
  of the paper, before its writer had opened the definitions of `../lean` for such a scale.
* AI agents wrote the statements, the proofs and this package, and no person has checked them yet.

## Files and how to run

* `HDHCAudit/Vocabulary.lean`: the definitions that the four statements use. It imports Mathlib and nothing else.
* `HDHCAudit/RandomScale.lean`: (P1)–(P3) for a field `a` and a scale `S` on a probability space `(Ω, P)`; (P1) and
  (P2) are conditions on the law `P.map a`. It imports the vocabulary only. The three upper bounds are stated with it,
  as bounds for the law `P.map a`.
* `HDHCAudit/Challenge/*.lean`: the four theorems, one file each with its one intentional `sorry`.
* `HDHCAudit/Dictionary.lean`, `HDHCAudit/Dictionary/*.lean`: each definition of the vocabulary against the definition
  of `../lean`.
* `HDHCAudit/Solution/*.lean`, `plane/HDHCAuditPlane/Solution/*.lean`: the same theorems, proved from `../lean` and
  `../plane`.
* `comparator/*.json`, `plane/comparator/*.json`: the settings of the comparator, one for each theorem.

`plane/` is a package of its own, because `../plane` alone depends on `HighContrastHomogenization`. It has its own
`.lake`, so the Mathlib cache is needed in both. The script needs the programs `comparator`, `landrun`, `lean4export`
(built with the Lean of `lean-toolchain`) and `nanoda_bin`; the comment at its top says how it finds them.

```bash
lake exe cache get && (cd plane && lake exe cache get)
bash run_comparators.sh             # every theorem
bash run_comparators.sh LowerBound  # one theorem
```

Two workflows do the same on GitHub: [`build.yml`](../.github/workflows/build.yml) and then
[`comparator.yml`](../.github/workflows/comparator.yml). Both are started by hand.

Build times, with Mathlib already built: on 8 threads of a shared machine CoarseGraining and HighContrastHomogenization
took 52 minutes the first time and `../lean` another 29 (see [`../README.md`](../README.md)); on 32 threads `../lean` takes
about 6 minutes once the two libraries are built. A hosted machine needs the caches that the workflows keep; how long
their jobs take there is not measured.
