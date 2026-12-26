# The sample size of a random conductor at high contrast, in Lean 4

[![Build](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/build.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/build.yml)
[![Comparator](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml)

A Lean 4 formalization of the four main theorems in

> [*The sample size of a random conductor at high contrast*](papers/HighContrast.pdf).
> AI-generated manuscript, draft of December 26, 2026.

A material has high contrast when some parts or directions conduct electricity much better than others.
How large a sample do we need for a voltage experiment and a current experiment to give nearly the same conductivity?
At fixed accuracy the necessary side length grows linearly with contrast in dimensions four and higher, and a periodic stack of layers already shows why a smaller sample can fail.

## The two measurements

Consider a cube cut from a layered conductor.
Apply a voltage that increases at a constant rate along the layers.
Most of the current flows through the good conductors.
Now require the same current per unit area everywhere on the face of the cube.
Some current has to enter through the poor conductors and cross into the good ones.
The extra energy near the boundary is what the estimates measure.

Let $d$ be the dimension, $L>0$ a side length and $Q_L=(-L/2,L/2)^d$.
Write $a$ for the field of conductivity matrices on $\mathbb R^d$.
For a cube $Q$, the variational matrix $A(Q)$ records the least mean energy for a prescribed voltage slope and normal current.
For symmetric conductivities the two experiments give separate effective matrices.
The joint formulation also covers nonsymmetric conductivities.

Write $\Theta_L$ for the contrast of the **expected matrix** $\mathbb E A(Q_L)$.
The two measurements agree when $\Theta_L=1$.
Given a tolerance $0<\sigma\le1$, let $L_\sigma$ be the least power $3^m$, with $m$ a nonnegative integer, such that $\Theta_{3^j}\le1+\sigma$ for every integer $j\ge m$.
Set $L_\sigma=\infty$ if there is no such power.

## Assumptions

On an arbitrary probability space take a measurable random field $a=s+k$, with symmetric part $s$ and skew part $k$.
In each sample the entries are measurable, $s$ is positive definite almost everywhere, and $a$ and $s^{-1}$ are locally essentially bounded.
The field need not be uniformly elliptic.

- **(P1) Stationarity.** The law of $a$ is invariant under integer translations.
- **(P2) Unit range of dependence.** The restrictions of $a$ to Borel sets at distance at least one in the maximum norm are independent. On each set the observations are integrals of the entries against smooth functions compactly supported there.
- **(P3) Coarse ellipticity.** Fix a symmetric positive definite matrix $E_0$ on $\mathbb R^{2d}$, an exponent $0\le\gamma<1$ and a constant $K>1$. Let $\Psi$ be nondecreasing on $[0,\infty)$, with $\Psi\ge1$ and $\Psi(Kt)\ge t\Psi(t)$ for $t\ge1$. There is a measurable random scale $S\ge0$ on the same probability space with $\mathbb P(S>t)\le1/\Psi(t)$ for $t>0$. Almost surely, for every integer $m$ with $t=3^m\ge S$, every triadic descendant $Q$ of $Q_t$ of side $r$ satisfies $A(Q)\le(t/r)^\gamma E_0$ as quadratic forms.

The descendants include the cube itself and every cube obtained by repeatedly trisecting all sides.
The scale $S$ may have randomness of its own.
The reference contrast $\Pi$ measures the disparity allowed by $E_0$.

<details>
<summary>The variational matrix and the two definitions of contrast</summary>

For vectors $g,j$ write $W(g,j)=g^Tsg+(j-kg)^Ts^{-1}(j-kg)$.
For a load $b=(p,q)$ consisting of a voltage slope $p$ and a current $q$, the value $b^TA(Q)b$ is the infimum of the spatial average of $W(p+\nabla u,q+F)$ over $Q$.
Here the scalar function $u$ and the vector field $F$ are smooth and compactly supported in $Q$, with $\operatorname{div} F=0$.

Write a positive definite block form as $p^TBp+(q-Mp)^TN^{-1}(q-Mp)$, with $B,N$ symmetric positive definite.
For a skew matrix $H$ set $D_H=B+(M-H)^TN^{-1}(M-H)$.
Use Euclidean operator norms and take both infima over skew matrices.

- With the blocks of $E_0$, the reference contrast is $\Pi=\lVert N^{-1}\rVert\inf_H\lVert D_H\rVert$.
- With the blocks of $\mathbb E A(Q_L)$, the sample contrast is $\Theta_L=\inf_H\lVert N^{-1/2}D_HN^{-1/2}\rVert$.

See equations (1.1)–(1.3) of the paper and [the definitions in Lean](audit/HDHCAudit/Vocabulary.lean).

</details>

## The four theorems

In each theorem the entries of $A(Q_L)$ are integrable and the mean matrix is positive definite for every odd integer $L\ge1$.
The upper bounds hold for every such $L$ and every $0<\sigma\le1$.
All constants are uniform in the law, $E_0$, $\Psi$ and $S$.

**[Theorem 1.1. Four dimensions and higher](audit/HDHCAudit/Challenge/UpperBoundHigh.lean).**
Let $d\ge4$ and assume (P1)–(P3).
There is a constant $C=C(d,\gamma,K)\le(2K)^{C_0(d,\gamma)}$ such that

$$\Theta_L-1\le\frac{C\Pi}{L},\qquad L_\sigma\le\frac{C\Pi}{\sigma}.$$

**[Theorem 1.2. The plane](audit/HDHCAudit/Challenge/UpperBoundPlane.lean).**
Let $d=2$ and assume (P1)–(P3).
There are an exponent $p=p(\gamma)\ge1$ and a constant $C=C(\gamma,K)$ such that

$$\Theta_L-1\le\frac{C\Pi^p}{L},\qquad L_\sigma\le\frac{C\Pi^p}{\sigma}.$$

**[Theorem 1.3. Three dimensions](audit/HDHCAudit/Challenge/UpperBoundThree.lean).**
Let $d=3$ and assume (P1)–(P3).
For every $\varepsilon>0$ there is a constant $C=C(\varepsilon,\gamma,K)\le(2K)^{C_0(\varepsilon,\gamma)}$ such that

$$\Theta_L-1\le\frac{C\Pi^{1+\varepsilon}}{L},\quad L_\sigma\le\frac{C\Pi^{1+\varepsilon}}{\sigma}.$$

**[Theorem 1.4. A layered conductor](audit/HDHCAudit/Challenge/LowerBound.lean).**
For every $d\ge2$, $0\le\gamma<1$, $K>1$ and prescribed $\Pi\ge3$, there is a deterministic period-one field whose law satisfies (P1)–(P3) for some $E_0,\Psi,S$ with that reference contrast.
The same field satisfies, for every odd integer $L\ge1$,

$$\Theta_L-1\ge\frac{\Pi}{128L}.$$

## What is new

[Armstrong, Kuusi and Loher, Theorem A](https://arxiv.org/abs/2609.27647v1) gave the bound $L_\sigma\le3(2+\Pi K)^{C(d,\gamma,\sigma)}$.
The exponent could depend on the accuracy.
Here the error decays as the reciprocal of the side length, so halving the tolerance doubles the sufficient side length in the estimates.
In dimensions four and higher the dependence on contrast is sharp up to a constant.
In dimension three the bounds leave open whether the loss of $\Pi^\varepsilon$ is necessary.

## How the proof works

In dimensions four and higher the proof replaces each unit cell by a network with finitely many contacts on its faces.
It fits a whole-space voltage and current to the boundary data of the cube, one length scale at a time.
The cost of the correction is bounded by a constant times the surface area.
Dividing by the volume gives the factor $1/L$.
To control fluctuations, the proof records which cells a single random walk visits and resamples the medium near those cells.

In dimension three the same count of visited cells no longer gives the needed improvement.
The proof conditions on the interiors of a grid of boxes and gains a power at one averaging length.
In the plane it instead uses stream functions.
An iteration improves the decay of spatial averages of the correctors until the contributions of successive layers near the boundary are summable.

## The main theorems in Lean

The links in the theorem statements above give the statements in Lean using Mathlib alone.
The following files prove them.

| Paper | Lean theorem | Estimate |
| --- | --- | --- |
| 1.1 | [upperBoundHigh](audit/HDHCAudit/Solution/UpperBoundHigh.lean) | Linear in contrast |
| 1.2 | [upperBoundPlane](audit/plane/HDHCAuditPlane/Solution/UpperBoundPlane.lean) | A power depending only on $\gamma$ |
| 1.3 | [upperBoundThree](audit/HDHCAudit/Solution/UpperBoundThree.lean) | Every power above one |
| 1.4 | [lowerBound](audit/HDHCAudit/Solution/LowerBound.lean) | One example for all odd sides |

## Checking the proofs

The [build](.github/workflows/build.yml) compiles the proofs and checks that the four theorems use only Lean’s standard axioms, `propext`, `Classical.choice` and `Quot.sound`.
The [comparator](.github/workflows/comparator.yml) matches each statement and its definitions to the corresponding solution.
Both the Lean kernel and the independent nanoda kernel check the proofs.
Each standalone statement ends in an intentional `sorry`. The corresponding solution supplies the proof.

The checks cover the four formal statements and their dependencies.
Some intermediate proofs differ from the paper.
AI agents wrote the statements and proofs, and no person has checked the statements yet.
See the [assumptions on the random scale](audit/HDHCAudit/RandomScale.lean), [mathematical choices](docs/CHOICES.md) and [audit instructions](audit/README.md).

## Building

Install [elan](https://github.com/leanprover/elan) and a recent Git.
From the repository root, run the following commands in one shell.

~~~sh
cd audit && lake exe cache get && lake build
cd plane && lake exe cache get && lake build
~~~

The second command builds the planar theorem from inside the audit folder.
The [toolchain](audit/lean-toolchain) pins Lean to v4.35.0-rc2.
Both GitHub workflows are started manually. The comparator uses the build of the same commit.

## Repository layout

| Path | Contents |
| --- | --- |
| [lean/](lean) | Cell problems, random walks, upper bounds in dimensions three and higher, and the layered example |
| [plane/](plane) | Planar duality, corrector estimates and the boundary argument |
| [audit/](audit) | Definitions, theorem statements and their connections to the proofs |
| [papers/](papers) | The manuscript |

## Development and citation

Development is by Scott Armstrong, Ahmed Bou-Rabee, Tuomo Kuusi and Amélie Loher.
The code is under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for credits and [CITATION.cff](CITATION.cff) to cite the software.
