# The sample size of a random conductor at high contrast, in Lean 4

[![Build](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/build.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/build.yml)
[![Comparator](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/High-Contrast-Homogenization-Lean/actions/workflows/comparator.yml)

A Lean 4 formalization of the four main theorems in

> [*The sample size of a random conductor at high contrast*](papers/HighContrast.pdf),
> draft of December 26, 2026 (160 pages).

Contrast measures how much more easily a material conducts electricity in some regions or directions than in others.
How large a sample gives nearly the same conductivity when we prescribe the voltage as when we prescribe the current?
In four or more dimensions the required side length grows linearly with contrast, and even a periodic stack of layers can require a sample that large.

Development is by Scott Armstrong, Ahmed Bou-Rabee, Tuomo Kuusi and Amélie Loher.

## Four theorems

Write $d$ for the dimension and $Q_L$ for the open cube of side $L$ centred at the origin, with faces parallel to the coordinate planes.
The variational matrix $A(Q)$ records the least energy per unit volume for prescribed voltage and current data on a cube $Q$.
Write $\Theta_L$ for the contrast of the **expected** matrix $\mathbb E A(Q_L)$. A value of one means the two measurements agree.
For a tolerance $0<\sigma\le1$, let $L_\sigma$ be the first side in $1,3,9,\ldots$ from which on $\Theta_L\le1+\sigma$ at every side in this sequence. Set $L_\sigma=\infty$ if none exists.

The three upper bounds have the following [common hypotheses](audit/HDHCAudit/RandomScale.lean).

* On any probability space take a measurable random conductivity field $a$ on $\mathbb R^d$. Each sample is a measurable real matrix field. Its symmetric part $s$ is positive definite almost everywhere, and $a$ and $s^{-1}$ are locally essentially bounded.
* The law is invariant under integer translations. Restrictions to Borel sets at distance at least one in the maximum norm are independent. Restrictions are observed by integrating the entries against smooth functions compactly supported in the set.
* Fix a symmetric positive definite reference matrix $E_0$ of size $2d\times2d$. Write $\Pi$ for its reference contrast. Fix $0\le\gamma<1$, $K>1$ and a nondecreasing function $\Psi$ on $[0,\infty)$ with $\Psi\ge1$ and $\Psi(Kt)\ge t\Psi(t)$ for $t\ge1$.
* There is a measurable random scale $S\ge0$ on the same space with $\mathbb P(S>t)\le1/\Psi(t)$ for every $t>0$. Almost surely, for every integer $m$ with $t=3^m\ge S$, every cube $Q$ of side $r$ obtained by repeatedly trisecting all sides of $Q_t$ (including $Q_t$ itself) satisfies $A(Q)\le(t/r)^\gamma E_0$ as quadratic forms.

For every odd integer $L\ge1$ the expected matrix is finite and positive definite. Each upper bound gives a numerator $X$ such that
$\Theta_L-1\le X/L$ and $L_\sigma\le X/\sigma$ for every such $L$ and every tolerance above. The constants are uniform over the fields and reference matrices.

1. [Four dimensions and higher](audit/HDHCAudit/Challenge/UpperBoundHigh.lean). For $d\ge4$, take $X=C\Pi$ with $C=C(d,\gamma,K)\le(2K)^{C_0(d,\gamma)}$.
2. [Three dimensions](audit/HDHCAudit/Challenge/UpperBoundThree.lean). For $d=3$ and every $\varepsilon>0$, take $X=C\Pi^{1+\varepsilon}$ with $C=C(\varepsilon,\gamma,K)\le(2K)^{C_0(\varepsilon,\gamma)}$.
3. [The plane](audit/HDHCAudit/Challenge/UpperBoundPlane.lean). For $d=2$ there is an exponent $p=p(\gamma)\ge1$ such that $X=C(\gamma,K)\Pi^p$ works.
4. [Lower bound](audit/HDHCAudit/Challenge/LowerBound.lean). For every $d\ge2$, $0\le\gamma<1$, $K>1$ and prescribed $\Pi\ge3$, there is a deterministic period-one field satisfying all the hypotheses above for some $E_0,\Psi,S$ with that reference contrast. For this one field the mean matrix is finite and positive definite and $\Theta_L-1\ge\Pi/(128L)$ for **every** odd integer $L\ge1$.

[Armstrong, Kuusi and Loher, Theorem A](https://arxiv.org/abs/2609.27647v1) gave a polynomial bound on the length for each fixed tolerance. Here the error decays inversely with side length. The upper and lower bounds match in dimensions four and higher, and in dimension three the gap in the exponent can be arbitrarily small.

<details>
<summary>How the two contrasts are computed</summary>

For voltage slope $v$ and current $j$ write the quadratic form of a positive definite matrix in blocks as
$v^TBv+(j-Mv)^TN^{-1}(j-Mv)$.
For a skew matrix $H$ put $D_H=B+(M-H)^TN^{-1}(M-H)$. Use Euclidean operator norms and take both infima over all such $H$.
With the blocks of $E_0$ the reference contrast is $\Pi=\lVert N^{-1}\rVert\inf_H\lVert D_H\rVert$.
With the blocks of $\mathbb E A(Q_L)$ the sample contrast is $\Theta_L=\inf_H\lVert N^{-1/2}D_HN^{-1/2}\rVert$.
See the [energy and block formulas](audit/HDHCAudit/Vocabulary.lean).

</details>

## What Lean checks

AI agents wrote the Lean statements and proofs. No person has checked the statements yet.
Lean verifies that the proofs establish the formal statements. The comparator matches these to the four linked statements and checks the proofs with two kernels using only Lean’s three standard axioms.
Some intermediate arguments differ from those in the paper. Whether the definitions capture the intended mathematics remains a question for readers. See the [choices in the formalization](docs/CHOICES.md).

## Build

With Elan and a recent Git installed, run these commands from the repository root.

~~~sh
cd audit && lake exe cache get && lake build
cd plane && lake exe cache get && lake build
~~~

The second command starts inside the audit folder. The repository pins Lean and its dependencies.

[lean/](lean) contains the lower bound and the upper bounds from dimension three up.
[plane/](plane) contains the planar proof.
[audit/](audit/README.md) gives the statements, their connection to the proofs and instructions for the comparator.

The code is under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for credits and [CITATION.cff](CITATION.cff) to cite the code.
