# $H_\infty$ scalar rational approximation is NP-Hard

[Paper (PDF)](paper/Hinf_Model_Reduction.pdf) · [Main theorem](HinfTransfer.lean#L162) · [Proof guide](docs/ProofGuide.md) · [Verification log](HinfVerification.txt)

How hard is it to approximate a stable scalar rational function by one of lower order? The paper proves NP-hardness when the approximation order $m$ is part of the input. This repository contains the manuscript and a Lean 4 formalization of the reduction from **Product Partition**.

## Main result

Given $m$ positive integers, the construction produces a stable rational target $G$ with rational coefficients and McMillan degree $16m+24$. The following statements are equivalent.

- The integers split into two groups with equal products.
- Some stable complex rational function $H$ of degree at most $m$ satisfies $\lVert G-H\rVert_\infty\le 1$.
- Some stable rational function $H$ with rational coefficients and degree exactly $m$ satisfies $\lVert G-H\rVert_\infty\le 1-\varepsilon^3/2$, for the explicit $\varepsilon>0$ in the paper.

We use the disk convention. Stability means that there are no poles in the closed unit disk. The norm is the maximum modulus on the unit circle. For a reduced scalar fraction $P/Q$, the McMillan degree is $\max(\deg P,\deg Q)$.

## Check the proof

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root, run the following in Bash with network access for the dependencies.

```bash
bash check.sh
```

The project pins Lean and mathlib to version 4.24.0. The script downloads dependencies, obtains the mathlib cache, compiles the four proof modules with warnings treated as errors, and runs [Audit.lean](Audit.lean). The audit prints the main statements and their axiom dependencies and checks examples for the inputs $[2,2]$ and $[2]$.

## What Lean verifies

Start with [Hinf.verified_reduction](HinfTransfer.lean#L162). It connects the integer coefficients produced by the algorithm to the stable target, proves both directions of the reduction, and bounds the precision and output size. It also verifies selected arithmetic operation counts. The [recorded audit](HinfVerification.txt) lists only `propext`, `Classical.choice`, and `Quot.sound` for the main theorem.

The paper gives the full bit-time argument and invokes the NP-completeness of Product Partition. These two steps are outside the Lean formalization.

| File | Role |
| --- | --- |
| [HinfEquivalence.lean](HinfEquivalence.lean) | Constructs the target and a rational witness, then extracts finite conditions from a uniform fit. |
| [HinfQuantitative.lean](HinfQuantitative.lean) | Recovers an exact partition from approximate conditions and bounds the optimal error for both degree conventions. |
| [HinfInteger.lean](HinfInteger.lean) | Implements exact rounding and assembles the integer coefficients. |
| [HinfTransfer.lean](HinfTransfer.lean) | Proves correctness for the emitted coefficients and transfers decision and value answers to Product Partition. |
