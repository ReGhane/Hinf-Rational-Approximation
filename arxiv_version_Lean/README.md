# Lean verification of the simplified reduction

This is a Lean 4 formalization of the proof in the arXiv version of the paper "Scalar $H_\infty$ Rational Approximation Is NP-Hard". Lemma and equation numbers below refer to the draft of December 28, 2026.

This folder is a self-contained Lean project. The Lean files in the root folder of this repository belong to an earlier and longer construction of $G$, with degree $16m+24$ instead of $4m+8$.

## What Lean verifies

The main theorem is `HinfSimple.verified_reduction` in [HinfSimple/Main.lean](HinfSimple/Main.lean). Let $m\ge1$ and let $a_1,\dots,a_m\ge2$ be integers. Let $\ell$ be the input length, that is $2+m$ plus the number of bits of the $a_i$. The definitions `numerator a` and `denominator a` are explicit formulas that do not refer to a split. For their quotient $G$ the theorem states the following.

- The coefficients are integers with at most $3029\ell^4$ bits. The primes $p_i$ are at most $4\ell^2$.
- $G$ is in lowest terms, has degree $4m+8$ and simple poles, and has no poles in $|z|\le1$.
- The following statements are equivalent.
  - The integers $a_i$ can be split into two groups with equal products.
  - Some stable rational $H$ with complex coefficients and degree at most $m$ satisfies $\lVert G-H\rVert_\infty\le1$.
  - The same with degree exactly $m$, with real coefficients, or both.
  - The same without stability, that is, $H$ may have poles anywhere off the unit circle.
  - Some stable $H$ with rational coefficients and degree exactly $m$ satisfies $\lVert G-H\rVert_\infty\le1-\varepsilon^3/(2B)$.
- If there is no split, the infimum of $\lVert G-H\rVert_\infty$ is at least 1. If there is one, it is at most $1-\varepsilon^3/(2B)$. Both statements hold for all four versions of the problem: degree at most $m$ or exactly $m$, and complex or real coefficients. The gap satisfies $\varepsilon^3/(8B)\ge2^{-84\ell^3}$.

More theorems complete the picture.

- `strictFit_of_split` and `split_of_fits` are the two directions of the proof. They hold for every choice of distinct primes that divide no $a_j$, and for all $C_{z_0}$, $D_{z_0}$ within $\varepsilon^{20}$ of the prescribed numbers. So an algorithm does not need the particular primes and the particular rounding used in `target`.
- `read_approximate_value` and `read_binary_places` are Corollary 14, for all four versions. A number that differs from the optimal error by at most $2^{-k}$ with $k\ge84\ell^3$ shows whether a split exists.
- `exists_reduced` handles inputs that contain ones.

The proofs use only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. They contain no `sorry` and no `native_decide`.

## What Lean does not verify

- **Running time.** Lean bounds the size of the output, not the time needed to compute it. The paper gives this argument in the proof of Lemma 5(a).
- **NP-completeness of Product Partition**, which the paper cites (Ng et al., 2010).
- **Proposition 3** (fixed $m$), which relies on Renegar's theorem.
- The remark after Corollary 14 that the results extend to continuous-time systems.

## Check the proof

Install [Elan](https://github.com/leanprover/elan) and Git, then run

```bash
bash check.sh
```

The script downloads Lean 4.24.0 and mathlib v4.24.0, compiles all files with warnings treated as errors, and runs [Audit.lean](Audit.lean). The audit prints the main statements, the definitions they use and their axioms. It also checks four examples. For the inputs $(2,2)$ and $(2,3,6)$ there is an $H$ with error at most 1. For $(2,3)$ there is none, not even an unstable one. For $(2)$ the optimal error is at least 1 in all four versions.

[Verification.txt](Verification.txt) records a complete run. There, all proofs were also replayed with [lean4checker](https://github.com/leanprover/lean4checker).

## Where to find each result

| Paper | Lean | File in `HinfSimple/` |
| --- | --- | --- |
| Problem 1 and its variants | `Fits`, `FitsVersion`, `FitsUnstable` | Main.lean |
| Theorem 2, without running time | `verified_reduction`, `decision_transfer` | Main.lean |
| Ones can be dropped | `exists_reduced` | Ones.lean |
| The primes $p_i$, and that they are small (proof of Lemma 5(a)) | `prim`, `prim_le` | Split.lean |
| Lemma 4 | `split_iff` | Split.lean |
| Equations (4) and (6), Table I | `rr`, `RR`, `BB`, `MM`, `eps`, `point`, `value`, `GG` | Construction.lean |
| Distances between the grid points | `point_sep` | Grid.lean |
| Lemma 5(a) | `target_spec`, `output_size` | Main.lean, from Target.lean and Instance.lean |
| Lemma 5(b) | `G_near`, `G_at` | Grid.lean |
| Lemma 6(a) | `model` | Instance.lean |
| Lemma 6(b) | `hJ_norm_ge`, `hJ_norm_le`, `hJ_lip` | Forward.lean |
| Equations (8) and (9) | `hJ_phase`, `hJ_sgn` | Forward.lean |
| Proposition 7, with (10) | `forward`, `at_grid` | Forward.lean |
| Equations (11), (12), (14) | `LL`, `LL_circle`, `sum_root_mul_eval` | Reverse.lean |
| Lemma 8 | `forced_root`, `forced_real` | Reverse.lean |
| Lemma 9 | `Fit.L_small` | Reverse.lean |
| Lemma 10, with (16) | `Fit.exists_J`, `small_l1` | Reverse.lean |
| Lemma 11 | `Fit.PQ_ends` | Reverse.lean |
| Lemma 12 | `Fit.H_ends` | Reverse.lean |
| Proposition 13 | `reverse`, with the estimates `quotient_H` and `products_close` | Reverse.lean |
| Corollary 14 | `read_approximate_value`, `read_binary_places` | Main.lean |

`Polynomials.lean` contains the norm $\lVert F\rVert_1$, the polynomial $F^*$ and Lagrange interpolation. `Circle.lean` contains the facts about the solutions of $z^{4m+2}=-1$.

The constants are the same as in the paper, with one exception. Instead of $|h_J'(z)|\le B^2$ in Lemma 6(b), Lean proves $|h_J(z)-h_J(w)|\le2mB\,|z-w|$ on the unit circle, which is slightly stronger because $2m\le B$.

The definitions `ProductPartition`, `RatCoeffs`, `Target`, `Fits`, `feasibleBounds` and `optimum` are the same as in the formalization of the earlier construction (`Hinf.verified_reduction` in the root folder). `optimumVersion` extends `optimum` to real coefficients, and `optimumVersion_false` shows that they agree for complex ones. The earlier development also counts selected arithmetic operations, and this one does not.
