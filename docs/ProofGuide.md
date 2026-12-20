# Reading the Lean proof

[Repository overview](../README.md) · [Manuscript](../paper/Hinf_Model_Reduction.pdf)

## The claim

Start with [Hinf.verified_reduction](../HinfTransfer.lean#L162).
The input consists of
$m\ge1$ positive integers $a_i$ written in binary. Put
$L=2+m+\sum_i \operatorname{bits}(a_i)$, $k=1200mL^3$, and
$\varepsilon=2^{-k}$. The constructed target $G$ has rational coefficients,
degree $16m+24$ and no poles in the closed unit disk.

Write $E$ for the infimum of uniform approximation errors on $|z|=1$
over stable scalar complex rational functions of degree at most $m$.
One may instead require reduced degree exactly $m$.

* If a subset has the same product as its complement, then
  $E\le 1-\varepsilon^3/2$. A rational model of degree exactly $m$
  achieves error at most this bound.
* Otherwise $E\ge1$. In fact, no admissible model of degree at most $m$
  achieves error at most one.

Thus even a value within $\varepsilon^3/8$ suffices. Compare the returned
value with $1-\varepsilon^3/4$. This argument does not require an
optimizer to exist. A requested precision of $3k+3$ binary places gives
the stated absolute error. Here $k\le1200L^4$.

## Definitions

[ProductPartition](../HinfEquivalence.lean#L3133) expresses the equality of the two products.
[Target](../HinfEquivalence.lean#L3144) specifies a reduced, stable rational target.
[Fits](../HinfEquivalence.lean#L1790) is the unit-error test for a complex model of degree at most $m$.
[StrictFit](../HinfEquivalence.lean#L1796) requires a rational model of exact degree $m$ and the explicit margin.
[optimum](../HinfQuantitative.lean#L2405) takes the infimum of the feasible uniform bounds.

## From the theorem to the lemmas

The proof has two mathematical stages. [HinfEquivalence.lean](../HinfEquivalence.lean) constructs
the target, proves the forward implication and extracts finite inequalities
from any putative fit. [HinfQuantitative.lean](../HinfQuantitative.lean) supplies the quantitative
converse, precision estimates and the optimization formulation.

* `verified_reduction` concerns the integer coefficient array actually
  returned by `emit`. The equality `emit_correct` converts it to the
  quotient of the analytic numerator and denominator. The remaining
  mathematical claim is `full_reduction` in [HinfQuantitative.lean](../HinfQuantitative.lean).
* `full_reduction` uses `exact_reduction` together with the explicit
  numerator and denominator. `optimum` is the infimum of feasible nonnegative
  uniform bounds. The `false` flag permits degree at most $m$ and the `true`
  flag requires a coprime pair with maximum degree $m$.
* `exact_reduction` needs the implication `finite_gap` at
  $\eta=M^{-40m}$ for $M=2^{12L^3}$. This is the additional hypothesis
  in the earlier `polynomial_precision_equivalence` lemma.
* `finite_gap` uses `ratio_split`. Given a matching of the roots of
  $P Q^\sharp$ to the roots of $T=z^m\prod_i(z-(a_i-1)/(a_i+1))$,
  allocate each matched root to its factor. Here $Q^\sharp$ reverses and
  conjugates the coefficients through degree $m$. Comparing the moduli
  at $1$ and $-1$ bounds the difference of the logarithms of the two
  products. Distinct positive integers in the allowed range have a larger
  separation. This forces equality.
* `match_design` gets the matching from `homotopy_match`. Normalize
  by the leading coefficient and connect the two monic polynomials by
  a line segment. No root can cross a cluster boundary of radius $M^{-6}$.
  Compactness makes the property of having the required matching both
  open and closed in the path parameter. A permutation matches the full
  list with multiplicities, including repeated inputs and $a_i=1$.
* `tests_robust` supplies the perturbation estimate and the endpoint
  bounds. `phase_disk` controls the difference after removing the
  leading multiple of $T$. `large_sample` prevents the leading coefficient
  from becoming too small. Both use a determinant estimate after clearing
  each sample equation to an integer row.
* `polynomial_precision_tests` supplies the finite inequalities at the
  prescribed scale. Its proof also gives the target's exact degree,
  stability, rationality and the rational witness in the yes case.

## The integer algorithm

The function `emit a` returns the integer numerator and denominator
coefficients in increasing order of powers. The semantic function
`interpret` evaluates their quotient. See [HinfInteger.lean](../HinfInteger.lean) for the integer
operations and [HinfTransfer.lean](../HinfTransfer.lean) for the output specification.

| Result | What Lean checks |
| --- | --- |
| `sampleData_trace` | The integer loop for one sample uses $27m$ operations under its expression-tree count, with bounds on intermediate values. |
| `rounded_weights_eval` | Integer arithmetic and bisection recover the exact dyadic grid rounding of the ideal complex weights. |
| `sample_and_bisection_count` | The sample-loop counts and bisection comparisons over the unreflected samples sum to at most $500000L^5$. |
| `assemble_cost` | Polynomial expansion over $N=16m+24$ terms uses $18N(N+3)$ counted signed integer operations. |
| `assemble_correct` | The decoded coefficient table equals the two analytic polynomials multiplied by one positive integer. |
| `emit_size` | Each integer magnitude in the output array has at most $4000000L^5+1$ bits. |
| `value_transfer` | A rational answer within the required absolute error decides the split by one rational comparison. |
| `decision_transfer` | A Boolean solver correct on the specified family of stable targets decides the split when composed with `emit`. |

The counts refer to the operations shown. They omit, for example, the
implementation cost of an integer multiplication, list access, and
some initialization and coefficient preparation operations. The
precision estimates are conservative. Instantiating a theorem on a small
example is much cheaper than evaluating all of its integer coefficients.
