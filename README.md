# Prime divisors of odd perfect numbers

[Read the paper](products/paper/prime-products.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25508424) · [Proofs and verification logs](products/)

Let $P_1>P_2>P_3$ be the three largest distinct prime divisors of an odd perfect number $N$. The product bounds hold for any two or three distinct prime divisors.

$$
P_1 P_2 \le 16 N^{7/15}, \qquad P_1 P_2 P_3 \le 2^{16/3} N^{41/75}.
$$

The [product project](products/) includes the proofs of both inequalities and the second-prime bound used below. Run its checks inside `products/` with Lean 4.36.0. The original project at the repository root uses Lean 4.37.1 and has its own Comparator configuration. Each directory pins its own Mathlib revision.

## What changed

The new results bound products of primes without any conjectural input. Each row gives the exponent of $N$ after suppressing an absolute multiplier. A smaller exponent gives a stronger asymptotic bound.

| Quantity | [Taylor, Theorems 1.1, 1.2, 1.4](https://doi.org/10.5281/zenodo.24944828) | What earlier arguments imply | This project | Exponent saved |
|---|---:|---:|---:|---:|
| Two largest primes, $P_1P_2$ | $12/25$ | $21/44$ | **$7/15$** | $7/660$ |
| Three largest primes, $P_1P_2P_3$ | $14/25$ | $11/20$ | **$41/75$** | $1/300$ |
| Second prime, $P_2$ | $4/21$ | [$2/11$](https://github.com/u5n/odd-perfect-p2/tree/f4ee75b9ad9db4d25c190906399f4d12ab637a74) | Reused | Previously $2/231$ vs. Taylor |

The two product exponents each improve Taylor's stated bounds by $1/75$. The more demanding comparison uses individual steps from Taylor, [Xin](https://doi.org/10.5281/zenodo.25191348) and [Huang](https://doi.org/10.5281/zenodo.25506833). [Section 8](products/paper/prime-products.pdf#page=9) derives the intermediate exponents. In particular $5/9$ is weaker than $11/20$, so the former appears only as a corollary.

The [earlier single-prime paper](https://hexagonmath.org/2612.05683v1) bounds any one prime divisor with exponent $9/28$ using an effective $abc$ input. Even with that input, multiplying by the earlier $P_2$ estimate gives $9/28+2/11=155/308>1/2$. The pair proof keeps the quotient when one prime divides the divisor sum of another prime's square. The triple proof also tracks how much of the smallest square must divide the remaining quotient. Both estimates exploit relations invisible in separate bounds.

## The second largest prime factor

If $N$ is odd and perfect, its second largest distinct prime factor satisfies $P_2(N) \le 4N^{2/11}$. The [Lean proof](Solution.lean) establishes the equivalent inequality $P_2(N)^{11} \le 2^{22}N^2$ in natural numbers. The existence of odd perfect numbers remains open.

**Authorship and AI use.** Haozun Huang directed the project and maintains this formalization. OpenAI Codex developed the mathematical argument, including the cubic estimate and its combination with the cofactor bound, wrote the Lean proofs using two existing foundation modules, and prepared the documentation and verification checks. The [project record](formalization.yaml) describes the sources, the port to Lean 4.37.1 and the extent of the checks. No independent human review or claim of priority is implied.

### Why pairs of prime factors matter

For an odd perfect number N, write σ for the sum of positive divisors. The identity σ(N) = 2N forces every odd prime power dividing N to divide the product of the divisor sums of the other prime-power components. This constrains two large primes more strongly than considering each one separately.

The [statements of record](Challenge.lean) use Mathlib's `Nat.Perfect`, `Odd` and `Nat.primeFactors`. Multiplicity affects the proof through `Nat.factorization`, but it never changes the rank of a prime. For example, the second prime of 45 is 3, and the second prime of 49 is 0. The conditional theorem requires no example of an odd perfect number.

### The main calculation

The proof of [pair_bound](Solution.lean) splits according to the two exponents. If either exponent is at least three, removing that component from the divisor sum gives a direct estimate. The proof of Euler's decomposition in [Core](OpnRadical/Core.lean) excludes two exponents equal to one. That leaves two squares or a square and a first power.

In the mixed case rename the primes so that N = p²qR, and let w be the smaller prime. If p divides q + 1, [Cases](PrimeBounds/Cases.lean) separates a single factor of p from the possibility of p² dividing q + 1. Otherwise p² must divide σ(R). The proof locates one or two components of R whose divisor sums supply both factors of p. Let M be the product of the unused components.

* [Gap](PrimeBounds/Gap.lean) uses integer separation after successive component removals to give w ≤ 2³² M⁴.
* [Cubic](PrimeBounds/Cubic.lean) bounds the overlap of a prime power with p² + p + 1. [Residual](PrimeBounds/Residual.lean) combines the estimates while retaining the same M. With the divisor sum identity the resulting inequality gives w¹⁶ M² ≤ 2¹⁶ N³.

Squaring the latter and eliminating M gives w³³ ≤ 2⁶⁴ N⁶. Since 64 ≤ 66, this suffices for w¹¹ ≤ 2²² N². The [weight lemmas](OpnRadical/Weights.lean) use monotonicity and exact identities for real logarithms to combine multiplicative bounds. No numerical logarithms enter the argument.

The exponent 2/11 is smaller than 4/21 by 2/231. For the right-hand side here to be smaller than the one in [Taylor's Theorem 1.1](https://github.com/batchatco/opn-prime-factors/blob/v2.0.0/paper/main.tex), one needs 4²³¹ < 24576¹¹ N². This comparison explains the asymptotic gain and is separate from the Lean proof.

## Reproduce

With the pinned toolchain, use the following commands. The cache download is optional.

```sh
lake exe cache get
lake --wfail build
lake env lean ImportCheck.lean
lake --wfail build ImportCheck
lake env leanchecker OpnRadical
lake env leanchecker PrimeBounds
lake env leanchecker Solution
lake env leanchecker ImportCheck
```

The axiom report includes five intermediate results in addition to the two selected theorems. The only permitted axioms are propositional extensionality, quotient soundness and classical choice. On a clean Linux checkout with bubblewrap, run `lake comparator --config comparator.json`. This source snapshot carries the [MIT license](LICENSE).
