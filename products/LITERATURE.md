# Previous estimates and scope of the comparison

The [paper](paper/prime-products.pdf) compares powers of $N$ for an odd perfect number with largest distinct prime factors $P_1>P_2>P_3$. The [summary table](../README.md#what-changed) separates stated bounds from implications obtained by combining different papers.

## Where the comparisons come from

* [Zelinsky](https://arxiv.org/abs/1810.11734) obtained $P_2<(2N)^{1/5}$. [Taylor, v2.0.0](https://github.com/batchatco/opn-prime-factors/blob/v2.0.0/paper/main.tex) proved $P_2^{21}<24576N^4$. The [earlier revision of this repository](https://github.com/u5n/odd-perfect-p2/tree/f4ee75b9ad9db4d25c190906399f4d12ab637a74) proves $P_2^{11}\le2^{22}N^2$. Appendix A includes the argument. The product estimates are the new targets.
* [Bibby, Vyncke and Zelinsky, Theorem 31](https://math.colgate.edu/~integers/v115/v115.pdf) give a stronger pair exponent $4/9$ outside a specified exceptional configuration. Taylor's Section 4 obtains $7/15$ in subcase 2b with $s=2$. Theorem A of the present paper works in **all** configurations, for any two distinct prime divisors.
* For the two largest primes $b<c$ with $b^2\parallel N$, $c\parallel N$ and $c\mid b^2+b+1$, [Huang, Proposition 3.2](https://hexagonmath.org/2612.05683v1) gives an elementary estimate in the short-exponent case. Combined with Taylor's cases this yields $bc\ll N^{21/44}$. The new calculation in this particular branch gives $bc\ll N^{6/13}$. The case where $c$ is supplied externally now determines the overall $7/15$ exponent.
* For three primes, [Xin, Theorem 5.1](https://zenodo.org/records/25191348) applies to a prime of exact exponent two. Combining it with Taylor's Section 6 and the elementary part of Huang's Section 3 yields the exponent $11/20$. The new reduction modulo $a^2$ in Lemma 6.1 improves the two-square branch to $19/35$. A different branch, in which a smaller prime has exponent at least four, determines $41/75$.

The indirect estimates are our deductions from earlier arguments. [Section 8](paper/prime-products.pdf#page=9) gives the case analysis. These comparisons are written mathematics. The Lean proofs of the displayed bounds use no outside prime-factor estimates, effective $abc$ inequality, GRH or numerical lower bound for $N$.

## Constants

The new multipliers are larger than Taylor's. For $N\ge2^{400}$ both of the new product estimates are numerically smaller than his stated upper bounds. The factor $N^{1/75}$ then absorbs both $16$ and $2^{16/3}$. For the second prime compare $4^{231}$ with $24576^{11}N^2$. The published [Ochem–Rao lower bound](https://www.lirmm.fr/~ochem/opn/opn.pdf) more than suffices. [verify.py](verify.py) checks these comparisons with exact arithmetic.

## Search coverage

The search on 21–22 December 2026 UTC covered [arXiv](https://arxiv.org/search/?query=odd+perfect+numbers&searchtype=all), [Hexagon](https://hexagonmath.org/), [Zenodo](https://zenodo.org/search?q=%22odd%20perfect%22), [GitHub](https://github.com/search?q=%22odd+perfect%22&type=repositories), DataCite, Crossref, OpenAlex and [Lemmata](https://lemmata.iol.berlin/). Search terms included odd perfect numbers, second largest prime, prime divisors, prime products, author names, and both the old and candidate exponents. The closest manuscripts were also checked for bounds inside proofs. General nonexistence claims need separate scrutiny. For example, [Wang, Section 7](https://zenodo.org/records/25504055) leaves Proposition O open.

We found no other complete argument in these sources matching or improving the two unrestricted product exponents. A search cannot exclude indexing delays, unpublished work or missed consequences of other theorems. No priority certification is claimed.
