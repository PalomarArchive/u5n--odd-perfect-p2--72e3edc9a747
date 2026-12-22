# Products of two and three prime divisors of an odd perfect number

[Paper (PDF)](paper/prime-products.pdf) · [TeX source](paper/prime-products.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25508424) · [Comparison with earlier work](LITERATURE.md)

Let $N$ be an odd perfect number. Choose any distinct prime divisors in increasing order. The product estimates apply in particular to the two and three largest prime factors. They use no numerical lower bound on $N$ and no conjecture.

| Statement | Any ordered selection | Largest distinct primes |
|---|---|---|
| $(bc)^{15} \le 2^{60}N^7$ for $b<c$ | [two_product](PrimeBounds/Pair.lean) | [two_largest_bound](PrimeBounds/Main.lean) |
| $(abc)^{75} \le 2^{400}N^{41}$ for $a<b<c$ | [three_product_sharp](PrimeBounds/Triple.lean) | [three_largest_sharp](PrimeBounds/Main.lean) |
| $b^{11} \le 2^{22}N^2$ for $b<c$ | [pair_bound](PrimeBounds/Second.lean) | [second_prime_bound](PrimeBounds/Main.lean) |

The third row is the author's [earlier second-prime result](https://github.com/u5n/odd-perfect-p2/tree/f4ee75b9ad9db4d25c190906399f4d12ab637a74). The three-prime inequality also gives $(abc)^9 \le 2^{48}N^5$ by monotonicity, recorded as `three_product`.

## Where the saving comes from

When $b^2$ and $c$ are full components and $c$ divides $b^2+b+1$, write $b^2+b+1=cu$. Cancelling in the divisor-sum identity gives a multiple of $(c+1)u=b^2+b+1+u$. Keeping $u$ lets us estimate how much of this integer can lie in the components whose divisor sums supply $b^2$. The key steps are [the local bound](PrimeBounds/Local.lean), [the shifted modulus](PrimeBounds/Shift.lean) and [the pair argument](PrimeBounds/Pair.lean).

For three primes, a second reduction modulo $a^2$ controls how much of that square can return through $(c+1)u$. See [Return](PrimeBounds/Return.lean), [ThreeMixed](PrimeBounds/ThreeMixed.lean) and the four inequalities on page 8. Section 8 of the paper compares the results with consequences of earlier work. That comparison is a written argument. The Lean development proves the bounds independently.

## Reproduce the checks

Use Lean 4.36.0, Lake, Git and Python 3.10 or later. The Mathlib commit is pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
cd products
lake exe cache get
lake build
lake env python -B check.py --fresh
lake env python -B audit_aux.py
python -m pip install -r requirements.txt
python -B verify.py
```

* [check.py](check.py) builds all 21 solution and audit modules in an empty directory, checks the 93 public axiom reports, replays every module in its own `leanchecker` process, then replays the entire import closure of `PrimeBounds.Audit` from a fresh kernel environment. See the [kernel log](verification_log.txt). Set `OPN_JOBS=1` to reduce concurrent memory use. To use an existing dependency cache, point `OPN_PACKAGES` at the Lake packages directory and `OPN_LEAN_BIN` at the matching toolchain bin directory.
* [audit_aux.py](audit_aux.py) uses the Lake build to inspect 17 more declarations, including private lemmas, definitions and a structure. See the [auxiliary log](auxiliary_log.txt). All ten audited targets depend exactly on `propext`, `Classical.choice` and `Quot.sound`.
* [verify.py](verify.py) checks polynomial identities and nonnegative combinations of inequalities with exact coefficients. Finite examples provide regression tests. See the [arithmetic log](arithmetic_log.txt) and [file checksums](SHA256SUMS.txt).
* The independent [Comparator statement file](Challenge.lean) has two intentional `sorry` slots. Neither [Solution](PrimeBounds/Solution.lean) nor any other proof module imports it. The submitted targets are the two product statements in [comparator.json](comparator.json). Every proof under `PrimeBounds/` is complete.

## Using the result

```lean
import PrimeBounds.Main

open PrimeBounds

set_option exponentiation.threshold 512 in
example {N : ℕ} (h : N.Perfect) (ho : Odd N) :
    (largestPrime N * secondPrime N * thirdPrime N)^75 ≤ 2^400 * N^41 :=
  three_largest_sharp h ho
```

[Haozun Huang](https://orcid.org/0009-0001-3656-0400) directed the research and is the responsible author. OpenAI Codex contributed extensively to the mathematical arguments, Lean proofs, checks, literature review and manuscript. See [formalization.yaml](formalization.yaml) for provenance. The repository is available under the [MIT license](../LICENSE). The preprint is also available under CC BY 4.0 on Zenodo.
