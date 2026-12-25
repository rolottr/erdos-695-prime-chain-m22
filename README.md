# Erdős Problem #695 — Exact Proof of $M_{22} = 866{,}284{,}735{,}109{,}723$

A dual-verified exact computational partial result for [Erdős Problem #695](https://www.erdosproblems.com/695) (related to OEIS [A082449](https://oeis.org/A082449)). The asymptotic questions ($\lim p_k^{1/k} = \infty$ and $\liminf p_k^{1/k} < \infty$) remain open.

## Result

Let $M_h$ be the least prime $p_h$ ending a prime chain $p_1 < p_2 < \dots < p_h$ satisfying $p_{i+1} \equiv 1 \pmod{p_i}$ for all $1 \le i < h$ (equivalently $p_1 = 2$ and $p_i \mid (p_{i+1} - 1)$).

We prove by two completely independent exact threshold-crossing Pratt-tree computations that:

$$M_{22} = 866{,}284{,}735{,}109{,}723$$

and that $866{,}284{,}735{,}109{,}723$ is the **unique** prime of height $\ge 22$ up to $866{,}284{,}735{,}109{,}723$. The value $866{,}284{,}735{,}109{,}723$ was already listed at index $21$ of the related sequence OEIS [A082449](https://oeis.org/A082449) (which always steps via the **largest** prime factor of $p - 1$; term $a(21)$ added by Nicolas Kudeba on 18 October 2026) and given as an upper-bound witness by David Balsa (EPAD `waifuq`). Our contribution is proving exact **minimality among all prime chains** (where any prime factor of $p_{i+1} - 1$ may be used, not only the largest prime factor), extending the previous verified exact table ($M_h$ for $h \le 21$, $M_{21} = 64{,}750{,}853{,}277{,}599$, by `backlands420`, submission `rgj598`) by a factor of **13.4×** and establishing that $M_{22} = 866{,}284{,}735{,}109{,}723$ is exact and unique.

### Exact Witness Chain for $M_{22}$

```
2 -> 5 -> 11 -> 89 -> 179 -> 359 -> 719 -> 1439 -> 25903 -> 103613
-> 621679 -> 2486717 -> 14920303 -> 179043637 -> 716174549 -> 1432349099
-> 25782283783 -> 1082855918887 -> 10828559188871 -> 21657118377743
-> 433142367554861 -> 866284735109723
```

## Completeness Theorem & Method

For target height $H = 22$ and upper bound $B = 866{,}284{,}735{,}109{,}723$, define exact level caps $L_{22} = B$ and $L_{k-1} = \lfloor (L_k - 1)/2 \rfloor$ (since $p_{k} \ge 2 p_{k-1} + 1$). Note $L_6 = 13{,}218{,}456{,}040 < S < M_{17} = 22{,}111{,}003{,}847$.

1. **Exact Bottom-Up Height Sieve up to $S$:** Every prime $p \le S$ has exact height $h(p) \le 16$ (since $S < M_{17}$), stored in 4 bits per odd integer ($S/4$ bytes) and propagated bottom-up via $q \mapsto 2mq + 1 \le S$.
2. **Threshold-Crossing Completeness:** Any chain $2 = p_1 < \dots < p_{22} \le B$ with $p_{22} > S$ has a unique index $r \ge 6$ with $p_r \le S < p_{r+1} \le L_{r+1}$ (since $L_6 < S$). Necessarily $h(p_r) \ge r$. Extending every prime $q \le S$ of height $h(q) \ge 6$ to all primes $p = 2mq + 1 \in (S, L_{h(q)+1}]$ and running exact DFS to depth $22$ is guaranteed to discover every prime of height $\ge 22$ up to $B$ (if $h(p_r) > r$, the same tail reaches height $22$ even earlier with endpoint $\le p_{22} \le B$).
3. **Pure-Cunningham Tail Filter:** Whenever $p_{d+1} > \lfloor B / 2^{H-d} \rfloor$, every remaining step must have $m = 1$ ($p \mapsto 2p+1$); for $r = H - (d+1) \ge 1, 3, 9, 11$, divisibility by $3, 5, 11, 13$ forces $p_{d+1} + 1$ divisible by $6, 30, 330, 4290$ respectively (verified exhaustively in `verify.py`).

## Dual Independent Verification

| Engine | Threshold $S$ | Storage Layout | Modular Arithmetic & Primality | Search | MR Calls | Runtime (2 cores) | Result |
| --- | ---: | --- | --- | --- | ---: | ---: | --- |
| `engine_a.cpp` | `13,600,000,000` | Standard 4-bit nibble | 64-bit Montgomery + Sinclair 7-base MR | Recursive DFS, forward chunks | `5,214,354,986` | `434.463 s` | `M_1..M_22` exact, unique `HIT_H` |
| `engine_b.cpp` | `14,200,000,000` | Inverted 4-bit nibble | IEEE-754 Barrett-50 + 12-prime MR | Iterative stack DFS, reverse chunks | `5,107,373,463` | `832.784 s` | **Bit-for-bit identical** |

Both engines reproduce every value $M_1, \dots, M_{21}$ verified by `backlands420` (`rgj598`) (matching $a(0), \dots, a(20)$ of the related sequence OEIS [A082449](https://oeis.org/A082449)) and uniquely output `866284735109723` at $h = 22$ (matching $a(21)$ of OEIS [A082449](https://oeis.org/A082449) and proving exact minimality among all prime chains).

## Quick Verification (< 1 s, Python stdlib only)

```sh
python3 verify.py
python3 verify.py --self-test
```

`verify.py` deterministically verifies all 22 prime witness chains, checks the algebraic Cunningham modular lemmas, verifies all completeness inequalities and dual-engine records in `constants.json`, and independently recomputes $M_1, \dots, M_{11}$ by an exact pure-Python Pratt-tree sieve.

To reproduce the full C++20 dual computation from scratch:

```sh
g++ -O3 -march=native -pthread -std=c++20 engine_a.cpp -o engine_a
g++ -O3 -march=native -pthread -std=c++20 engine_b.cpp -o engine_b
./engine_a 22 866284735109723 13600000000 > a.out
./engine_b 22 866284735109723 14200000000 > b.out
diff <(grep -E "^(MIN|HIT_H)" a.out) <(grep -E "^(MIN|HIT_H)" b.out)
```

## Credits & References

- **OEIS [A082449](https://oeis.org/A082449)**: Related sequence giving the smallest prime requiring at least $n$ steps to reach $2$ when iterating the largest prime factor of $p - 1$; already listed $a(21) = 866{,}284{,}735{,}109{,}723$ (added by **Nicolas Kudeba**, 18 October 2026). This repository proves exact minimality among **all** prime chains (allowing any prime factor of $p_{i+1} - 1$, not only the largest).
- **backlands420** (EPAD `rgj598`): Verified exact values $M_1, \dots, M_{21}$ among all prime chains.
- **David Balsa** (EPAD `waifuq`): Upper-bound witness chains including $M_{22} \le 866{,}284{,}735{,}109{,}723$.
