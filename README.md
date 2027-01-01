# Hoey and reverse-Hoey derivations of palintiples

The Hoey and reverse-Hoey constructions prescribe the digits of a symmetric palintiple as the carries of a longer reversal product, in forward or reverse order. The Lean 4 classification gives the exact admissible bases in each case. Every valid target has multiplier equal to the source base, and its digits are unique once the parameters and carry order are fixed.

[中文摘要](ZH.md) · [Proof and statement guide](RESULTS.md) · [Literature and priority](PRIORITY.md) · [Kernel transcript](verification.txt)

A palintiple is a positive integer equal to $n$ times its base-$b$ digit reversal. Both end digits must be nonzero and $1<n<b$. Let $d_0,\ldots,d_k$ be its digits, units first. Write $c_i$ for the carry entering column $i$ of the multiplication. The source is **symmetric** if $c_{k-i}=c_i$ for $0\le i\le k$.

Holt asked whether his constructions exhaust two families in which the source digits become the carry string of a longer reversal product. The question is explicit in [the November 2014 preprint, §5](https://arxiv.org/pdf/1412.0231v1.pdf#page=12) and [INTEGERS 16 (2016), A27, §7](https://math.colgate.edu/~integers/q27/q27.pdf#page=15).

## Necessary and sufficient conditions

Fix **any** symmetric source. Ask for a $(k+2)$-digit target with multiplier $N$, base $B$, and prescribed carries $C_1,\ldots,C_{k+1}$. As usual $C_0=C_{k+2}=0$. Put $M=b^2-1$. The following conditions are necessary and sufficient.

| Prescribed target carries, units side first | Exact condition, with $u$ a positive integer |
|---|---|
| $d_0,\ldots,d_k$ | $N=b$ and $B=nb+Mu$ |
| $d_k,\ldots,d_0$ | $N=b$, $B>b$ and $nB=b+Mu$ |

The two rows are [`classification`](Palintiples.lean). [`hoey` and `rho_hoey`](Palintiples/Hoey.lean) prove the tests even when asymmetry of the target is not assumed. The target is forced to be asymmetric and its digits are unique. [`first_residue`](Palintiples/Residue.lean) also settles the boundary omitted by a strict inequality in Holt's Theorem 5. If $0\le t<M$ and $nt\bmod M=b$, the reverse construction works at $B=t$ exactly when $n\nmid b$.

The key step uses just the **two outer column pairs** of the target. If two distinct end carries $A,D$ drop by one at their inward neighbors, then $D(N-D)$ and $A(N-A)$ agree modulo $N^2-1$. Both lie in the first residue interval. Equality forces $N=A+D$. For this source class the sum is $b$. See [`boundary`](Palintiples/Boundary.lean).

## Further results

* [Padding](Palintiples/Padding.lean) excludes three or more extra digits when the source occupies one contiguous carry block and all remaining carries are zero.
* [Cyclic permutations](Palintiples/Cyclic.lean) can realize **any nonzero digit word** as the next carry string. The proof gives every admissible base for this rotation, the least one, unique digits, and a single infinite chain.
* [Involutions](Palintiples/Spectrum.lean) admit an exact description of the possible carry values when the endpoints are exchanged and $b=(n+1)q$.
* [Partial symmetry](Palintiples/Sharp.lean) forces a power divisor and an exponential lower bound on the multiplier of any exception. Four matching outer pairs with failure farther in are possible first at $n=163$.
* [A correction](Palintiples/Correction.lean) distinguishes two branches of the binary-carry condition in Holt's separate four-way question.

The symmetry conjecture used for background already has a [public proof and Lean source in vidvudsc/maths](https://github.com/vidvudsc/maths/tree/2a48bf166d34b71f8991eedb55eaa80cb961900e/symmetric-palintiple-conjecture). This project gives another proof and explicitly connects it to numerical place values. No worldwide priority claim is made.

## Reproduce from a fresh checkout

Use Lean **4.36.0** with its bundled Lake and Std. There are no external Lean packages. The root module imports every proof module.

```sh
lean --version
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v Palintiples
```

Alternatively, run `node verify.mjs` to include input hashes, a source scan and exit codes. The script uses only built-in Node modules. The [recorded run](verification.txt) used a clean export of the tracked proof inputs. The audit checks all declarations from project modules, including private ones, against an allowlist of `propext`, `Classical.choice` and `Quot.sound`. The fresh replay uses Lean's own kernel with an empty starting environment. It is separate from the build, with the same kernel implementation.

The detailed [claim index](RESULTS.md) specifies the exact quantifiers, known ingredients and scope. The [priority review](PRIORITY.md) records what was checked and what remains uncertain.
