# Proof guide and claim index

All declaration names below live under `Palintiples`. Each link points to the module containing the statement and proof. The research results concern finite base expansions. There is no computational cutoff on a quantified base, digit count, multiplier or carry.

## Digit model

In [Value.lean](Palintiples/Value.lean), `value b d L` reads exactly $L$ digits, starting at the units place. It uses the recurrence “first digit plus $b$ times the remaining word”. The carry starts at zero and is updated by integer division of the incoming carry plus the current product by $b$.

[ProductWord and Palintiple](Palintiples/Statement.lean) specify a multiplier $1<n<b$, valid digits on $0,\dots,k$, two nonzero endpoints and an equality of ordinary base values. For an involution $p$ of the indices with $p(0)=k$, the input digit at $i$ is $d_{p(i)}$. Reversal uses $p(i)=k-i$. The input has nonzero endpoints because $p$ exchanges them. Functions are total on natural numbers, but only the indicated finite ranges enter the statements.

[Columns](Palintiples/Core.lean) uses the equivalent equations
$$n d_{p(i)}+c_i=d_i+bc_{i+1},\qquad c_0=c_{k+1}=0.$$
`value_iff_columns` and `carry_eq` prove the equivalence and identification with the actual carries. `Columns.word`, `Columns.canonical` and `ProductWord.columns` specialize them. `Columns.bound` proves $c_i<n$. The paired identity in `Columns.pair` is
$$(n^2-1)d_i+c_i+n c_{p(i)}=b(c_{i+1}+n c_{p(i)+1}).$$

## Hoey and reverse-Hoey classifications

The exact joint statement is [`classification`](Palintiples.lean). The target index is $K=k+1$ and the prescribed carries are $C_{i+1}=d_i$ or $C_{i+1}=d_{k-i}$ for $0\le i\le k$. Its own multiplier and base are $N,B$. [`Lift`](Palintiples/Lift.lean) requires the target column equations. [`lift_iff`, `Lift.asymmetric` and `unique_lift`](Palintiples/Residue.lean) recover place values, prove asymmetry for distinct endpoint carries with a nonzero last carry, and prove digit uniqueness on the represented indices for fixed $N,B$ and block. `Derived` includes both failures of symmetry explicitly. Neither $N=b$ nor $B>b$ is assumed on the existence side.

### Necessity

1. By [`Columns.ends`](Palintiples/Hoey.lean), the source endpoints are $q=d_0$ and $nq=d_k$ with inward digits $q-1,nq-1$. Here $b=(n+1)q$ by `Columns.base_eq`. This uses the no-isolated-bit condition in [`Columns.pattern`](Palintiples/Template.lean).
2. Write $A=C_1$, $D=C_K$, $H=N^2-1$. The target has $C_2=A-1$ and $C_{K-1}=D-1$ in either orientation. With target digits $e_i$, the paired equations give
$$H e_0+ND=BA,\qquad H e_1+A+N(D-1)=B(A-1+ND).$$
Eliminating $B$ gives $D(N-D)\equiv A(N-A)\pmod H$. The two residues are already in $[0,H)$, so equality and $A\ne D$ force $N=A+D=b$. [`boundary`](Palintiples/Boundary.lean) proves this for any target with the two drops, without referring to a source.
3. The endpoint equation now gives $Mq'$ with $M=b^2-1$ as a multiple of $q$, where $q'=e_0>0$. Since $q\mid b$ and $\gcd(b,M)=1$, divide out $q$. [`hoey` and `rho_hoey`](Palintiples/Hoey.lean) obtain respectively $B=nb+Mu$ and $nB=b+Mu$, $u>0$. The reverse case also needs $B>b$, which is part of being a valid target after $N=b$ is known.

### Sufficiency and first residue

For a target position $i$ set $j=K-i$, $x=C_{i+1}$, $y=C_{j+1}$ and $a=C_i+bC_j$. The target digit must satisfy $M e_i+a=B(x+by)$. [`Columns.bridge`](Palintiples/Lift.lean) pairs adjacent source equations. In forward order it gives $n(y+bx)=a+Mw$ with $0\le w<n$. In reverse order the reflected equality is $na=y+bx+Mw$.

* Forward, $e_i=ny+w+u(x+by)$ works.
* Reverse, $n e_i=y+u(x+by)-w$. The proof first obtains $\gcd(n,M)=1$ from $nB=b+Mu$, then proves the required divisibility and nonnegativity, including zero digits.

Both constructions check the endpoint and the full-scale case $x+by=M$. [Sufficient.lean](Palintiples/Sufficient.lean) supplies the digit equations and [`makeLift`](Palintiples/Lift.lean) proves the bounds, nonzero ends and original column recurrence. No search over digit patterns is used.

[`first_residue`](Palintiples/Residue.lean) assumes $t<M$ and $nt\bmod M=b$. The reverse target at $B=t$ exists exactly when $n\nmid b$. This is conditional on a residue that solves the congruence. The schoolbook recurrence also proves the test for each candidate base directly.

### Higher padding

Holt gives explicit formulas for one and two additional digits. For higher orders we use the contiguous-block interpretation, allowing added zeros on **either** side. [`CarryBlock` and `padding_bound`](Palintiples/Padding.lean) require the block to fit and all remaining carries to vanish. No extra zero can precede the block on the units side, and at most one can follow it on the high side. In fact $C_1>0$, while $C_K=C_{K-1}=0$ would force $(N^2-1)\mid C_1^2$ by the first two pairs. This contradicts $0<C_1<N$. The two exclusions `no_higher_derivation` and `no_higher_reverse_derivation` apply to all source and target palintiples in that model. There is no restriction on repeated applications of a one-step construction here.

## A different derivation problem with cyclic permutations

[`Cyclic.Seed` and `Cyclic.Derived`](Palintiples/Cyclic.lean) use a nonzero word of length $l$ in base $n>1$, with value $V$. Zero entries, including padding, are permitted. Its $l$ digits, units first, must be the carries $C_1,\ldots,C_l$. The target multiplier is $n$, the length is $L=l+1$, and its permutation sends index $i$ to $(i+1)\bmod L$. `rotate_perm` proves bijectivity. This is a separate model from endpoint-swapping involutions.

Put $H=n^L-1$. In this paragraph the new base is $B$. Theorems in [Cyclic.lean](Palintiples/Cyclic.lean) have prefix `Cyclic`.

| Statement | Lean declarations |
|---|---|
| A target exists exactly for $B>n$ with $H\mid (B-n)V$. | `construct`, `necessary`, `criterion` |
| Equivalently the increment is a positive multiple of $H/\gcd(H,V)$. Its first multiple gives the least base for this rotation. | `bases`, `leastBase` |
| All target digits are positive and uniquely determined in range. | `unique`, `outputBounds`, `allPositive` |
| Taking increment $H$ at each step gives a single infinite sequence of derivations. | `derive`, `indefinite` |

To see the formula, extend $C_0=0,C_1,\ldots,C_l$ periodically. Let $R_i$ read the next $L$ entries beginning with $C_{i+1}$, as base-$n$ digits, units first. Then $R_0=V$ and $nR_{i+1}=R_i+HC_{i+1}$. The digit is $C_i+(B-n)R_i/H$. Necessity follows by weighting a full cycle of column identities. Sufficiency propagates divisibility around the cycle and checks both digit bounds. This answers existence with free choice of new base and permutation. Minimality concerns the stated one-step rotation only. A nonzero word need not itself be a permutiple for this carry construction to work.

## Symmetry, involutions and the carry spectrum

For any endpoint-swapping involution, [`involution_iff`](Palintiples/Statement.lean) gives $c_{p(i)}=c_i$ at every position exactly when $n+1\mid b$. Reversal specializes this to `holt_iff`. For a proof, write $m=n-1$, $A=c_1$, and let $g$ be the gcd of $m$ and all carries. With aligned carries, the first pair gives $(n+1)m d_0=bA$. Multiply each paired equation by $A$ and substitute. It follows that $mg\mid A c_i$ for each $i$. The same divisibility holds for $A m$. Taking their gcd gives $mg\mid A g$. As $0<A\le m$, this forces $A=m$. Conversely, reducing the paired identity modulo $n+1$ proves alignment when $n+1\mid b$. See [`content_scale`, `Columns.first_max` and `Columns.alignment`](Palintiples/Core.lean).

For $b=(n+1)q$, $q>0$, write $m=tz$ where $t$ is the gcd just used. [`Columns.primitive`](Palintiples/Reduction.lean) gives $\gcd(z,q)=1$. Indeed any common factor would, after multiplication by $t$, divide every carry and $m$. For reversal the preceding carry controls the opposite outgoing carry. Induction using this coprimality yields `Columns.conjecture_one` and `holt_one`.

Across **all** lengths and endpoint-swapping involutions, [`spectrum`](Palintiples/Spectrum.lean) states that a natural number $v$ occurs exactly if
$$v\le m\quad\text{and}\quad \exists z\mid m,\ \gcd(z,q)=1,\quad (m/z)\mid v.$$
[`blocks`](Palintiples/Blocks.lean) uses triples indexed by nonzero residues modulo $z$ and inversion of $q$ modulo $z$. [`realize`](Palintiples/Realize.lean) checks each column. [`simultaneous`](Palintiples/Spectrum.lean) realizes all indicated multiples for each fixed $z$ in one word, with four digits for $z=1$ and $3(z-1)+2$ otherwise. `universal_binary` says every such word has only $0,m$ as carries exactly when the only divisor of $m$ coprime to $q$ is 1.

## What can be decided locally for reversals

Suppose $0\le L\le k$ and $c_{k-i}=c_i$ for $0\le i\le L$. Let $r=L+1$. If full symmetry fails, [`depth`](Palintiples/Depth.lean) and [`local_obstruction`](Palintiples/Statement.lean) give
$$c_1/(n-1)=u/v,\quad 2\le u<v,\quad\gcd(u,v)=1,\quad v^r\mid n-1.$$
The divisibility proof repeatedly moves one column inward to deduce another factor of $v$ on the outside. Thus $n-1<3^r$ suffices for full symmetry (`local_to_global`). For $r\ge3$ a failure even forces $2\cdot3^r\le n-1$ by [`stronger_depth`](Palintiples/Sharp.lean). When $v\ge4$ use $4^r\ge 2\cdot3^r$. Otherwise $u=2,v=3$ and $n-1=3^r$ would make $n+1$ odd, allowing cancellation of 2 in the first pair.

For four pairs, [`four_pairs_min`](Palintiples/Sharp.lean) proves both attainment at multiplier 163 and minimality among all bases and lengths. [`depth_example`](Palintiples/Examples.lean) uses base 4182, length 12, failure at index 4. No general claim of sharpness at every depth is intended.

## Known templates and correction of the binary condition

* [`holt_three` and `symmetric_exists`](Palintiples/Template.lean) prove the binary template equivalence and existence iff $n+1\mid b$ for $1<n<b$. `Pattern` uses $r_0=r_k=r_{k+1}=0$, $r_1=r_{k-1}=1$, palindrome symmetry through $k$, and equal neighbors force the same interior bit. Its equality $d_i+r_i=q(r_{i+1}+n r_{k-i+1})$ avoids natural subtraction. The reverse implication proves the digit bounds and the multiplication.
* Shifted symmetry uses $c_{k+1-i}=c_i$. [`Columns.shifted`](Palintiples/Shift.lean) proves Holt's criterion $\gcd(n^2-1,b-n)>n$. [`same_type` and `disjoint`](Palintiples/Sharp.lean) fix both predicates at given parameters and exclude overlap.
* [`corrected` and `Columns.binary_branches`](Palintiples/Correction.lean) give the missing qualification in the four-way question. Symmetry is equivalent to $c_k=0$ **and** all carries divisible by $n-1$. In the other binary case $c_k=n-1$, $b=(n+1)d_0+n$, and the word is shifted-symmetric.
* `shifted_counterexamples` supplies a two-digit witness for every $n>1,q>0$ in base $(n+1)q+n$. `binary_exists` proves that some binary-carry reversal exists iff $n+1$ divides $b$ or $b-n$. In the second family, `shifted_all_binary` proves that every reversal has binary carries iff $\gcd(n-1,q)=1$.
* [`table_counterexample`](Palintiples/Examples.lean) checks the older base-29 witness. `v1_coprime_counterexample` and `v1_product_counterexample` check two arithmetic pitfalls in the earlier symmetry argument. The second is solely a test of a divisibility inference.

## Verification scope

[Audit.lean](Audit.lean) examines all project declarations and also prints axiom dependencies for selected public statements. [verification.txt](verification.txt) reports 21 proof modules, 90 explicit public and 53 private theorem declarations, 767 declarations audited and 145 visible theorem names listed. Generated equations and structure projections explain why the latter count differs from the source count. These counts do not represent numbers of new results. Every statement above is included in the root import closure replayed by `leanchecker --fresh`. No other proof assistant or third-party certificate checker is needed.
