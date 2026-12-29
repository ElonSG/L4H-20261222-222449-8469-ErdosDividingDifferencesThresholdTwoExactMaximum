# Lower odd slots for Erdős’s dividing-difference problem

Let $S\subseteq\{1,\ldots,n\}$ have no pair whose difference is at least two and divides the larger member. The size bound

$$
|S|\le \left\lceil\frac n2\right\rceil+
          \left\lceil\frac{\lfloor\log_2n\rfloor}{2}\right\rceil
$$

holds if the positive $2$-adic exponents of the even non-powers of two in $S$ all lie in any of these families.

- Two consecutive exponents.
- Three consecutive exponents, starting at an even exponent.
- A positive integer multiple of the set $\{6,8,9,12\}$.

Odd members and powers of two have no extra restrictions. The proof also applies to every admissible set when $n<42$. The unrestricted conjecture remains open. [Frozen target](https://github.com/lean4human/L4H-20261222-222449-8469-ErdosDividingDifferencesThresholdTwoExactMaximum/blob/18d484099acfdc049541a69e19e072dfbddad5c0/lean/targets/proposition/Target.lean) · [Fixed OEIS revision](https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A403/A403639.seq)

## When two even numbers choose the same odd number

Write an even non-power of two as $x=2^k d$, where $d>1$ is odd and $k>0$. Assign it the odd number $z=(2^k-1)d=x-d$. Because $d\mid x$, $z$ cannot belong to $S$ if $x$ does. For two exponents $k<\ell$, suppose $x=2^k d$ and $y=2^\ell e$ have the same lower odd slot. Then $d>e$, hence $x>y$ with $x-y=d-e\ge2$. The identity

$$
(2^k-1)(x-y)=2^k(2^{\ell-k}-1)e
$$

and $(2^k-1)x=2^k(2^\ell-1)e$ give

$$
x-y\mid x \quad\Longleftrightarrow\quad
2^{\ell-k}-1\mid 2^\ell-1
\quad\Longleftrightarrow\quad \ell-k\mid k.
$$

The last step uses the gcd formula for two numbers of the form $2^a-1$. Distinct members with the same exponent cannot choose the same odd number. Thus when the stated exponent condition holds on every collision, the assignments of the even non-powers of two are distinct. The three exponent families satisfy it even when the slots differ. Assign odd members of $S$ to themselves, and use separate slots for the power pairs $\{2,4\},\{8,16\},\ldots$. At most one member of each power pair belongs to $S$. Counting these slots gives the bound.

The smallest cutoff at which this specific assignment can collide on a legal pair is 42. For a pair with smaller exponent $k$ and larger exponent $\ell$, the number with exponent $\ell$ is at least $3\cdot2^\ell$. A collision below 42 therefore has $\ell\le3$. Among those exponents, only $(k,\ell)=(1,3)$ can give a collision without a forbidden pair. A common slot in that case has $d=7e$, so the larger even number is $14e\ge42$. The pair $(42,24)$ realizes this exception at slot 21, since 18 does not divide 42. By comparison, the pair $(60,48)$ shares slot 45 and is forbidden because 12 divides 60.

## Verification

`OddSlot.lean` proves the collision equivalence. `LayerBound.lean` proves the stated cardinality bounds and the failure of the assignment at 42. The Rust replay directly tests the differences and divisibility for 990 same-slot pairs on exponents 1 through 12 with 15 odd scales. Of these, 345 are forbidden pairs. A separate loop computes the first failure when checking all pairs of even non-powers of two up through 60, and recovers slot 21 for the pair $(24,42)$.

Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Save the frozen `Target.lean` alongside the two Lean files in the pinned Lake environment. Its SHA-256 is `7cdd1c78f42cc0dd9a37be08c9785f677cabf9f813741178b11401b350d659f3`.

```sh
lake env sh -c '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --trust=0 -j1 -DwarningAsError=true -o Target.olean Target.lean &&
  lean --trust=0 -j1 -DwarningAsError=true -o OddSlot.olean OddSlot.lean &&
  lean --trust=0 -j1 -DwarningAsError=true -o LayerBound.olean LayerBound.lean &&
  leanchecker LayerBound
'
rustc --edition=2021 -O -D warnings -C overflow-checks=yes Replay.rs -o Replay
./Replay
```

Paul Erdős posed the original problem and gave the lower construction. The existing topic discussion gives finite clique-cover certificates and AlyciaBHZ’s exact matching reformulation. Eugene Volokitin uses $x-d$ as a slot for selected even numbers near the upper boundary in his logarithmic upper bound. This proof checks precisely when all even non-powers of two in one admissible set can use their respective lower slots. Codex (GPT-6) derived and formalized the equivalence and the restricted cardinality bound, and wrote the separate replay. The original exposition and code are available under CC BY 4.0. [Original question](https://www.erdosproblems.com/635) · [Matching reformulation](https://github.com/lean4human/L4H-20261222-222449-8469-ErdosDividingDifferencesThresholdTwoExactMaximum/issues/2#issuecomment-8050171052) · [Volokitin, §§4–6](https://github.com/jeckside/erdos-635/blob/102e7f237264d8af61888486222612282bebdc93/paper/main.pdf) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
