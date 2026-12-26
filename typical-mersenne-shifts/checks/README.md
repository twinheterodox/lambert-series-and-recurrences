# Exact checks for rational subsums with a common shift

From the paper directory or the top of the extracted ZIP, run

```sh
python3 -I checks/check.py
```

Use Python 3.9 or later. Only the standard library is needed. Compare the transcript with [expected-output.txt](expected-output.txt). A failed inequality stops the program even with Python optimizations enabled.

## What the checks cover

The program uses fractions and integers throughout. The mathematical proofs of the infinite statements are in the manuscript.

### Separation and gaps in Sections 1, 2 and 6

For each $b$ in $\{3/2,2,3\}$, each $t/b$ in $\{1/7,1/2,6/7\}$, derivative orders $0$ through $3$ and indices $1$ through $18$, the program bounds the term minus the entire subsequent tail. There are 648 cases. At order $j$ the ratio of consecutive weights is at most $1/(2b^j)$. The sum beyond index 60 is therefore at most the weight at 60 divided by $2b^j-1$.

- At order zero a second enclosure uses the first 40 powers of $t$ in the gap expansion. The remaining sum is at most $2^{-n}(t/b^n)^{41}/(1-t/b^n)$. The enclosures must overlap and the first must be strictly positive.
- At positive orders the lower bound must imply the stated derivative separation.
- At $t=9/8$ the program also checks the gap containing $1/3$ using the terms through 12 and a tail bound of $2^{-11}$.

### Failure intervals in Section 3

We test the triples of consecutive exponents beginning at 10, 18 and 26. For each exponent $m$ we take $1\le k\le6$ and all positive odd $h$ with $3h/2^k<2$. This gives 42 labels per exponent. The parameter $t$ is varied in $(0,2)$ and the endpoint sums at the shift $s=t/2^m$ are compared with 1.

The label is $z=1-h/2^{m+k}$. If $a=2^{m+k}-h$ and $n=m+k$, the upper sum uses the $n$ bits of $a$ and then zeros. The lower sum uses $a-1$ and then ones. Their crossings with 1 give the left and right endpoints of the failure interval, respectively.

For bisection on the grid of step $2^{-B}$ with $B=3m+2k+12$, put $P=B+m+32$. The sign test rounds each term scaled by $2^P$ down to an integer. At most $P$ such terms are used. The tail after $P$ has scaled size at most 2, since $1/(2^i-s)\le 2^{1-i}$ here. The calculation stops if the sign cannot be certified. Each root is enclosed between consecutive grid points.

The checks verify all six endpoint entries in the table by truncating both ends of each bracket to ten decimal places. For these samples, with $v=3h/2^k$ and $e=2^{-m}$, the absolute error of the centre approximation $v-3v^2e/7$ at either endpoint is less than $32e^2$. The relative error of the predicted width $2ve^2 4^{-k}$, expressed as a fraction of that prediction, is less than $32e$. These tolerances are finite diagnostics. The outer brackets for all 126 intervals in each triple must be disjoint.

### Probability constants and limiting weights

At levels 1 through 16 the odd labels are counted directly. The weighted sums are compared with partial sums of the three geometric series. Evaluating those series gives $18/35$, and summing the leading terms over later halvings gives $24/35$. The proof that overlaps do not alter the latter constant is in Section 3.2.

The program divides the leading probability $3/8$ for the interval in the table by $18/35$ to check the limiting share $35/48$. The ratio of the two probability constants gives $3/4$ at offset zero. The geometric series with this first term and ratio $1/4$ sums to one. Section 3.3 proves the joint limit.

An independent AI audit of the eleven-page draft checked its proofs and exposition and reproduced the original finite calculations. The conditional distribution in Section 3.3 and the last two arithmetic checks were added afterwards.

## License

The project-owned verification material is available under the Apache License, Version 2.0. The archive includes the full license at its top level. In the repository see the subject repository's LICENSE.

