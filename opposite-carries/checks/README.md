# Finite checks for Carrying in opposite directions in a Lambert sum

Run the following in the directory containing this file, either in the repository or after extracting the verification archive.

~~~sh
python3 -IB verify.py > observed.txt
diff -u expected.txt observed.txt
~~~

An empty diff and a successful exit indicate agreement. Use Python 3.10 or later with assertions enabled. The code uses integer and rational arithmetic and requires only the standard library. All input data are included.

## What the examples check

### The two directions of carrying

The input string is ordered by arrival. Its first digit is the units digit in the reverse reading. In particular the string 001101 followed by zeros represents 44 as a compatible system of residues.

- **Sections 1–3.** Starting at a target of $1/2$, the script verifies the six choices $2,1,2,4,1,2$, the six unreduced counts, the carries in both directions and the two distinct switching decisions in column 8. For the ordinary sum of $1/2$ the part strictly after column $n$, scaled by $2^n$, is an integer. This forces the incoming carry used in the diagram. The three obstruction tables apply (13) to every candidate at each step for the message prefixes 001101, 010021 and 02032220112 in bases 2, 3 and 4. The program recomputes each ordinary remainder from the forced prefix, adds the contribution of prior divisors and the incoming carry, and checks the requested residue. It also checks this residue using the full reciprocal weights modulo the relevant base power. The last step has no candidate. Each prefix can nevertheless be emitted with advance notice, as the code checks for all possibilities for the next digit.
- **Switches.** Check strict bounds for 2,970 pairs of a base from 2 to 100 and a cut from 3 to 32. These include the overlap inequality, the obstruction to immediate decisions and the endpoint inequalities for the common target interval. For 67,728 individual switches in bases 2 through 10, verify the strict position of the rational switching point between the two worst-case endpoints allowed by the next digit.
- **Messages.** The program tests all input words in the table below. The last digit is available for advance notice. Three additional families in every base from 2 to 20 use constant zero, constant maximal and deterministic varying digits, each of length 36, with three allowances per base. The totals are 18,019 input words and 90,743 decisions.

| Base | Input length including the last digit |
| ---: | ---: |
| 2 | 11 |
| 3 | 7 |
| 4 | 6 |
| 5 | 5 |
| 6 | 4 |
| 8 | 4 |
| 10 | 3 |

For each decision the script first updates the residual message using the inverse of $1-b^n$ modulo a power of $b$. It then counts the divisors of each column directly, advances the carry and checks the emitted digit and the next required residue. The real remainder is also tested against the range allowing every continuation of that next residue. To bound a tail after index $i$, sum through $i+12$ exactly and bound the remaining terms using (7).

### Counting possibilities at fixed output

- **Section 4.** The 3,332 pattern exchanges use bases 2 through 50 and the cutoffs 12, 19, 40 and 87. Both truncated integers are recomputed from the column counts, using only complete blocks above half the cutoff. The script separately enumerates every four-entry word in bases 2 through 5. It checks the exchange whenever (16) holds and counts the distinct ordered pairs of raw totals. The numbers of excluded words are 4, 144, 1,296 and 6,400.
- **Section 5.** Build the five bands in §5.1 and subdivide the gaps at powers of two. Test the range of each possible quotient, the order within each band and the disjointness of the stored positions. Recompute every band, including those in the gaps. For the relaxed recurrence the entering carries are fixed separately and the computed exits need not match them.
- **Sequential decoder.** Order the images from largest to smallest when carrying left, and smallest to largest when carrying right. Fix the output, entering carries and retained high digits. For each prefix of the erased digits, the first completion in lexicographic order has a zero suffix. Use its recorded low digit as the constant in (20). Every other completion with that prefix must satisfy the same formula. The check also compares the number of distinct saved vectors with the number of assignments.

| Cutoff | Windows by first image | Bases | Assignments per direction |
| ---: | --- | --- | ---: |
| 120 | 115 | 2 through 9 | 15,332 |
| 192 | 175, 182 | 2 through 4 | 72,353 |

The total is 175,370 assignments in both directions together. A separate test starts with complete records at lengths $N-2$ for $N=120,192,720,1807$ in bases 2, 3, 4, 5, 6, 10 and 24. It computes the original carries at all band entrances, erases the selected high digits, and reconstructs each by setting the remaining unknown digits to zero and rerunning the recurrence. It recovers 1,736 erased digits and checks every reconstructed record in full.

The entropy comparison in §7 is checked with rational arithmetic using $\exp(1)>8/3$ and $13/75000<1/5760$.

The numerical checks illustrate finite identities. They do not establish an asymptotic bound or the existence of an infinite representation. Project-owned verification materials are licensed under Apache License 2.0. The full license text is in the included LICENSE.
