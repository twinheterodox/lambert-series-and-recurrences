# Checking the ordered prime sums

Run these commands inside the extracted `checks` directory with Python 3.9 or later. The programs use only the standard library. Leave assertions enabled.

~~~sh
python3 -I check_words.py
python3 -I check_rows.py
python3 -I check_sieve.py
~~~

Compare the combined output with [expected-output.txt](expected-output.txt).

## What the checks cover

- **Word counts.** For one through five red or blue groups of sizes zero through two, enumerate the subsequences by choosing their positions. Compare the resulting counts with the binomial products in §3.1. Use exact rational arithmetic to recover each leading coefficient on the Boolean cube. Also test the two rules for selecting marked primes against a finite family of composite divisors that includes prime powers.
- **Rows.** Generate the signed subset sums from scratch for one through four blocks. Check cancellation at the early depths and distinct projections through depth $7K$. Check the deletion examples in §2.1 and the four-prime example in §5, where subtracting the two signed sums cancels a contribution of $-10$ from each. Construct a smaller two-depth example using four primes from a five-term arithmetic progression. Use the Chinese remainder theorem to prescribe two mark exponents and exclude other primes between the row primes.
- **Sieve.** Test the pointwise bounds for three blocks at short truncation orders. Enumerate complete periods of a progression and verify each conditional residue probability, including at primes with repeated forbidden residues.

The manuscript proves the estimates for unbounded parameters. The examples above test finite identities.

## License

The project-owned verification material is distributed under the Apache License, Version 2.0. The repository and the archive each contain the full license at the root.
