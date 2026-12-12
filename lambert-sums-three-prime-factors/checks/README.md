# Finite checks for the Lambert subseries theorem

These are tests of identities, estimates and examples in the paper. The proof for arbitrary infinite sets is in the manuscript.

## Reproduce the output

From the directory containing `checks/`, run the following with Python 3.10 or later. Only the standard library is needed. Leave assertions enabled.

```sh
python3 checks/check_divisors.py
python3 checks/check_projections.py
python3 checks/check_mixed_signals.py
```

Compare the combined output to [expected-output.txt](expected-output.txt).

## What each program checks

- [check_divisors.py](check_divisors.py) verifies the three divisions for one selected exponent at a time on six primes, including squares, cubes and mixed products. The identity is additive over the selected exponents. It also checks the worked example and exhausts the support patterns on four primes for the sparse case with no complete two-by-two incidence graph. It uses the largest allowed multiplicity on each present support for the upper bounds.
- [check_projections.py](check_projections.py) tests the signed rows, the two reflections and finite instances of the moment and truncation bounds.
- [check_mixed_signals.py](check_mixed_signals.py) checks both changes of variable on a two-by-two array. It prescribes cubes of two common primes and varies the four private primes independently. It checks the quotients, a prime excluded from all four signals, and the contributions from three additional primes. Selecting every allowed exponent on the marked primes gives nine divisors from the common primes alone and nineteen with one private prime.

## License

Project-owned verification files are distributed under the [Apache License 2.0](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/main/LICENSE). The archive includes the full license at its root.
