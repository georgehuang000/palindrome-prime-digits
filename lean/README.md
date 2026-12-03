# Lean proofs for *Small digits in the prime factors of a palindrome*

For every natural number `b ≥ 2`, the main theorem proves that every pair of equal-length primes with a palindromic product in base `b` has a digit at most 3 in one factor if and only if `b ≤ 17`. Equal primes and single-digit palindromes are allowed.

## Reproduce the check

Use Lean 4.19.0 with Lake and Git. The supplied toolchain file selects this Lean version when using elan. The Lake manifest pins Mathlib and its transitive dependencies. Run these commands from the directory containing this README.

```sh
lake exe cache get Mathlib.Data.Nat.Digits Mathlib.Data.Nat.Prime.Basic Mathlib.Algebra.GCDMonoid.Nat Mathlib.Tactic.NormNum.Prime Mathlib.Data.Nat.Sqrt
lake build
lake env lean Audit.lean
```

The first command downloads the precompiled dependencies used by this project. The following two commands build the proofs and display the axioms used by nine public results. Each reported result uses only `propext`, `Classical.choice`, and `Quot.sound`. The output from the verified build is in [verification.txt](verification.txt). [Official Lean installation guide](https://lean-lang.org/install/)

| Result in the manuscript | Declaration in namespace `PalindromeBases` |
|---|---|
| Theorem 1, all integer bases | [classification](PalindromeBases.lean) |
| Even-length palindromes are multiples of the base plus one | [base_succ_dvd_of_even_palindrome](PalindromeBases/Basic.lean) |
| Bases 2 through 17 | [lower](PalindromeBases/Lower.lean) |
| Lemma 2, the exceptional prime square at the leading-digit threshold | [leading_digits_iff and ceilSqrt_bounds](PalindromeBases/Leading.lean) |
| Bases 18 through 25, and all bases at least 26 | [upper](PalindromeBases/Upper.lean) |
| Proposition 3, its sharpness, and uniqueness of the decimal minimum 3 | [decimal_leading_two, decimal_sharp_examples, decimal_minimum_three_iff](PalindromeBases/Decimal.lean) |

Mathlib stores digits starting at the units place. The code defines the leading digit at the other end of the list and reverses the list before taking the first two decimal digits. The finite counterexamples give explicit expansions in the units-first convention. For the two largest primes, a bounded divisor check covers all possible trial divisors up to the square root. Lean checks the numeric certificates internally. The manuscript also supplies an independent Python implementation for readers who want to inspect the table directly.

The formalization was written with OpenAI Codex. The decimal conjecture is due to Jason Earls. See [NOTICE.md](NOTICE.md) for the sources and credits of the earlier decimal arguments.
