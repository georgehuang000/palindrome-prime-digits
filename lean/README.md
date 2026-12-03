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

## Variable digit thresholds

The follow-up defines `DigitBelow m b` with the strict inequality `digit < m`. Thus the digit bounds 3, 4 and 5 correspond to thresholds 4, 5 and 6. A single digit is a palindrome and the prime factors may be equal, as in the original theorem.

- For prime `m`, the valid bases are exactly `b ≤ m²` with `b + 1 ≠ m²`, among bases at least 2. At the excluded base, the two factors `m` give the palindrome `11`.
- For composite `m ≥ 4`, all bases through `m² + 1` work. Given any prime `s > m`, the base `s² − 1` and all bases greater than `s²` fail. The intermediate bases are left open by this general result.
- For `m = 6`, the property holds exactly in bases 2 through 37. Twelve explicit pairs settle the bases 38 through 49; starting at 50, use 7 twice.

The general proofs and the bound-four classification are in [Threshold.lean](PalindromeBases/Threshold.lean). The bound-five classification and its certificates are in [ThresholdSix.lean](PalindromeBases/ThresholdSix.lean). To audit the new results after building, run:

```sh
lake build
lake env lean ThresholdAudit.lean
```

The base-38 witness uses primes above 488 million. Its primality certificates cover every possible divisor up to the square root using a rectangular grid of indices. Digit expansions are checked by reconstructing integers from the listed digits, with the units digit first. The axiom output is recorded in [threshold-verification.txt](threshold-verification.txt). The separate Python enumeration of the least base-18 counterexample is documented in the [research note](../后续选题与验证.md).
