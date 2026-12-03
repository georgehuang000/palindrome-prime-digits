# Small digits in the prime factors of a palindrome

## Digit thresholds (v1.1.0)

Which bases guarantee a small digit in one of two equal-length primes whose product is a palindrome? For a digit at most **4**, the guarantee holds in bases 2 through 23 and again in base 25. For a digit at most **5**, it holds precisely in bases 2 through 37. In base 24, for instance, the product of 5 and 5 is written 11. Equal factors and single-digit palindromes are allowed throughout.

The general theorem classifies every prime threshold and confines the remaining work for every composite threshold to an explicit finite interval. The Lean project checks these statements and all twelve counterexamples for bases 38 through 49. A separate exhaustive Python computation establishes the least counterexample in base 18 to the earlier digit bound 3.

- [Two-page follow-up (PDF)](digit-thresholds.pdf) and [LaTeX source](digit-thresholds.tex)
- [Chinese proof and counterexample table](后续选题与验证.md) and [literature notes](prior-art.md)
- [Lean instructions](lean/README.md) and [axioms of the eight threshold results](lean/threshold-verification.txt)

From the repository root, run `python -I check_threshold_table.py` to check the numerical table in the manuscript, or `python -I base18_minimum.py` to repeat the minimality computation. Both use the Python standard library. The project was initiated and published by @georgehuang000. OpenAI Codex developed the arguments, manuscript, checkers and formalization. Priority for the general-base results remains open.

## The original digit bound 3 (v1.0.0)

This two-page research note extends Jason Earls's decimal question. If two primes with equally many digits have a palindromic product, a digit at most 3 occurs in the factors for every such pair precisely in bases 2 through 17. The primes may coincide. For example, in base 24 the two factors in `5 × 5 = 11` both avoid the digits 0 through 3.

The release contains the English manuscript as a [PDF](small-digits.pdf) and as [editable LaTeX](small-digits.tex), a [Chinese version](回文数的质因子中有多小的数字-中文稿.md), and a [complete Lean 4 proof](lean/README.md). The principal result is [PalindromeBases.classification](lean/PalindromeBases.lean). The companion formalization also proves the leading-digit lemma and the sharp decimal refinement.

The [verification script](verify.py) reproduces the eight finite counterexamples using integer arithmetic and trial division. Run `python -I verify.py` from this directory. The [Lean project instructions](lean/README.md) give the pinned toolchain and the commands for checking the complete classification.

OpenAI Codex developed the derivations, numerical search, exposition and formalization. The earlier decimal conjecture and Lean proof are credited in the manuscript and in the [source notices](lean/NOTICE.md). This is a research draft. Mathematical priority for the general-base classification remains to be established. [Earls's original sequence](https://oeis.org/A084352)
