# Small digits in the prime factors of a palindrome

This two-page research note extends Jason Earls's decimal question. If two primes with equally many digits have a palindromic product, a digit at most 3 occurs in the factors for every such pair precisely in bases 2 through 17. The primes may coincide. For example, in base 24 the two factors in `5 × 5 = 11` both avoid the digits 0 through 3.

The release contains the English manuscript as a [PDF](small-digits.pdf) and as [editable LaTeX](small-digits.tex), a [Chinese version](回文数的质因子中有多小的数字-中文稿.md), and a [complete Lean 4 proof](lean/README.md). The principal result is [PalindromeBases.classification](lean/PalindromeBases.lean). The companion formalization also proves the leading-digit lemma and the sharp decimal refinement.

The [verification script](verify.py) reproduces the eight finite counterexamples using integer arithmetic and trial division. Run `python -I verify.py` from this directory. The [Lean project instructions](lean/README.md) give the pinned toolchain and the commands for checking the complete classification.

OpenAI Codex developed the derivations, numerical search, exposition and formalization. The earlier decimal conjecture and Lean proof are credited in the manuscript and in the [source notices](lean/NOTICE.md). This is a research draft. Mathematical priority for the general-base classification remains to be established. [Earls's original sequence](https://oeis.org/A084352)
