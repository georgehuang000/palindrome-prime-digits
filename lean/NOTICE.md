# Sources of the formalization

The decimal conjecture is Jason Earls's [OEIS A084352](https://oeis.org/A084352).

The even-length divisibility argument in `PalindromeBases/Basic.lean` adapts the decimal lemma in [Mathlib's digits file at v4.19.0](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/Data/Nat/Digits.lean). Its file header credits Kim Morrison, Shing Tak Lam and Mario Carneiro. Copyright © 2020 Kim Morrison.

The length estimates in `PalindromeBases/Lower.lean` extend the decimal argument from [Left to Solve's PR 34022](https://github.com/lefttosolve2/open-math-agents/pull/34022). The formal statement was contributed by @avivorly and the proof by @eliayousf. Copyright © 2026 Guillaume Baud and the Left to Solve contributors.

Both upstream code sources carry the Apache License, Version 2.0. A copy accompanies these notes in `Apache-2.0.txt`. The general-base argument, finite witnesses, and Lean adaptations were developed for this manuscript with OpenAI Codex.
