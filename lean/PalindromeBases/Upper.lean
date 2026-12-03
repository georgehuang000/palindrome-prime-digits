import PalindromeBases.Basic
import Mathlib.Tactic.NormNum.Prime

namespace PalindromeBases

/- A bounded divisor check for the two large primes in the base-18 row. The
   rectangular index keeps kernel reduction shallow. Every integer from 2 to
   12289 is of the form 2 + 128*i + j with the displayed bounds. -/
private theorem primeOfTrialGrid {n : ℕ} (hn : 2 ≤ n) (hs : n.sqrt ≤ 12289)
    (trial : ∀ (i : Fin 96) (j : Fin 128), ¬(2 + i.val * 128 + j.val ∣ n)) :
    n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hds
  let i : Fin 96 := ⟨(d - 2) / 128, by omega⟩
  let j : Fin 128 := ⟨(d - 2) % 128, Nat.mod_lt _ (by decide)⟩
  have heq : 2 + i.val * 128 + j.val = d := by dsimp [i, j]; omega
  simpa only [heq] using trial i j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem prime18Left : Nat.Prime 144171977 :=
  primeOfTrialGrid (by decide) (Nat.le_of_lt (Nat.sqrt_lt.mpr (by decide))) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem prime18Right : Nat.Prime 144270943 :=
  primeOfTrialGrid (by decide) (Nat.le_of_lt (Nat.sqrt_lt.mpr (by decide))) (by decide)

private theorem digitsFromList {b n : ℕ} {ds : List ℕ} (hb : 1 < b)
    (hv : Nat.ofDigits b ds = n) (hd : ∀ x ∈ ds, x < b)
    (hl : ∀ h : ds ≠ [], ds.getLast h ≠ 0) : Nat.digits b n = ds := by
  rw [← hv]
  exact Nat.digits_ofDigits b hb ds hd hl

private theorem counterexample (b p q : ℕ) (a c s : List ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (ha : Nat.digits b p = a) (hc : Nat.digits b q = c)
    (hs : Nat.digits b (p * q) = s) (hlen : a.length = c.length)
    (hpal : s.reverse = s) (hmin : ∀ i : Fin 4, i.val ∉ a ∧ i.val ∉ c) :
    ¬ SmallDigitProperty b := by
  intro property
  obtain ⟨d, hmem, hd⟩ := property p q hp hq (by simpa only [ha, hc] using hlen)
    (by simpa only [hs] using hpal)
  obtain ⟨h₁, h₂⟩ := hmin ⟨d, by omega⟩
  rw [ha, hc] at hmem
  exact hmem.elim h₁ h₂

-- The listed digits are least significant first, as in Nat.digits. Each
-- equality is checked by reconstructing the decimal integer with Nat.ofDigits.
local macro "check_digits" : tactic =>
  `(tactic| apply digitsFromList <;> first | decide | (intro _; decide +revert))

local macro "check_witness" : tactic =>
  `(tactic| all_goals first
    | exact prime18Left
    | exact prime18Right
    | check_digits
    | (solve | norm_num)
    | decide)

private theorem base18 : ¬ SmallDigitProperty 18 := by
  apply counterexample 18 144171977 144270943 [5, 4, 15, 6, 5, 4, 4]
    [7, 12, 14, 5, 6, 4, 4] [17, 17, 11, 9, 6, 6, 13, 6, 6, 9, 11, 17, 17]
  check_witness

private theorem base19 : ¬ SmallDigitProperty 19 := by
  apply counterexample 19 29131 29483 [4, 13, 4, 4] [14, 12, 5, 4] [18, 4, 16, 7, 16, 4, 18]
  check_witness

private theorem base20 : ¬ SmallDigitProperty 20 := by
  apply counterexample 20 33797 36307 [17, 9, 4, 4] [7, 15, 10, 4] [19, 3, 9, 3, 9, 3, 19]
  check_witness

private theorem base21 : ¬ SmallDigitProperty 21 := by
  apply counterexample 21 1877 2113 [8, 5, 4] [13, 16, 4] [20, 8, 5, 8, 20]
  check_witness

private theorem base22 : ¬ SmallDigitProperty 22 := by
  apply counterexample 22 2039 2053 [15, 4, 4] [7, 5, 4] [17, 19, 2, 19, 17]
  check_witness

private theorem base23 : ¬ SmallDigitProperty 23 := by
  apply counterexample 23 101 107 [9, 4] [15, 4] [20, 9, 20]
  check_witness

private theorem base24 : ¬ SmallDigitProperty 24 := by
  apply counterexample 24 5 5 [5] [5] [1, 1]
  check_witness

private theorem base25 : ¬ SmallDigitProperty 25 := by
  apply counterexample 25 107 139 [7, 4] [14, 5] [23, 19, 23]
  check_witness

private theorem largeBase {b : ℕ} (hb : 26 ≤ b) : ¬ SmallDigitProperty b := by
  apply counterexample b 5 5 [5] [5] [25] Nat.prime_five Nat.prime_five
  · exact Nat.digits_of_lt b 5 (by decide) (by omega)
  · exact Nat.digits_of_lt b 5 (by decide) (by omega)
  · exact Nat.digits_of_lt b 25 (by decide) (by omega)
  all_goals decide

/-- Starting with base 18, each base has a palindromic semiprime with
    equal-length prime factors all of whose digits exceed three. -/
theorem upper {b : ℕ} (hb : 18 ≤ b) : ¬ SmallDigitProperty b := by
  by_cases h : 26 ≤ b
  · exact largeBase h
  · have h25 : b ≤ 25 := by omega
    interval_cases b <;> first
      | exact base18 | exact base19 | exact base20 | exact base21
      | exact base22 | exact base23 | exact base24 | exact base25

end PalindromeBases
