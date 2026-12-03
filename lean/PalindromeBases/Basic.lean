import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace PalindromeBases

/-- At least one digit of two equally long primes with palindromic product is at most 3.
    Digits in Mathlib are ordered from least to most significant. -/
def SmallDigitProperty (b : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    (Nat.digits b p).length = (Nat.digits b q).length →
    (Nat.digits b (p * q)).reverse = Nat.digits b (p * q) →
    ∃ d, (d ∈ Nat.digits b p ∨ d ∈ Nat.digits b q) ∧ d ≤ 3

/-- In base b, mirror positions in an even-length palindrome cancel modulo b+1.
    This generalizes the argument of Mathlib's Nat.eleven_dvd_of_palindrome. -/
theorem base_succ_dvd_of_even_palindrome {b n : ℕ}
    (hpal : (Nat.digits b n).reverse = Nat.digits b n)
    (he : Even (Nat.digits b n).length) : b + 1 ∣ n := by
  let ds := (Nat.digits b n).map (fun x : ℕ => (x : ℤ))
  have hlen : Even ds.length := by simpa [ds] using he
  have hrev : ds.reverse = ds := ((List.Palindrome.of_reverse_eq hpal).map _).reverse_eq
  have hsum := ds.alternatingSum_reverse
  rw [hrev, _root_.pow_succ', hlen.neg_one_pow, mul_one, neg_one_zsmul] at hsum
  have hz : ds.alternatingSum = 0 := eq_zero_of_neg_eq hsum.symm
  have hmod : (↑(b + 1) : ℤ) ∣ (b : ℤ) - (-1) := by
    simp
  apply (Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hmod n).2
  rw [Nat.ofDigits_neg_one]
  change (↑(b + 1) : ℤ) ∣ ds.alternatingSum
  rw [hz]
  exact dvd_zero _

end PalindromeBases
