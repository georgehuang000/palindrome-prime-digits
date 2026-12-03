import PalindromeBases.Lower
import Mathlib.Data.Nat.Sqrt

namespace PalindromeBases

/-- The ceiling square root of a positive base, computed with integer arithmetic. -/
def ceilSqrt (b : ℕ) : ℕ := Nat.sqrt (b - 1) + 1

theorem ceilSqrt_bounds {b : ℕ} (hb : 0 < b) :
    (ceilSqrt b - 1)^2 < b ∧ b ≤ (ceilSqrt b)^2 := by
  have hlo := Nat.sqrt_le' (b - 1)
  have hhi := Nat.lt_succ_sqrt' (b - 1)
  change b - 1 < (Nat.sqrt (b - 1) + 1)^2 at hhi
  unfold ceilSqrt
  simp only [Nat.add_sub_cancel]
  constructor <;> omega

private theorem digits_base_succ {b : ℕ} (hb : 1 < b) :
    Nat.digits b (b+1) = [1,1] := by
  rw [show b+1 = 1+b*1 by omega, Nat.digits_add b hb 1 1 hb (Or.inl (by decide))]
  rw [Nat.digits_of_lt b 1 (by decide) hb]

private theorem leading_lower_value {b m n : ℕ} (hb : 0 < b) (hn : n ≠ 0)
    (hl : m ≤ leadingDigit b n) : m ≤ n := by
  have hpow : 1 ≤ b ^ ((Nat.digits b n).length-1) := Nat.pow_pos hb
  have h := Nat.mul_le_mul_left m hpow
  exact (by simpa using h : m ≤ m*b^((Nat.digits b n).length-1)).trans (firstDigitBound hn hl)

/-- The only exception at the ceiling-square-root threshold consists of
two copies of the single prime digit m in base m²−1. -/
theorem leading_digits_iff {b p q : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (hlen : (Nat.digits b p).length = (Nat.digits b q).length)
    (hpal : (Nat.digits b (p*q)).reverse = Nat.digits b (p*q)) :
    (ceilSqrt b ≤ leadingDigit b p ∧ ceilSqrt b ≤ leadingDigit b q) ↔
      (b = (ceilSqrt b)^2 - 1 ∧ p = ceilSqrt b ∧ q = ceilSqrt b) := by
  let m := ceilSqrt b
  change (m ≤ leadingDigit b p ∧ m ≤ leadingDigit b q) ↔
    (b = m^2-1 ∧ p=m ∧ q=m)
  have hmSq : b ≤ m^2 := (ceilSqrt_bounds (by omega : 0 < b)).2
  have hm2 : 2 ≤ m := by
    by_contra! hh
    have h1 : m ≤ 1 := by omega
    have hsq : m*m ≤ 1 := Nat.mul_le_mul h1 h1
    rw [pow_two] at hmSq
    omega
  have hb' : 1 < b := by omega
  constructor
  · rintro ⟨hlp, hlq⟩
    have hev := evenLength_of_first_digit hb' hmSq hp.ne_zero hlen hq.ne_zero hlp hlq
    have hdvd := base_succ_dvd_of_even_palindrome hpal hev
    have hone : leadingDigit b (b+1) = 1 := by rw [leadingDigit, digits_base_succ hb']; rfl
    have heq : b+1 = p*q := by
      rcases divisors_of_prime_product hp hq hdvd with h | h | h | h
      · omega
      · rw [← h, hone] at hlp; omega
      · rw [← h, hone] at hlq; omega
      · exact h
    have hmp := leading_lower_value (by omega : 0 < b) hp.ne_zero hlp
    have hmq := leading_lower_value (by omega : 0 < b) hq.ne_zero hlq
    have hgap : b + 1 < (m+1)*m := by
      nlinarith only [hmSq, hm2]
    have hpe : p = m := by
      by_contra h
      have hlarge := Nat.mul_le_mul (by omega : m+1 ≤ p) hmq
      omega
    have hqe : q = m := by
      by_contra h
      have hlarge := Nat.mul_le_mul (by omega : m+1 ≤ q) hmp
      rw [mul_comm q p] at hlarge
      omega
    rw [hpe, hqe] at heq
    exact ⟨by rw [pow_two]; omega, hpe, hqe⟩
  · rintro ⟨hbEq, hpe, hqe⟩
    have hsq := Nat.mul_le_mul_left m hm2
    rw [pow_two] at hbEq
    have hmb : m < b := by omega
    have hd := Nat.digits_of_lt b m (by omega) hmb
    simp [hpe, hqe, leadingDigit, hd]

end PalindromeBases
