import PalindromeBases.Lower

namespace PalindromeBases

/-- The first two decimal digits, read from the most significant end. -/
def leadingTwo (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse.take 2

/-- A digit at most two occurs among the leading two digits of one of the factors. -/
theorem decimal_leading_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlen : (Nat.digits 10 p).length = (Nat.digits 10 q).length)
    (hl : 2 ≤ (Nat.digits 10 p).length)
    (hpal : (Nat.digits 10 (p * q)).reverse = Nat.digits 10 (p * q)) :
    ∃ d, (d ∈ leadingTwo p ∨ d ∈ leadingTwo q) ∧ d ≤ 2 := by
  by_contra h
  have hp3 (d : ℕ) (hd : d ∈ leadingTwo p) : 3 ≤ d := by
    by_contra! hsmall
    exact h ⟨d, Or.inl hd, by omega⟩
  have hq3 (d : ℕ) (hd : d ∈ leadingTwo q) : 3 ≤ d := by
    by_contra! hsmall
    exact h ⟨d, Or.inr hd, by omega⟩
  have heven := evenLength_of_two_digits (b := 10) (a := 3) (p := p) (q := q)
    (by decide) (by decide) hlen hl hp3 hq3
  have hdiv := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal) heven
  rcases (show Nat.Prime 11 by decide).dvd_mul.mp hdiv with hdiv | hdiv
  · rcases (Nat.dvd_prime hp).mp hdiv with impossible | heq
    · omega
    · subst p
      have := hp3 1 (by norm_num [leadingTwo, Nat.digits_def' (by decide : 1 < 10)])
      omega
  · rcases (Nat.dvd_prime hq).mp hdiv with impossible | heq
    · omega
    · subst q
      have := hq3 1 (by norm_num [leadingTwo, Nat.digits_def' (by decide : 1 < 10)])
      omega

/-- Finite check of the one-digit pairs. Zero and one are excluded by primality. -/
private theorem single_digit_pairs :
    ∀ p q : Fin 10, 3 ≤ p.val → 3 ≤ q.val → p.val.Prime → q.val.Prime →
      (Nat.digits 10 (p.val * q.val)).reverse = Nat.digits 10 (p.val * q.val) →
      p.val = 3 ∧ q.val = 3 := by
  have prime_cases : ∀ r : Fin 10, 3 ≤ r.val → r.val.Prime →
      r.val = 3 ∨ r.val = 5 ∨ r.val = 7 := by decide
  intro p q hp hq hpp hqq hpal
  rcases prime_cases p hp hpp with h | h | h <;>
    rcases prime_cases q hq hqq with k | k | k <;>
    norm_num [h, k, Nat.digits_def' (by decide : 1 < 10)] at hpal ⊢

/-- Among same-length prime factors of a decimal palindrome, all factor digits
are at least three exactly for the ordered pair (3,3). -/
theorem decimal_only_three {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlen : (Nat.digits 10 p).length = (Nat.digits 10 q).length)
    (hpal : (Nat.digits 10 (p * q)).reverse = Nat.digits 10 (p * q)) :
    (∀ d, d ∈ Nat.digits 10 p ∨ d ∈ Nat.digits 10 q → 3 ≤ d) ↔ p = 3 ∧ q = 3 := by
  constructor
  · intro hall
    by_cases hl : 2 ≤ (Nat.digits 10 p).length
    · obtain ⟨d, hd, hsmall⟩ := decimal_leading_two hp hq hlen hl hpal
      have mem_digits {n : ℕ} (hw : d ∈ leadingTwo n) : d ∈ Nat.digits 10 n := by
        have hr : d ∈ (Nat.digits 10 n).reverse := List.mem_of_mem_take hw
        simpa using hr
      have := hall d (hd.imp mem_digits mem_digits)
      omega
    · have hpLen : (Nat.digits 10 p).length = 1 := by
        have hpos := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero :
          Nat.digits 10 p ≠ [])
        omega
      have hqLen : (Nat.digits 10 q).length = 1 := hlen.symm.trans hpLen
      have pSmall : p < 10 := by
        simpa only [hpLen, pow_one] using
          (Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide))
      have qSmall : q < 10 := by
        simpa only [hqLen, pow_one] using
          (Nat.lt_base_pow_length_digits (b := 10) (m := q) (by decide))
      have hp3 := hall p (Or.inl (by simp [Nat.digits_of_lt 10 p hp.ne_zero pSmall]))
      have hq3 := hall q (Or.inr (by simp [Nat.digits_of_lt 10 q hq.ne_zero qSmall]))
      exact single_digit_pairs ⟨p, pSmall⟩ ⟨q, qSmall⟩ hp3 hq3 hp hq hpal
  · rintro ⟨rfl, rfl⟩ d hd
    have hdigits := Nat.digits_of_lt 10 3 (by decide) (by decide)
    simp [hdigits] at hd
    omega

/-- Three is the least digit among the two factors precisely for 3 times 3. -/
theorem decimal_minimum_three_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlen : (Nat.digits 10 p).length = (Nat.digits 10 q).length)
    (hpal : (Nat.digits 10 (p * q)).reverse = Nat.digits 10 (p * q)) :
    IsLeast {d : ℕ | d ∈ Nat.digits 10 p ∨ d ∈ Nat.digits 10 q} 3 ↔ p = 3 ∧ q = 3 := by
  constructor
  · intro h
    exact (decimal_only_three hp hq hlen hpal).mp (fun _ hd => h.2 hd)
  · rintro ⟨rfl, rfl⟩
    constructor
    · change 3 ∈ Nat.digits 10 3 ∨ 3 ∈ Nat.digits 10 3
      norm_num [Nat.digits_def' (by decide : 1 < 10)]
    · intro d hd
      exact (decimal_only_three hp hq hlen hpal).mpr ⟨rfl, rfl⟩ d hd

/-- Both thresholds are attained. All leading digits in 23 and 43 are at least
two, and the exceptional pair (3,3) has the one-digit palindrome 9 as its product. -/
theorem decimal_sharp_examples :
    Nat.Prime 23 ∧ Nat.Prime 43 ∧ 23 * 43 = 989 ∧
    leadingTwo 23 = [2, 3] ∧ leadingTwo 43 = [4, 3] ∧
    (Nat.digits 10 989).reverse = Nat.digits 10 989 ∧
    Nat.Prime 3 ∧ (3 : ℕ) * 3 = 9 ∧
    Nat.digits 10 3 = [3] ∧ (Nat.digits 10 9).reverse = Nat.digits 10 9 := by
  norm_num [leadingTwo, Nat.digits_def' (by decide : 1 < 10)]

end PalindromeBases
