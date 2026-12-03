import PalindromeBases.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.NormNum.Prime

namespace PalindromeBases

/-- Mathlib stores the leading digit last. The empty expansion is given value zero. -/
def leadingDigit (b n : ℕ) : ℕ := (Nat.digits b n).getLast?.getD 0

theorem leadingDigit_mem {b n : ℕ} (hn : n ≠ 0) : leadingDigit b n ∈ Nat.digits b n := by
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  simp [leadingDigit, List.getLast?_eq_getLast hne]

/-- The leading place alone supplies this lower bound. -/
theorem firstDigitBound {b a n : ℕ} (hn : n ≠ 0)
    (hd : a ≤ leadingDigit b n) :
    a * b ^ ((Nat.digits b n).length - 1) ≤ n := by
  let ds := Nat.digits b n
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  let z := ds.getLast hne
  have hz : a ≤ z := by
    change a ≤ ds.getLast?.getD 0 at hd
    simpa [z, List.getLast?_eq_getLast hne] using hd
  have heq : ds.dropLast ++ [z] = ds := List.dropLast_append_getLast hne
  change a * b ^ (ds.length - 1) ≤ n
  rw [← List.length_dropLast]
  calc
    _ ≤ b ^ ds.dropLast.length * z := by
      rw [mul_comm a]
      exact Nat.mul_le_mul_left _ hz
    _ ≤ Nat.ofDigits b (ds.dropLast ++ [z]) := by
      rw [Nat.ofDigits_append, Nat.ofDigits_singleton]
      omega
    _ = n := by rw [heq]; exact Nat.ofDigits_digits b n

private theorem twoDigitBound {b a n : ℕ} (hl : 2 ≤ (Nat.digits b n).length)
    (hd : ∀ x ∈ (Nat.digits b n).reverse.take 2, a ≤ x) :
    (a * b + a) * b ^ ((Nat.digits b n).length - 2) ≤ n := by
  cases hr : (Nat.digits b n).reverse with
  | nil =>
      have he := congrArg List.length hr
      simp only [List.length_reverse, List.length_nil] at he
      omega
  | cons x xs =>
      cases xs with
      | nil =>
          have he := congrArg List.length hr
          simp only [List.length_reverse, List.length_cons, List.length_nil] at he
          omega
      | cons y ys =>
          have hx := hd x (by simp [hr])
          have hy := hd y (by simp [hr])
          have he : Nat.digits b n = ys.reverse ++ [y, x] := by
            simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hr
          have hlen : (Nat.digits b n).length - 2 = ys.reverse.length := by simp [he]
          have hval : a * b + a ≤ Nat.ofDigits b [y,x] := calc
            _ ≤ x * b + y := Nat.add_le_add (Nat.mul_le_mul_right b hx) hy
            _ = _ := by simp [Nat.ofDigits, mul_comm, add_comm]
          rw [hlen]
          calc
            _ ≤ b ^ ys.reverse.length * Nat.ofDigits b [y,x] := by
              rw [mul_comm (a * b + a)]
              exact Nat.mul_le_mul_left _ hval
            _ ≤ Nat.ofDigits b (ys.reverse ++ [y,x]) := by rw [Nat.ofDigits_append]; omega
            _ = n := by rw [← he, Nat.ofDigits_digits]

private theorem evenLength_of_lowerBound {b k p q : ℕ} (hb : 1 < b)
    (hp : (Nat.digits b p).length = k + 1) (hq : (Nat.digits b q).length = k + 1)
    (hlo : b ^ (2 * k + 1) ≤ p * q) : Even (Nat.digits b (p * q)).length := by
  have hpUpper : p < b ^ (k + 1) := by
    simpa only [hp] using (@Nat.lt_base_pow_length_digits b p hb)
  have hqUpper : q < b ^ (k + 1) := by
    simpa only [hq] using (@Nat.lt_base_pow_length_digits b q hb)
  have hn : 0 < p * q := lt_of_lt_of_le (pow_pos (by omega : 0 < b) _) hlo
  have hqpos : 0 < q := by by_contra! hh; simp [show q = 0 by omega] at hn
  have hhi : p * q < b ^ ((2 * k + 1) + 1) := calc
    _ < b ^ (k + 1) * q := Nat.mul_lt_mul_of_pos_right hpUpper hqpos
    _ ≤ b ^ (k + 1) * b ^ (k + 1) := Nat.mul_le_mul_left _ hqUpper.le
    _ = _ := by rw [← pow_add]; congr 1; omega
  refine ⟨k + 1, ?_⟩
  rw [Nat.digits_len b (p * q) hb hn.ne', Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
  omega

/-- Two leading digits at least a force an even-length product when
the square of that two-digit prefix fills three powers of the base. -/
theorem evenLength_of_two_digits {b a p q : ℕ} (hb : 1 < b) (ha : b^3 ≤ (a*b+a)^2)
    (hlen : (Nat.digits b p).length = (Nat.digits b q).length)
    (hl : 2 ≤ (Nat.digits b p).length)
    (hp : ∀ x ∈ (Nat.digits b p).reverse.take 2, a ≤ x)
    (hq : ∀ x ∈ (Nat.digits b q).reverse.take 2, a ≤ x) :
    Even (Nat.digits b (p*q)).length := by
  let k := (Nat.digits b p).length - 2
  have hlp : (Nat.digits b p).length = (k + 1) + 1 := by dsimp [k]; omega
  have hlq := hlen.symm.trans hlp
  have hpLo : (a*b+a) * b^k ≤ p := twoDigitBound hl hp
  have hqLo : (a*b+a) * b^k ≤ q := by
    change (a*b+a) * b^((Nat.digits b p).length - 2) ≤ q
    rw [hlen]
    exact twoDigitBound (hlen ▸ hl) hq
  apply evenLength_of_lowerBound hb hlp hlq
  calc
    _ = b ^ (3 + (k + k)) := by congr 1; omega
    _ = b^3 * (b^k * b^k) := by rw [pow_add, pow_add]
    _ ≤ (a*b+a)^2 * (b^k * b^k) := Nat.mul_le_mul_right _ ha
    _ = ((a*b+a) * b^k) * ((a*b+a) * b^k) := by ring
    _ ≤ _ := Nat.mul_le_mul hpLo hqLo

theorem evenLength_of_first_digit {b a p q : ℕ} (hb : 1 < b) (ha : b ≤ a^2)
    (hn : p ≠ 0) (hlen : (Nat.digits b p).length = (Nat.digits b q).length)
    (hm : q ≠ 0) (hp : a ≤ leadingDigit b p)
    (hq : a ≤ leadingDigit b q) : Even (Nat.digits b (p*q)).length := by
  let k := (Nat.digits b p).length - 1
  have hne : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlpos := List.length_pos_iff.mpr hne
  have hlp : (Nat.digits b p).length = k + 1 := by dsimp [k]; omega
  have hpLo : a * b^k ≤ p := firstDigitBound hn hp
  have hqLo : a * b^k ≤ q := by
    change a * b^((Nat.digits b p).length - 1) ≤ q
    rw [hlen]
    exact firstDigitBound hm hq
  apply evenLength_of_lowerBound hb hlp (hlen.symm.trans hlp)
  calc
    _ = b^(1+(k+k)) := by congr 1; omega
    _ = b * (b^k * b^k) := by rw [pow_add, pow_add, pow_one]
    _ ≤ a^2 * (b^k * b^k) := Nat.mul_le_mul_right _ ha
    _ = (a * b^k) * (a * b^k) := by ring
    _ ≤ _ := Nat.mul_le_mul hpLo hqLo

private theorem five_le_of_large_prime_digits {b p : ℕ} (hb : 5 ≤ b) (hp : p.Prime)
    (hd : ∀ x ∈ Nat.digits b p, 4 ≤ x) : 5 ≤ p := by
  by_contra! hh
  have he := Nat.digits_of_lt b p hp.ne_zero (by omega)
  have h4 := hd p (by simp [he])
  have : p = 4 := by omega
  subst p
  norm_num at hp

private theorem one_mem_base_succ {b : ℕ} (hb : 1 < b) : 1 ∈ Nat.digits b (b + 1) := by
  rw [show b + 1 = 1 + b * 1 by omega]
  rw [Nat.digits_add b hb 1 1 hb (Or.inl (by decide))]
  simp

theorem divisors_of_prime_product {t p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hdiv : t ∣ p*q) : t = 1 ∨ t = p ∨ t = q ∨ t = p*q := by
  obtain ⟨a, c, ha, hc, hac⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  rcases (Nat.dvd_prime hp).mp ha with ha | ha <;>
    rcases (Nat.dvd_prime hq).mp hc with hc | hc <;>
      simp only [ha, hc, one_mul, mul_one] at hac <;>
        first | exact Or.inl hac | exact Or.inr (Or.inl hac)
              | exact Or.inr (Or.inr (Or.inl hac)) | exact Or.inr (Or.inr (Or.inr hac))

theorem lower {b : ℕ} (hb : 2 ≤ b) (h17 : b ≤ 17) : SmallDigitProperty b := by
  intro p q hp hq hlen hpal
  have hb' : 1 < b := by omega
  by_cases hsmall : b ≤ 4
  · have hne : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
    have hmem := List.getLast_mem hne
    refine ⟨_, Or.inl hmem, ?_⟩
    have := Nat.digits_lt_base hb' hmem
    omega
  have hb5 : 5 ≤ b := by omega
  by_contra hnone
  have hpd (d) (hm : d ∈ Nat.digits b p) : 4 ≤ d := by
    by_contra! h
    exact hnone ⟨d, Or.inl hm, by omega⟩
  have hqd (d) (hm : d ∈ Nat.digits b q) : 4 ≤ d := by
    by_contra! h
    exact hnone ⟨d, Or.inr hm, by omega⟩
  have hp5 := five_le_of_large_prime_digits hb5 hp hpd
  have hq5 := five_le_of_large_prime_digits hb5 hq hqd
  have h25 : 25 ≤ p * q := Nat.mul_le_mul hp5 hq5
  have hev : Even (Nat.digits b (p*q)).length := by
    by_cases h16 : b ≤ 16
    · exact evenLength_of_first_digit (a := 4) hb' h16 hp.ne_zero hlen hq.ne_zero
        (hpd _ (leadingDigit_mem hp.ne_zero)) (hqd _ (leadingDigit_mem hq.ne_zero))
    have heqb : b = 17 := by omega
    subst b
    by_cases hl : 2 ≤ (Nat.digits 17 p).length
    · apply evenLength_of_two_digits (b := 17) (a := 4) (by decide) (by decide) hlen hl
      · intro x hx; exact hpd x (List.mem_reverse.mp (List.take_subset _ _ hx))
      · intro x hx; exact hqd x (List.mem_reverse.mp (List.take_subset _ _ hx))
    · have hne : Nat.digits 17 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
      have hlpos := List.length_pos_iff.mpr hne
      have hlp : (Nat.digits 17 p).length = 0 + 1 := by omega
      exact evenLength_of_lowerBound (by decide : 1 < 17) hlp (hlen.symm.trans hlp) (by norm_num; omega)
  have hdiv := base_succ_dvd_of_even_palindrome hpal hev
  rcases divisors_of_prime_product hp hq hdiv with h | h | h | h
  · omega
  · have := hpd 1 (h ▸ one_mem_base_succ hb'); omega
  · have := hqd 1 (h ▸ one_mem_base_succ hb'); omega
  · omega

end PalindromeBases
