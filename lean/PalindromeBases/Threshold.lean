import PalindromeBases.Leading

namespace PalindromeBases

/-- A palindromic product of equally long primes must have a factor digit below m. -/
def DigitBelow (m b : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    (Nat.digits b p).length = (Nat.digits b q).length →
    (Nat.digits b (p * q)).reverse = Nat.digits b (p * q) →
    ∃ x, (x ∈ Nat.digits b p ∨ x ∈ Nat.digits b q) ∧ x < m

/-- Concrete counterexamples use the same digit convention as the positive statement. -/
theorem not_digitBelow_iff {m b : ℕ} : ¬ DigitBelow m b ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (Nat.digits b p).length = (Nat.digits b q).length ∧
      (Nat.digits b (p*q)).reverse = Nat.digits b (p*q) ∧
      (∀ x ∈ Nat.digits b p, m ≤ x) ∧ (∀ x ∈ Nat.digits b q, m ≤ x) := by
  classical
  unfold DigitBelow
  constructor
  · intro h
    push_neg at h
    obtain ⟨p,q,hp,hq,hlen,hpal,hmin⟩ := h
    exact ⟨p,q,hp,hq,hlen,hpal,fun x hx => hmin x (Or.inl hx),
      fun x hx => hmin x (Or.inr hx)⟩
  · rintro ⟨p,q,hp,hq,hlen,hpal,hpd,hqd⟩ prop
    obtain ⟨x,hx,hm⟩ := prop p q hp hq hlen hpal
    exact (not_le_of_gt hm) (hx.elim (hpd x) (hqd x))

private theorem product_eq_base_succ {m b p q : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b)
    (hp : p.Prime) (hq : q.Prime)
    (hpal : (Nat.digits b (p*q)).reverse = Nat.digits b (p*q))
    (heven : Even (Nat.digits b (p*q)).length)
    (hpd : ∀ x ∈ Nat.digits b p, m ≤ x) (hqd : ∀ x ∈ Nat.digits b q, m ≤ x) :
    b+1 = p*q := by
  have hone : 1 ∈ Nat.digits b (b+1) := by simp [digits_base_succ hb]
  rcases divisors_of_prime_product hp hq (base_succ_dvd_of_even_palindrome hpal heven)
    with h | h | h | h
  · omega
  · have := hpd 1 (h ▸ hone); omega
  · have := hqd 1 (h ▸ hone); omega
  · exact h

/-- Below the square threshold a failure forces the two identical prime factors m. -/
theorem exception_at_square {m b : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) (hbound : b ≤ m^2)
    (hfail : ¬ DigitBelow m b) : b+1 = m^2 ∧ m.Prime := by
  obtain ⟨p,q,hp,hq,hlen,hpal,hpd,hqd⟩ := not_digitBelow_iff.mp hfail
  have hlp := hpd _ (leadingDigit_mem hp.ne_zero)
  have hlq := hqd _ (leadingDigit_mem hq.ne_zero)
  have he := evenLength_of_first_digit hb hbound hp.ne_zero hlen hq.ne_zero hlp hlq
  have heq := product_eq_base_succ hm hb hp hq hpal he hpd hqd
  have hmp := leading_lower_value (by omega : 0 < b) hp.ne_zero hlp
  have hmq := leading_lower_value (by omega : 0 < b) hq.ne_zero hlq
  have hmax : b + 1 < (m+1)*m := by nlinarith only [hm,hbound]
  have pm : p = m := by
    by_contra h
    have := Nat.mul_le_mul (by omega : m+1 ≤ p) hmq
    omega
  have qm : q = m := by
    by_contra h
    have hlarge := Nat.mul_le_mul (by omega : m+1 ≤ q) hmp
    rw [mul_comm q p] at hlarge
    omega
  exact ⟨by simpa [pm,qm,pow_two] using heq, pm ▸ hp⟩

/-- The square of a single prime digit is either 11 or a one-digit palindrome. -/
theorem prime_square_witness {m b s : ℕ} (hb : 2 ≤ b) (hs : s.Prime) (hms : m ≤ s)
    (hex : b+1 = s^2 ∨ s^2 < b) : ¬ DigitBelow m b := by
  have h2 := hs.two_le
  have hsquare : s+2 ≤ s^2 := by nlinarith [Nat.mul_self_le_mul_self h2]
  have hsb : s < b := by rcases hex with h | h <;> omega
  have hds := Nat.digits_of_lt b s hs.ne_zero hsb
  apply not_digitBelow_iff.mpr
  refine ⟨s,s,hs,hs,rfl,?_,?_,?_⟩
  · rcases hex with h | h
    · rw [← pow_two, ← h, digits_base_succ hb]; rfl
    · rw [← pow_two, Nat.digits_of_lt b (s^2) (pow_ne_zero _ hs.ne_zero) h]; rfl
  all_goals simpa only [hds, List.mem_singleton, forall_eq] using hms

theorem prime_threshold_iff {m b : ℕ} (hm : m.Prime) (hb : 2 ≤ b) :
    DigitBelow m b ↔ b ≤ m^2 ∧ b+1 ≠ m^2 := by
  constructor
  · intro h
    constructor
    · by_contra! he
      exact prime_square_witness hb hm (le_refl m) (Or.inr he) h
    · intro he
      exact prime_square_witness hb hm (le_refl m) (Or.inl he) h
  · rintro ⟨hbnd,hne⟩
    by_contra hfail
    exact hne (exception_at_square hm.two_le hb hbnd hfail).1

/-- For a composite threshold, the square and one more base are both covered. -/
theorem composite_lower {m b : ℕ} (hm : 4 ≤ m) (hcomp : ¬ m.Prime) (hb : 2 ≤ b)
    (hbound : b ≤ m^2+1) : DigitBelow m b := by
  by_contra hfail
  by_cases hs : b ≤ m^2
  · exact hcomp (exception_at_square (by omega) hb hs hfail).2
  have hbase : b = m^2 + 1 := by omega
  obtain ⟨p,q,hp,hq,hlen,hpal,hpd,hqd⟩ := not_digitBelow_iff.mp hfail
  have larger (r : ℕ) (hr : r.Prime) (hd : ∀ x ∈ Nat.digits b r, m ≤ x) : m+1 ≤ r := by
    have hmr := leading_lower_value (by omega : 0 < b) hr.ne_zero
      (hd _ (leadingDigit_mem hr.ne_zero))
    have hne : r ≠ m := by rintro rfl; exact hcomp hr
    omega
  have hlarge := Nat.mul_le_mul (larger p hp hpd) (larger q hq hqd)
  have he : Even (Nat.digits b (p*q)).length := by
    by_cases hl : 2 ≤ (Nat.digits b p).length
    · have hsq : b^3 ≤ (m*b+m)^2 := by rw [hbase]; nlinarith
      apply evenLength_of_two_digits hb hsq hlen hl
      · intro x hx; exact hpd x (List.mem_reverse.mp (List.mem_of_mem_take hx))
      · intro x hx; exact hqd x (List.mem_reverse.mp (List.mem_of_mem_take hx))
    · have hpos := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero :
          Nat.digits b p ≠ [])
      have hlp : (Nat.digits b p).length = 0+1 := by omega
      apply evenLength_of_lowerBound hb hlp (hlen.symm.trans hlp)
      simp only [mul_zero, zero_add, pow_one]
      nlinarith only [hlarge,hbase]
  have heq := product_eq_base_succ (by omega) hb hp hq hpal he hpd hqd
  nlinarith only [hbase, hlarge, heq, hm]

/-- For a composite threshold and any prime s above it, only the indicated finite
band requires further work. Choosing the least such prime gives the tightest band. -/
theorem composite_band {m s b : ℕ} (hm : 4 ≤ m) (hc : ¬ m.Prime) (hs : s.Prime)
    (hms : m < s) (hb : 2 ≤ b) :
    (b ≤ m^2+1 ∧ DigitBelow m b) ∨
    (m^2+2 ≤ b ∧ b ≤ s^2 ∧ b+1 ≠ s^2) ∨
    ((b+1 = s^2 ∨ s^2 < b) ∧ ¬ DigitBelow m b) := by
  by_cases hlo : b ≤ m^2+1
  · exact Or.inl ⟨hlo, composite_lower hm hc hb hlo⟩
  by_cases hex : b+1 = s^2 ∨ s^2 < b
  · exact Or.inr (Or.inr ⟨hex, prime_square_witness hb hs hms.le hex⟩)
  · exact Or.inr (Or.inl (by omega))

/-- Digit upper bound four exhibits an interior missing base, namely 24. -/
theorem five_classification {b : ℕ} (hb : 2 ≤ b) :
    DigitBelow 5 b ↔ b ≤ 25 ∧ b ≠ 24 := by
  rw [prime_threshold_iff Nat.prime_five hb]
  norm_num
  omega

end PalindromeBases
