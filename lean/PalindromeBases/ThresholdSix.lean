import PalindromeBases.Threshold
import PalindromeBases.Upper

namespace PalindromeBases

private theorem witness6 {b p q : ℕ} (a c s : List ℕ)
    (hp : p.Prime) (hq : q.Prime) (ha : Nat.digits b p = a) (hc : Nat.digits b q = c)
    (hs : Nat.digits b (p*q) = s) (hlen : a.length = c.length) (hpal : s.reverse = s)
    (hmin : ∀ i : Fin 6, i.val ∉ a ∧ i.val ∉ c) : ¬ DigitBelow 6 b := by
  apply not_digitBelow_iff.mpr
  refine ⟨p,q,hp,hq,by simpa only [ha, hc] using hlen,by simpa only [hs] using hpal,?_,?_⟩
  · intro x hx
    by_contra! h
    exact (hmin ⟨x,h⟩).1 (ha ▸ hx)
  · intro x hx
    by_contra! h
    exact (hmin ⟨x,h⟩).2 (hc ▸ hx)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem prime38Left : Nat.Prime 488349997 :=
  primeOfTrialGrid 173 (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide)

private theorem prime38Right : Nat.Prime 488432171 :=
  primeOfTrialGrid 173 (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide)

local macro "verify6" : tactic =>
  `(tactic| all_goals first
    | exact prime38Left
    | exact prime38Right
    | (apply digitsFromList <;> first | decide | (intro _; decide +revert))
    | (solve | norm_num)
    | decide)

private theorem fails38 : ¬ DigitBelow 6 38 := by
  apply witness6 (p := 488349997) (q := 488432171)
    [27, 19, 30, 7, 6, 6] [7, 16, 11, 9, 6, 6]
    [37, 37, 27, 14, 7, 23, 7, 14, 27, 37, 37]
  verify6

private theorem fails39 : ¬ DigitBelow 6 39 := by
  apply witness6 (p := 365411) (q := 373501)
    [20, 9, 6, 6] [37, 21, 11, 6]
    [38, 30, 26, 37, 26, 30, 38]
  verify6

private theorem fails40 : ¬ DigitBelow 6 40 := by
  apply witness6 (p := 393847) (q := 413537)
    [7, 6, 6, 6] [17, 18, 18, 6]
    [39, 30, 21, 8, 21, 30, 39]
  verify6

private theorem fails41 : ¬ DigitBelow 6 41 := by
  apply witness6 (p := 257) (q := 257)
    [11, 6] [11, 6]
    [39, 11, 39]
  verify6

private theorem fails42 : ¬ DigitBelow 6 42 := by
  apply witness6 (p := 457609) (q := 498761)
    [19, 17, 7, 6] [11, 31, 30, 6]
    [41, 24, 16, 11, 16, 24, 41]
  verify6

private theorem fails43 : ¬ DigitBelow 6 43 := by
  apply witness6 (p := 271) (q := 281)
    [13, 6] [23, 6]
    [41, 7, 41]
  verify6

private theorem fails44 : ¬ DigitBelow 6 44 := by
  apply witness6 (p := 12109) (q := 12163)
    [9, 11, 6] [19, 12, 6]
    [39, 12, 43, 12, 39]
  verify6

private theorem fails45 : ¬ DigitBelow 6 45 := by
  apply witness6 (p := 12539) (q := 13669)
    [29, 8, 6] [34, 33, 6]
    [41, 35, 39, 35, 41]
  verify6

private theorem fails46 : ¬ DigitBelow 6 46 := by
  apply witness6 (p := 293) (q := 311)
    [17, 6] [35, 6]
    [43, 2, 43]
  verify6

private theorem fails47 : ¬ DigitBelow 6 47 := by
  apply witness6 (p := 293) (q := 307)
    [11, 6] [25, 6]
    [40, 33, 40]
  verify6

private theorem fails48 : ¬ DigitBelow 6 48 := by
  apply witness6 (p := 7) (q := 7)
    [7] [7]
    [1, 1]
  verify6

private theorem fails49 : ¬ DigitBelow 6 49 := by
  apply witness6 (p := 307) (q := 373)
    [13, 6] [30, 7]
    [47, 33, 47]
  verify6

/-- The complete classification for digit upper bound five (strict threshold six). -/
theorem six_classification {b : ℕ} (hb : 2 ≤ b) : DigitBelow 6 b ↔ b ≤ 37 := by
  constructor
  · intro h
    by_contra! hbig
    by_cases ht : 50 ≤ b
    · exact prime_square_witness hb Nat.prime_seven (by decide : 6 ≤ 7)
        (Or.inr (by norm_num; omega)) h
    · have h38 : 38 ≤ b := by omega
      have h49 : b ≤ 49 := by omega
      interval_cases b <;> first
        | exact fails38 h
        | exact fails39 h
        | exact fails40 h
        | exact fails41 h
        | exact fails42 h
        | exact fails43 h
        | exact fails44 h
        | exact fails45 h
        | exact fails46 h
        | exact fails47 h
        | exact fails48 h
        | exact fails49 h
  · intro h
    exact composite_lower (by decide : 4 ≤ 6) (by decide) hb h

end PalindromeBases
