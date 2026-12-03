import PalindromeBases.Lower
import PalindromeBases.Upper
import PalindromeBases.Decimal
import PalindromeBases.Leading
import PalindromeBases.ThresholdSix

namespace PalindromeBases

/-- The fixed digit bound three holds precisely in integer bases 2 through 17. -/
theorem classification {b : ℕ} (hb : 2 ≤ b) :
    SmallDigitProperty b ↔ b ≤ 17 := by
  constructor
  · intro h
    by_contra! hlarge
    exact upper (by omega) h
  · exact lower hb

/-- The earlier digit-bound-three result in the strict-threshold notation. -/
theorem four_classification {b : ℕ} (hb : 2 ≤ b) :
    DigitBelow 4 b ↔ b ≤ 17 := by
  simpa only [DigitBelow, SmallDigitProperty, Nat.lt_succ_iff] using classification hb

end PalindromeBases
