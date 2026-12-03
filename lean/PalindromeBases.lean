import PalindromeBases.Lower
import PalindromeBases.Upper
import PalindromeBases.Decimal
import PalindromeBases.Leading

namespace PalindromeBases

/-- The fixed digit bound three holds precisely in integer bases 2 through 17. -/
theorem classification {b : ℕ} (hb : 2 ≤ b) :
    SmallDigitProperty b ↔ b ≤ 17 := by
  constructor
  · intro h
    by_contra! hlarge
    exact upper (by omega) h
  · exact lower hb

end PalindromeBases
