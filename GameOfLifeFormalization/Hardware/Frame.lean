import GameOfLifeFormalization.BitsFile

/-!
# The global frame

A zone is built in its own frame (`ZoneData`): gated input `j` enters at column `-zoneReach` on row
`gatedRow + 408 j`, the output leaves at `(zoneOutRow, zoneOutCol)`. The middle stage moves zone `z`
to `(zoneRow + zonePitch z, xo + Lg + zoneReach)`, so inputs start at the cut `xo + Lg`. A zone
ticks in `zoneTick` (`feedLatency` then its core); every return lane takes `retLatency + 2 xo + 2
Lg`.
-/

namespace Frame

/-- Rows between two neighbouring zones. -/
@[consts] def zonePitch : ℤ := 44880
/-- The row of zone 0's origin. -/
@[consts] def zoneRow : ℤ := 7140
/-- How far west of its origin a zone's inputs enter. -/
@[consts] def zoneReach : ℤ := 120000
/-- The row of a zone's output port, in its own frame. -/
@[consts] def zoneOutRow : ℤ := -4
/-- The column of a zone's output port, in its own frame. -/
@[consts] def zoneOutCol : ℤ := 22290
/-- The row of a zone's first gated input, in its own frame. -/
@[consts] def gatedRow : ℤ := -5100
/-- The latency of a zone's feed: every input reaches the core at once. -/
@[consts] def feedLatency : ℕ := 375000
/-- One zone tick: the feed, then the register core. -/
@[consts] def zoneTick : ℕ := 419640
/-- The fixed part of every return lane's latency. -/
@[consts] def retLatency : ℕ := 546600

end Frame
