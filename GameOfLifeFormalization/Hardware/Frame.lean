import GameOfLifeFormalization.Hardware.ZoneData

/-!
# The global frame

A zone is built in its own frame (`ZoneData`): gated input `j` enters at the cut, column
`-zoneReach`, on row `gatedRow + P j` (`P = 544`, the bus's lane pitch); the output leaves at
`(zoneOutRow, zoneOutCol)`, where the probe is after the core's run. The middle stage moves zone
`z` to `(zoneRow + zonePitch z, xo + Lg + zoneReach)`, so inputs start at the cut `xo + Lg`. A zone
ticks in `zoneTick`: the feed (`ZoneData.feedLatency`), then the core's `coreM` periods.
-/


namespace Frame

/-- A zone's index as an integer. -/
@[layout] def zz (z : Fin 3) : ℤ := ((z : ℕ) : ℤ)

/-- Rows between two neighbouring zones: 110 lane slots of the bus (`kitG.P` rows each), the fan's
    step from one zone's lanes to the next (`Fan.Geo.base`). -/
@[consts] def zonePitch : ℤ := (kitG.P : ℤ) * 110
/-- How far west of its origin a zone's inputs enter: the cut. -/
@[consts] def zoneReach : ℤ := -ZoneData.cut
/-- The probe's port (`Probe.probe`), as numbers. -/
@[consts] lemma probe_phase : Probe.probe.phase = (-4, -30) := rfl
/-- The zone's output port, in its own frame: the probe, `coreM` periods east
    (`ZoneCore.Geo.out`). -/
@[consts] def zoneOutRow : ℤ := Probe.probe.phase.1
@[consts] def zoneOutCol : ℤ := Probe.probe.phase.2 + 2 * ZoneData.coreM
/-- The row of a zone's first gated input, in its own frame: the lowest gated lane, 12. -/
@[consts] def gatedRow : ℤ := ZoneData.gRowOf 12
/-- The row of zone 0's origin: its first gated input meets the fan's slot 5 (`Fan.Geo.base`). -/
@[consts] def zoneRow : ℤ := kitG.P * 5 - gatedRow
/-- The latency of a zone's feed: every input reaches the core at once. -/
@[consts] def feedLatency : ℕ := ZoneData.feedLatency
/-- One zone tick: the feed, then the register core. -/
@[consts] def zoneTick : ℕ := feedLatency + 4 * ZoneData.coreM

end Frame
