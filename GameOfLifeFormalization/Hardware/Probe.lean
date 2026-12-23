import GameOfLifeFormalization.Hardware.RegisterTable

/-!
# The zero-test probe

An east LWSS crosses the track at position 0: against block 0 it leaves the loaf
(`probe_hit`, one certificate); against a block at `n ≥ 1` it passes untouched
(`ZoneCore.probe_pass_run`, rows apart). So the surviving ship *is* the probe's answer bit.
-/

open Register RegisterTable LifeSet Device

namespace Probe

/-- The probe, 30 columns before position 0, two generations into its period: the lag of the gated
    bus. The same loaf comes out as for lag 0. -/
def probe : Port := ⟨.east, (-4, -30), 2⟩

def box : BoundingBox := ⟨-6, 3, -32, 3⟩

/-- **Zero.** The probe turns block 0 into the loaf, inside `box`. -/
theorem probe_cert : StaysIn (probe.ship ∪ SL.block) [box] 60 ∧ step^[60] (probe.ship ∪ SL.block) = SL.loaf :=
  certifyBV _ box 60 _
    (by simp (disch := decide) only [bitcert]; decide +kernel)

theorem probe_hit : step^[60] (probe.ship ∪ SL.block) = SL.loaf := probe_cert.2

end Probe
