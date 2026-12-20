import GameOfLifeFormalization.Hardware.RegisterTable

/-!
# The zero-test probe

An east LWSS crosses the track at position 0: against block 0 it leaves the loaf,
shape 1 (`probe_hit`, one certificate); against a block at `n ≥ 1` it passes untouched
(`ZoneCore.probe_pass_run`, rows apart). So the surviving ship *is* the probe's answer bit.
-/

open Register RegisterTable LifeSet Device

namespace Probe

/-- The probe, 30 columns before position 0, two generations into its period: the lag of the gated
    bus. The same loaf comes out as for lag 0. -/
def probe : Port := ⟨.east, (-4, -30), 2⟩

def box : BoundingBox := ⟨-6, 3, -32, 3⟩

/-- **Zero.** The probe turns block 0 into the loaf (shape 1), inside `box`. -/
theorem probe_cert : StaysIn (probe.ship ∪ shape0) [box] 60 ∧ step^[60] (probe.ship ∪ shape0) = shape1 :=
  certifyBV _ box 60 _
    (by simp (disch := decide) only [bitcert]; decide +kernel)

theorem probe_hit : step^[60] (probe.ship ∪ shape0) = shape1 := probe_cert.2

lemma shape0_rows : ∀ p ∈ shape0, 0 ≤ p.1 ∧ p.1 ≤ 1 := by
  intro p hp
  have h := BitCert.tile_in _ shape0_box _ (by decide) p hp
  rw [BoundingBox.contains_iff] at h
  exact ⟨h.1, h.2.1⟩

end Probe
