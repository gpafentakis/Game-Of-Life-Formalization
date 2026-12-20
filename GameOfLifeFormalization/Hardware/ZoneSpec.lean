import GameOfLifeFormalization.Hardware.Controller
import GameOfLifeFormalization.Hardware.ZoneModule

/-!
# What a zone does

The 15 lanes of a zone carry the controller's 14 gated bits of a command (`Controller.gbit`) and the
token, which is always on. The local gate turns these into the core's 40 input bits `ZoneCore.enc
c`: the gated lanes pass through, and every clock ship is a copy of the token. So one tick of the
zone is one tick of the abstract register, after the core has idled while the lanes ran
(`zone_tick`).
-/

open LGate Device ZoneData TickMachine ZoneCore

namespace ZoneModule

/-- The lane bits of a command: the gated bits, then the token. -/
def zin (c : Cmd) : Fin 15 → Bool := fun i =>
  if (i : ℕ) < 14 then Controller.gbit c i else true

/-- **The lanes of a command become the core's input bits.** -/
lemma feed_enc (c : Cmd) : feed.fn (zin c) = ZoneCore.enc c := by
  rw [feed_spec.fn]
  funext i
  change (if h : ((permTab i : Fin 40) : ℕ) < 14 then _ else _) = _
  revert i
  cases c <;> decide +kernel

lemma idleSt_valid {st : St} (hv : Valid G₀ st) {j : ℕ} (hj : 4 ∣ j) :
    idleSt G₀ st j = waitSt st j ∧ Valid G₀ (idleSt G₀ st j) := by
  have : idleSt G₀ st j = waitSt st j := by rw [idleSt, if_pos hv]
  exact ⟨this, this ▸ valid_wait G₀ hv hj⟩

/-- **One tick of a zone** on a valid register and a legal command: the
    register waits out the lanes' latency, then takes the command. -/
theorem zone_tick (u : Unit) (st : St) (hv : Valid G₀ st) (c : Cmd) (hl : Legal st.reg c) :
    zone.ok (u, st) (zin c) ∧
    (zone.δ (u, st) (zin c)).2 = next G₀ (waitSt st Frame.feedLatency) c ∧
    zone.o (u, st) (zin c) = fun _ => decide (c = .probe ∧ st.reg.val ≠ 0) := by
  obtain ⟨hw, hv'⟩ := idleSt_valid hv (j := Frame.feedLatency) (by simp only [consts]; norm_num)
  unfold zone ZoneStage.zone
  simp only [SGate.seq_ok, SGate.seq_δ, SGate.seq_o, SGate.ofLGate_T,
    SGate.ofLGate_o, feed_spec.latency, feed_enc, core,
    decode_enc, hw, reg_wait]
  refine ⟨⟨trivial, by rw [← hw]; exact hv', c, rfl, hl⟩, ?_, ?_⟩ <;> trivial

end ZoneModule
