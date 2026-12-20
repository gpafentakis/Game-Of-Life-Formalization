import GameOfLifeFormalization.FiniteProof
import GameOfLifeFormalization.Hardware.Readout

/-!
# The Game of Life is Turing complete (one finite pattern per input)

For every finite controller `δ` with display `disp`, the global loop (`LoopInst.loop`) and its
read-out (`Readout`) form a `LifeLoop`: a loop tick is a tick-machine tick (`LoopSem.tick`); the
start is a core, a head and a block on a ray (`Readout.init`); halting, display and `R` are read
from fixed windows (`Readout.halt`, `Readout.shows`, `Readout.ray`).
`FiniteProof.finite_turing_complete_of_loops` gives the classical statement.
-/

open TickMachine CounterMachine ZoneCore FiniteProof

namespace FiniteTheorem

variable {S V : Type} [Fintype S] [DecidableEq S] [Inhabited S] [Fintype V] [DecidableEq V]
  [Inhabited V] (δ : S → Act Reg S) (disp : S → V)

/-- **The loop for a controller.** -/
noncomputable def lifeLoop : LifeLoop δ disp where
  G := ZoneModule.G₀
  n := 6 + LoopInst.w δ disp
  g := LoopInst.loop δ disp
  hloop := GlobalLoop.loop_closes _
  J := LoopSem.Jk δ disp
  sx := LoopSem.sx δ disp
  jn := LoopSem.jn δ disp
  sst := LoopSem.sst δ disp
  nxt := LoopSem.nxt δ disp
  nxt_spec := fun st c hv hl => LoopSem.nxt_spec δ disp st c hv hl
  tick := fun c a zs j hv hl => LoopSem.tick δ disp c a zs j hv hl
  fresh := Readout.fresh
  fresh_valid := Readout.fresh_valid
  fresh_reg := Readout.fresh_reg
  core := Readout.core₀ δ disp
  hd := Readout.hd δ disp
  blk := RegisterTable.shape0
  origin := Readout.zR δ disp
  dir := Readout.rdir
  j₀ := Readout.j₀ δ disp
  init := fun s v => Readout.init δ disp s v
  haltW := {Readout.hcell δ disp}
  haltP := {Readout.hcell δ disp}
  viewW := Readout.viewW δ disp
  view := Readout.view δ disp
  Settled := Readout.Settled
  halt := fun c a zs j _ => Readout.halt δ disp c a zs j
  shows := fun s a zs j _ w hw => Readout.shows δ disp s a zs j w hw
  ray := fun c a zs jk hv hs hb j => Readout.ray δ disp c a zs jk hv hs hb j
  settle := fun st hv _ => Readout.settle δ disp st hv

/-- **Turing completeness of the Game of Life**, in the classical form: for every Turing
    machine there are a finite core, a block, head pieces, a read-out and a tick length such
    that the machine halts on input `l` with output `T` iff the single finite pattern built from
    `l` eventually always shows halting and shows `T`. -/
theorem life_finite_turing_complete : FiniteStatement.FiniteTuringComplete :=
  finite_turing_complete_of_loops fun _ _ _ _ _ _ _ _ δ disp => ⟨lifeLoop δ disp⟩

end FiniteTheorem
