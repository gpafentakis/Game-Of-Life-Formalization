import GameOfLifeFormalization.Hardware.Combinators
import GameOfLifeFormalization.Hardware.StdBlock

/-!
# The blocks stage: delayed standard blocks

The controller runs at lag 2 and the token block at lag 1. `LGate.delay`
needs the input corridors clear of the bodies, so a block first gets one period of straight lanes
(`pre`), after which its bodies start at column 70. `delayed A d` is that gate started `d ≤ 4`
generations later; the spec is geometric, for any block.
-/

open LGate

namespace Blocks

variable {G : BusGeom} {w : ℕ}

/-- One period of straight lanes, then `A`. -/
def pre (A : StdBlock G w) : StdBlock G w := (StdBlock.rays G w 1).seq A

lemma pre_tight (A : StdBlock G w) : ∀ b ∈ (pre A).g.tight, 70 ≤ b.yMin := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · simp [StdBlock.rays, StdBlock.toBlock] at hb
  · have := (Block.shifted_band A.toBlock.htight _ hb).2.1
    simp only [StdBlock.rays, StdBlock.toBlock] at this
    (simp only [consts] at *; omega)

lemma pre_X (A : StdBlock G w) : (pre A).X = 60 + A.X := by show 30 * 1 + 30 + A.X = _; ring

/-- The delay spec of a prefixed block. -/
def delaySpec (A : StdBlock G w) (d : ℕ) (hd : d ≤ 4) : (pre A).g.DelaySpec d where
  Mk := 1
  hMk := by omega
  in_body i := by
    rw [(pre A).hinp i]
    refine BoxesSep.of_cols 9 (fun a ha => ?_) (fun b hb => by have := pre_tight A b hb; omega)
    rw [List.mem_singleton] at ha; subst ha
    rw [G.lane_corridor]; simp
  in_pair i j h := by
    rw [(pre A).hinp i, (pre A).hinp j]; exact G.lane_far i j (Fin.val_ne_of_ne h) _ _ _ _
  out_body j := by
    rw [(pre A).hout j]
    refine BoxesSep.symm (BoxesSep.of_cols ((pre A).X - 3)
      (fun a ha => ((pre A).htight a ha).2.2) (fun b hb => ?_))
    rw [List.mem_singleton] at hb; subst hb
    rw [G.lane_corridor]; simp
  out_pair i j h := by
    rw [(pre A).hout i, (pre A).hout j]; exact G.lane_far i j (Fin.val_ne_of_ne h) _ _ _ _

/-- **A block started `d` generations later.** -/
def delayed (A : StdBlock G w) (d : ℕ) (hd : d ≤ 4) : LGate w w :=
  (pre A).g.delay d (delaySpec A d hd)

lemma delayed_inp (A : StdBlock G w) (d : ℕ) (hd : d ≤ 4) (i : Fin w) :
    (delayed A d hd).inp i = (G.lane i 0).later d := by
  show ((pre A).g.inp i).later d = _; rw [(pre A).hinp]

lemma delayed_out (A : StdBlock G w) (d : ℕ) (hd : d ≤ 4) (i : Fin w) :
    (delayed A d hd).out i = (G.lane i (60 + A.X)).later d := by
  show ((pre A).g.out i).later d = _; rw [(pre A).hout, pre_X]; push_cast; rfl

lemma delayed_fn (A : StdBlock G w) (d : ℕ) (hd : d ≤ 4) : (delayed A d hd).fn = A.g.fn := by
  show BFun.seq id A.g.fn = _; rfl

lemma delayed_latency (A : StdBlock G w) (d : ℕ) (hd : d ≤ 4) :
    (delayed A d hd).latency = 120 + 2 * A.X + G.σ * A.k := by
  show (pre A).g.latency = _
  rw [(pre A).hlat, pre_X]; show 2 * (60 + A.X) + G.σ * (0 + A.k) = _; ring

end Blocks
