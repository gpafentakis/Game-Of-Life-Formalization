import GameOfLifeFormalization.Hardware.Circuit

/-!
# More combinators for composable gates

`Port.later` (a ship `k` generations later, lag below 4); `LGate.delay g k` (the gate started `k`
generations into its run, to tune tile positions to the cell), valid under `DelaySpec` (the input
corridors stay clear of the bodies); `LGate.phantom` (a lane that is always `false`).
-/

namespace LGate

variable {n m : ℕ}

/-- Separation facts that let a gate be started `k` generations later. `Mk`
    periods cover the first `k` generations of every ship. -/
structure DelaySpec (g : LGate n m) (k : ℕ) where
  Mk       : ℕ
  hMk      : k ≤ 4 * Mk := by norm_num
  in_body  : ∀ i, BoxesSep [(g.inp i).corridor Mk] g.tight := by decide
  in_pair  : ∀ i j, i ≠ j → BoxSep ((g.inp i).corridor Mk) ((g.inp j).corridor Mk) := by
    exact fun i j h => absurd (Subsingleton.elim i j) h
  out_body : ∀ j, BoxesSep [(g.out j).corridor Mk] g.tight := by decide
  out_pair : ∀ i j, i ≠ j → BoxSep ((g.out i).corridor Mk) ((g.out j).corridor Mk) := by
    exact fun i j h => absurd (Subsingleton.elim i j) h

/-- A one-lane gate delayed by `k ≤ 4 Mk`: its two corridors clear of its body are all. -/
def DelaySpec.one {g : LGate 1 1} {k : ℕ} (Mk : ℕ) (hMk : k ≤ 4 * Mk)
    (hi : BoxesSep [(g.inp 0).corridor Mk] g.tight) (ho : BoxesSep [(g.out 0).corridor Mk] g.tight) :
    DelaySpec g k :=
  { Mk, hMk, in_body := fun i => Subsingleton.elim 0 i ▸ hi, out_body := fun j => Subsingleton.elim 0 j ▸ ho }

/-- The output corridors covering the extra `k` generations. -/
def DelaySpec.outs {g : LGate n m} {k : ℕ} (spec : DelaySpec g k) : List BoundingBox :=
  List.ofFn fun j => (g.out j).corridor spec.Mk

/-- The first `k` generations of ships plus body split into the two parts. -/
lemma delay_split (g : LGate n m) {k : ℕ} (spec : DelaySpec g k) {n' : ℕ} (ps : Fin n' → Port)
    (hin : ∀ i, BoxesSep [(ps i).corridor spec.Mk] g.tight)
    (hpair : ∀ i j, i ≠ j → BoxSep ((ps i).corridor spec.Mk) ((ps j).corridor spec.Mk))
    (B : GameState) (hB : ∀ t, ∀ p ∈ step^[t] B, ∃ b ∈ g.tight, InBox b p) (x : Fin n' → Bool) :
    step^[k] (signals ps x ∪ B) = signals (fun i => (ps i).later k) x ∪ step^[k] B := by
  obtain ⟨hS, hE⟩ := signals_evolve ps spec.Mk hpair x
  have hBs : StaysIn B g.tight (4 * spec.Mk) := fun t _ p hp => hB t p hp
  rw [StaysIn.split hS hBs (BoxesSep.ofFn hin) k spec.hMk, hE k spec.hMk]

/-- The gate started `k` generations later: same truth table and latency. -/
def delay (g : LGate n m) (k : ℕ) (spec : DelaySpec g k) : LGate n m where
  body       := step^[k] g.body
  inp i      := (g.inp i).later k
  out j      := (g.out j).later k
  __         := g
  procs      := g.procs ++ (g.tight ++ spec.outs)
  body_periodic := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, g.body_periodic]
  body_tight t p hp := by rw [← Function.iterate_add_apply] at hp; exact g.body_tight _ p hp
  proc x := by
    have h0 := delay_split g spec g.inp spec.in_body spec.in_pair g.body g.body_tight x
    rw [← h0]
    -- the original run, then the idle body and the travelling outputs
    have hP := g.proc x
    have hrun := g.run x
    obtain ⟨hS, _⟩ := signals_evolve g.out spec.Mk spec.out_pair (g.fn x)
    have hBs : StaysIn g.body g.tight (4 * spec.Mk) := g.body_staysIn _
    have hsep : BoxesSep g.tight spec.outs :=
      BoxesSep.ofFn_right fun j a ha b hb => (spec.out_body j b hb a ha).symm
    have hAfter : StaysIn (step^[g.latency] (signals g.inp x ∪ g.body))
        (g.procs ++ (g.tight ++ spec.outs)) (4 * spec.Mk) := by
      rw [hrun]
      exact (StaysIn.union hBs hS hsep).mono fun b hb => List.mem_append_right _ hb
    have hAll : StaysIn (signals g.inp x ∪ g.body) (g.procs ++ (g.tight ++ spec.outs))
        (g.latency + 4 * spec.Mk) :=
      (hP.mono fun b hb => List.mem_append_left _ hb).append hAfter
    exact StaysIn.shift (StaysIn.mono_time hAll (by have := spec.hMk; omega))
  run x := by
    have h0 := delay_split g spec g.inp spec.in_body spec.in_pair g.body g.body_tight x
    rw [← h0, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, g.run x,
      Finset.union_comm, delay_split g spec g.out spec.out_body spec.out_pair g.body
        g.body_tight (g.fn x), Finset.union_comm]

/-- No input, one output port that is always `false`, latency `L`. -/
def phantom (p : Port) (L : ℕ) : LGate 0 1 :=
  free Fin.elim0 (![p]) (fun _ => ![false]) L ([])
    (fun x => by
      have : signals (Fin.elim0 : Fin 0 → Port) x = ∅ := by simp [signals]
      rw [this, Finset.union_empty]
      exact StaysIn.empty)
    (fun x => by
      have : signals (Fin.elim0 : Fin 0 → Port) x = ∅ := by simp [signals]
      rw [this, Finset.union_empty, dead_stays_dead ∅ _ rfl, signals_one]
      simp)

end LGate
