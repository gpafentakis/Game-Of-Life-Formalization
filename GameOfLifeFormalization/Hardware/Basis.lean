import GameOfLifeFormalization.Hardware.BitCert

/-!
# Tile certificates and the eater

`certify_iter` and `body_cert` turn one board walk (`BitCert.runOK`) into the facts a tile needs:
its body repeats every period and every phase stays in its box; `LGate.certTile` makes a gate from
such a body and one board certificate per input. The kit's sink is the smallest eater of an east
ship: eater 1, the 7-cell fishhook, placed where a fork's through output passes; it takes the ship
and is back unchanged within the kit's latency (`sink_run`, `sinkGate`). `notFn` is the truth table
`(a ∧ ¬b, b ∧ ¬a)` of two annihilating lanes (`KitTiles.coll2Gate`); with input 0 held `true` (a
gun-free body cannot create a ship) it gives `¬b`.
-/

lemma boundaryClearForSteps_mono {b : BoundingBox} {bv : BitVec (b.rows * b.cols)} {n k : ℕ}
    (h : boundaryClearForSteps b bv n = true) (hk : k ≤ n) :
    boundaryClearForSteps b bv k = true := by
  unfold boundaryClearForSteps at *
  rw [List.all_eq_true] at *
  intro j hj
  exact h j (List.mem_range.mpr (by have := List.mem_range.mp hj; omega))

/-- The intermediate states of a certified run are the decoded boards. -/
lemma certify_iter (g : GameState) (b : BoundingBox) (n : ℕ) (hcols : 0 < b.cols)
    (hv : 0 ≤ b.xMax - b.xMin) (hv2 : 0 ≤ b.yMax - b.yMin) (hin : ∀ p ∈ g, b.contains p = true)
    (hclear : boundaryClearForSteps b (finsetToBitVec g b) n = true) {k : ℕ} (hk : k ≤ n) :
    step^[k] g = bitvecToFinset b ((step_bitboard b.rows b.cols)^[k] (finsetToBitVec g b)) :=
  decode_iterate b g k hcols hv hv2 hin (boundaryClearForSteps_mono hclear hk) k le_rfl

/-- **A periodic tile body**: one walk of its board shows it repeats after `n` generations,
    another that each of its `n` phases lies in the boxes `cs`; so every generation does. -/
theorem body_cert (g : GameState) (b : BoundingBox) (cs : List BoundingBox) (n : ℕ)
    (h : 0 < n ∧ (0 < b.cols ∧ 0 ≤ b.xMax - b.xMin ∧ 0 ≤ b.yMax - b.yMin) ∧
      (∀ p ∈ g, b.contains p = true) ∧
      BitCert.runOK b n (finsetToBitVec g b) (finsetToBitVec g b) = true ∧
      (∀ c ∈ cs, BitCert.Inside c b ∧ c.yMin ≤ c.yMax) ∧
      BitCert.phasesOK b (BitCert.boxesMask b cs) n (finsetToBitVec g b) = true) :
    step^[n] g = g ∧ ∀ k, ∀ p ∈ step^[k] g, ∃ c ∈ cs, InBox c p := by
  obtain ⟨hn, ⟨hcols, hv, hv2⟩, hin, hrun, hs, hph⟩ := h
  have hper := (certifyBV g b n g ⟨⟨hcols, hv, hv2⟩, hin, hin, hrun⟩).2
  refine ⟨hper, fun k p hp => ?_⟩
  rw [← Nat.mod_add_div' k n, Function.iterate_add_apply, periodic_iterate g n hper,
    certify_iter g b n hcols hv hv2 hin (BitCert.runOK_spec _ n _ _ hrun).1
      (Nat.mod_lt k hn).le] at hp
  obtain ⟨c, hc, hpc⟩ := BitCert.phases_in_boxes b cs hs n _ hph _ (Nat.mod_lt k hn) p hp
  exact ⟨c, hc, (BoundingBox.contains_iff c p).mp hpc⟩

/-- The truth table of the collision: `(a ∧ ¬b, b ∧ ¬a)`. -/
def notFn : BFun 2 2 := fun x => ![x 0 && !x 1, x 1 && !x 0]

lemma fin1_vec_cases (x : Fin 1 → Bool) : x = ![false] ∨ x = ![true] := by
  have h : x = ![x 0] := by funext i; fin_cases i; rfl
  rw [h]; cases x 0 <;> simp

/-- **A certified tile**: a body repeating every period inside `tight`, and a certified board run
    for every input. -/
def LGate.certTile {n m : ℕ} (body : GameState) (inp : Fin n → Port) (out : Fin m → Port)
    (fn : BFun n m) (L : ℕ) (board : BoundingBox) (tight : List BoundingBox)
    (hb : step^[Kit.period] body = body ∧ ∀ k, ∀ p ∈ step^[k] body, ∃ c ∈ tight, InBox c p)
    (hr : ∀ x, StaysIn (signals inp x ∪ body) [board] L ∧
      step^[L] (signals inp x ∪ body) = body ∪ signals out (fn x)) : LGate n m where
  body       := body
  inp        := inp
  out        := out
  fn         := fn
  latency    := L
  period     := Kit.period
  period_pos := by norm_num
  tight      := tight
  procs      := [board]
  body_periodic := hb.1
  body_tight := hb.2
  proc x := (hr x).1
  run x := (hr x).2

/-- Eater 1 (the fishhook), on the lane of row 71. -/
tile_file eater "bits/eater.txt"

/-- The ship to eat: east, row 71, entering at column 58 (the eater sits where a fork's through
    output passes, `Primitives.turnGate`). -/
def sinkE : Port := ⟨.east, (71, 58), 0⟩
def sinkBoard : BoundingBox := tileBoard eater_box [sinkE]

theorem eater_cert : step^[Kit.period] eater = eater ∧ ∀ k, ∀ p ∈ step^[k] eater, ∃ c ∈ [eater_box], InBox c p :=
  body_cert _ sinkBoard _ Kit.period (by simp (disch := decide) only [bitcert]; decide +kernel)

theorem sink_run (x : Fin 1 → Bool) :
    StaysIn (signals ![sinkE] x ∪ eater) [sinkBoard] Kit.latency ∧
    step^[Kit.latency] (signals ![sinkE] x ∪ eater) = eater ∪ signals Fin.elim0 ((fun _ => ![]) x) := by
  rw [signals_zero]
  rcases fin1_vec_cases x with rfl | rfl <;>
    exact certifyBV _ sinkBoard Kit.latency _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- **The sink**: an eater for east-bound ships. -/
def sinkGate : LGate 1 0 :=
  .certTile eater ![sinkE] Fin.elim0 (fun _ => ![]) Kit.latency sinkBoard [eater_box] eater_cert sink_run
