import GameOfLifeFormalization.Hardware.Primitives

/-!
# Collision and crossing tiles for turned lanes

A turn puts a north lane on a column of the other parity than `Basis`/`Primitives` expect, so these
certified tiles take their north lane on an odd column: `coll2Gate` (annihilation, `(a ∧ ¬b, b ∧
¬a)`, north lane at `(16, 15)`), `cross2Gate` (crossing, `(b, a)`, at `(40, 23)`), and `forkLGate`
(the fork with its input 30 columns upstream). `pairTile` turns a certificate of two
crossing lanes into a gate.
-/

/-- **Two crossing lanes, no body**: `e` and `n` meet in `pr` within `M` periods; alone, each
    ship runs on (to output 0 or 1, as `f` says); together they give `f ![true, true]`. -/
def pairTile (e n : Port) (M : ℕ) (o : Fin 2 → Port) (f : BFun 2 2) (pr : BoundingBox)
    (hboth : StaysIn (e.ship ∪ n.ship) [pr] (4 * M) ∧
      step^[4 * M] (e.ship ∪ n.ship) = signals o (f ![true, true]))
    (h₀ : signals o (f ![false, false]) = ∅) (he' : signals o (f ![true, false]) = (e.advance M).ship)
    (hn' : signals o (f ![false, true]) = (n.advance M).ship)
    (he : (e.corridor M).Sub pr) (hn : (n.corridor M).Sub pr) : LGate 2 2 :=
  LGate.free (![e, n]) o f (4 * M) ([pr])
    (fun x => by
      rcases fin2_vec_cases x with rfl | rfl | rfl | rfl <;>
        simp only [signals_two, Matrix.cons_val_zero, Matrix.cons_val_one, if_true, if_false,
          Bool.false_eq_true, Finset.empty_union, Finset.union_empty]
      · exact StaysIn.empty
      · exact (e.ship_staysIn M).coarsen (by
          intro b hb; rw [List.mem_singleton] at hb; subst hb; exact he)
      · exact (n.ship_staysIn M).coarsen (by
          intro b hb; rw [List.mem_singleton] at hb; subst hb; exact hn)
      · exact hboth.1)
    (fun x => by
      rcases fin2_vec_cases x with rfl | rfl | rfl | rfl <;>
        simp only [h₀, he', hn', signals_two, Matrix.cons_val_zero, Matrix.cons_val_one, if_true,
          if_false, Bool.false_eq_true, Finset.empty_union, Finset.union_empty]
      exacts [dead_stays_dead ∅ _ rfl, e.ship_travels, n.ship_travels, hboth.2])

def coll2E : Port := ⟨.east, (0, 0), 0⟩
def coll2N : Port := ⟨.north, (16, 15), 2⟩
def coll2Proc : BoundingBox := ⟨-27, 21, -3, 37⟩

theorem coll2_both :
    StaysIn (coll2E.ship ∪ coll2N.ship) [coll2Proc] (4 * Kit.ships) ∧
    step^[4 * Kit.ships] (coll2E.ship ∪ coll2N.ship) = ∅ :=
  certifyBV _ coll2Proc (4 * Kit.ships) ∅
    (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- Collision with the north lane at `(16, 15)`, two generations late. -/
def coll2Gate : LGate 2 2 :=
  pairTile coll2E coll2N Kit.ships ![coll2E.advance Kit.ships, coll2N.advance Kit.ships] notFn coll2Proc (by simpa [notFn, signals_two] using coll2_both)
    (by simp [notFn, signals_two]) (by simp [notFn, signals_two]) (by simp [notFn, signals_two])
    (by decide) (by decide)

def cross2E : Port := ⟨.east, (0, 0), 0⟩
def cross2N : Port := ⟨.north, (40, 23), 2⟩
def cross2Proc : BoundingBox := ⟨-31, 51, -3, 67⟩

theorem cross2_both :
    StaysIn (cross2E.ship ∪ cross2N.ship) [cross2Proc] (4*30) ∧
    step^[4*30] (cross2E.ship ∪ cross2N.ship)
      = (cross2N.advance 30).ship ∪ (cross2E.advance 30).ship :=
  certifyBV _ cross2Proc (4*30) _
    (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- Crossing with the north lane at `(40, 23)`, two generations late. -/
def cross2Gate : LGate 2 2 :=
  pairTile cross2E cross2N 30 ![cross2N.advance 30, cross2E.advance 30] crossFn cross2Proc
    (by simpa [crossFn, signals_two, Finset.union_comm] using cross2_both)
    (by simp [crossFn, signals_two]) (by simp [crossFn, signals_two]) (by simp [crossFn, signals_two])
    (by decide) (by decide)

/-- The fork's input moved 30 columns upstream. The fork body reaches back to
    two columns after its own input, so a wire could not end there. The body
    has period 60, so the same reaction happens 60 generations later. -/
def forkLE : Port := ⟨.east, (71, -30), 0⟩
def forkLBoard : BoundingBox := tileBoard forkBody_box [forkLE, forkOutE, forkOutN]

theorem forkL_run (x : Fin 1 → Bool) :
    StaysIn (signals ![forkLE] x ∪ forkBody) [forkLBoard] 480 ∧
    step^[480] (signals ![forkLE] x ∪ forkBody) = forkBody ∪ signals ![forkOutE, forkOutN] (forkFn x) := by
  rcases fin1_vec_cases x with rfl | rfl <;>
    exact certifyBV _ forkLBoard 480 _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- Fan-out with its input 30 columns upstream of the fork tile's own. -/
def forkLGate : LGate 1 2 :=
  .certTile forkBody ![forkLE] ![forkOutE, forkOutN] forkFn 480 forkLBoard [forkTight] forkBody_cert
    forkL_run
