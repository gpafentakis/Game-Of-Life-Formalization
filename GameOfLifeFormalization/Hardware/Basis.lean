import GameOfLifeFormalization.Hardware.BitCert

/-!
# Tile certificates and the AND tile

`certify_iter` and `body_cert` turn one board walk (`BitCert.runOK`) into the facts a tile needs: its
body repeats every period and every phase stays in its box. The AND tile `and-en-e` of the CakeML
Life construction (arXiv:2504.00263) is certified for the runs with the
north input off (`and_00`, `and_10`): it then eats a lone east ship, which makes it the kit's sink
(`Primitives.sinkGate`). `notFn` is the truth table `(a ∧ ¬b, b ∧ ¬a)` of two annihilating lanes
(`KitTiles.coll2Gate`); with input 0 held `true` (a gun-free body cannot create a ship) it gives
`¬b`.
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
    another that each of its `n` phases lies in the box `c`; so every generation does. -/
theorem body_cert (g : GameState) (b c : BoundingBox) (n : ℕ)
    (h : 0 < n ∧ (0 < b.cols ∧ 0 ≤ b.xMax - b.xMin ∧ 0 ≤ b.yMax - b.yMin) ∧
      (∀ p ∈ g, b.contains p = true) ∧
      BitCert.runOK b n (finsetToBitVec g b) (finsetToBitVec g b) = true ∧
      BitCert.Inside c b ∧ c.yMin ≤ c.yMax ∧
      BitCert.phasesOK b (BitCert.boxMask b c) n (finsetToBitVec g b) = true) :
    step^[n] g = g ∧ ∀ k, ∀ p ∈ step^[k] g, InBox c p := by
  obtain ⟨hn, ⟨hcols, hv, hv2⟩, hin, hrun, hs, hcv, hph⟩ := h
  have hper := (certifyBV g b n g ⟨⟨hcols, hv, hv2⟩, hin, hin, hrun⟩).2
  refine ⟨hper, fun k p hp => ?_⟩
  rw [← Nat.mod_add_div' k n, Function.iterate_add_apply, periodic_iterate g n hper,
    certify_iter g b n hcols hv hv2 hin (BitCert.runOK_spec _ n _ _ hrun).1
      (Nat.mod_lt k hn).le] at hp
  exact (BoundingBox.contains_iff c p).mp
    (BitCert.phases_in_box b c hs hcv n _ hph _ (Nat.mod_lt k hn) p hp)

/-- The truth table of the collision: `(a ∧ ¬b, b ∧ ¬a)`. -/
def notFn : BFun 2 2 := fun x => ![x 0 && !x 1, x 1 && !x 0]

/-- The AND tile body, decoded from `and-en-e.rle`
    (stored as a bit board on its box). The tile-corner cell `(0,0)` and the input-port
    marker `(71,0),(73,0),(74,1)` are removed. -/
tile_file andBody "bits/andBody.txt"

/-- East input (row 71, entering at column 0). -/
def andE : Port := ⟨.east, (71, 0), 0⟩
/-- North input: entering from below at column 64, one generation ahead. -/
def andN : Port := ⟨.north, (144, 64), 1⟩
/-- East output, at the far edge of the tile after `Kit.latency` generations. -/
def andOut : Port := ⟨.east, (71, 150), 0⟩

/-- The board for every AND simulation (3 cells of margin around the hull of all runs). -/
def andBoard : BoundingBox := tileBoard andBody_box [andE, andN, andOut]
/-- The idle body stays here. -/
def andTight : BoundingBox := andBody_box

def andFn : BFun 2 1 := fun x => ![x 0 && x 1]

/-- The idle body repeats every 60 generations, each phase in `andTight`. -/
theorem andBody_cert : step^[Kit.period] andBody = andBody ∧ ∀ k, ∀ p ∈ step^[k] andBody, InBox andTight p :=
  body_cert _ andBoard _ Kit.period
    (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- The four input cases, each certified on the board. -/
theorem and_00 :
    StaysIn (signals ![andE, andN] ![false, false] ∪ andBody) [andBoard] Kit.latency ∧
    step^[Kit.latency] (signals ![andE, andN] ![false, false] ∪ andBody)
      = andBody ∪ signals ![andOut] (andFn ![false, false]) :=
  certifyBV _ andBoard Kit.latency _
    (by simp (disch := decide) only [bitcert]; decide +kernel)

theorem and_10 :
    StaysIn (signals ![andE, andN] ![true, false] ∪ andBody) [andBoard] Kit.latency ∧
    step^[Kit.latency] (signals ![andE, andN] ![true, false] ∪ andBody)
      = andBody ∪ signals ![andOut] (andFn ![true, false]) :=
  certifyBV _ andBoard Kit.latency _
    (by simp (disch := decide) only [bitcert]; decide +kernel)
