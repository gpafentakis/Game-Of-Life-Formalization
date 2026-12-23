import GameOfLifeFormalization.Hardware.Basis
import GameOfLifeFormalization.Hardware.Register

/-!
# The sliding-block register table

The salvos were found by a search outside this repository; the certificates below are
all that the proof uses. INC: lanes −5, −5, −7, 0, 3, −5, 12; DEC: −5, 5;
REPAIR: 2, −5, −7, 5, 5, 12, −5 (loaf ↦ block 0).

Every shape is made of seven still lifes (`Still`: block, loaf, a beehive standing and lying,
boat, pond, ship), from six tiles; a *pattern* (`parts`, ten of them) is a list of still lifes at
offsets, and a *state* is a pattern at an offset (`Raw`). A moved tile is the tile's bits placed
at the moved box (`finsetToBitVec_tr_tile`), so the certificates read shapes as directly as
tiles. The table has 15 entries: 13 certificates (a glider at stage −18 against a state at 0,
104 generations, all on one `board`), and REPAIR's second and third reactions, which are INC's
one cell up and left (`Entry.back`, `ok_back`: the glider meets the moved shape one step early,
and the result is still). With stillness of the patterns and the glider's period these are a
register's only cell-level facts.
-/

open Register LifeSet

namespace RegisterTable

/-- The south-east glider in phase 0. -/
def glider : GameState := {(0, 1), (1, 2), (2, 0), (2, 1), (2, 2)}

/-! ## Moved tiles on a board -/

lemma tr_empty (d : ℤ × ℤ) : tr ∅ d = ∅ := Finset.image_empty _

lemma translate_rows (b : BoundingBox) (d : ℤ × ℤ) : (b.translate d).rows = b.rows := by
  simp only [BoundingBox.rows, BoundingBox.translate]
  ring_nf

lemma translate_cols (b : BoundingBox) (d : ℤ × ℤ) : (b.translate d).cols = b.cols := by
  simp only [BoundingBox.cols, BoundingBox.translate]
  ring_nf

/-- A moved tile is the tile on the moved box. -/
lemma tr_tile (b : BoundingBox) (x : BitVec (b.rows * b.cols)) (d : ℤ × ℤ) :
    tr (bitvecToFinset b x) d =
      bitvecToFinset (b.translate d) (x.cast (by rw [translate_rows, translate_cols])) := by
  ext p
  simp only [mem_tr, BitCert.mem_bitvecToFinset, BitVec.toNat_cast, translate_rows, translate_cols]
  constructor
  · rintro ⟨q, ⟨r, hr, c, hc, hb, rfl⟩, rfl⟩
    exact ⟨r, hr, c, hc, hb, by ext <;> simp [BoundingBox.fromIdx, BoundingBox.translate] <;> ring⟩
  · rintro ⟨r, hr, c, hc, hb, rfl⟩
    exact ⟨_, ⟨r, hr, c, hc, hb, rfl⟩, by
      ext <;> simp [BoundingBox.fromIdx, BoundingBox.translate] <;> ring⟩

/-- **A moved tile on a board**: the tile's bits placed at its moved box. -/
@[bitcert] lemma finsetToBitVec_tr_tile (b' b : BoundingBox) (x : BitVec (b'.rows * b'.cols))
    (d : ℤ × ℤ) (h : BitCert.Inside (b'.translate d) b)
    (hv : b'.xMin ≤ b'.xMax ∧ b'.yMin ≤ b'.yMax) :
    finsetToBitVec (tr (bitvecToFinset b' x) d) b =
      BitVec.ofNat _ (BitCert.place (b'.translate d) b x.toNat) := by
  rw [tr_tile, BitCert.finsetToBitVec_tile _ _ _ h (by simp only [BoundingBox.translate]; omega),
    BitVec.toNat_cast]

/-- A moved tile lies in every box that contains its moved box. -/
@[bitcert] lemma tr_tile_in (b' b : BoundingBox) (x : BitVec (b'.rows * b'.cols)) (d : ℤ × ℤ)
    (h : BitCert.Inside (b'.translate d) b) :
    (∀ p ∈ tr (bitvecToFinset b' x) d, b.contains p = true) ↔ True := by
  rw [tr_tile]
  exact iff_true_intro (BitCert.tile_in _ _ _ h)

/-! ## The still lifes -/

namespace SL

/-- The block (4 cells), RLE `oo$oo!`: the register's counter. -/
tile_file block "bits/registerShapes.txt"

/-- The loaf (7 cells), RLE `bbo$bobo$obbo$boo!`, where a broken register leaves it. -/
tile_file loaf "bits/registerShapes.txt"

/-- A standing beehive (6 cells), RLE `bo$obo$obo$bo!`. -/
tile_file hive "bits/registerShapes.txt"

/-- The boat (5 cells), RLE `bo$obo$boo!`. -/
tile_file boat "bits/registerShapes.txt"

/-- The pond (8 cells), RLE `boo$obbo$obbo$boo!`. -/
tile_file pond "bits/registerShapes.txt"

/-- The ship (6 cells), RLE `boo$obo$oo!`. -/
tile_file ship "bits/registerShapes.txt"

end SL

/-- The still lifes the shapes are made of: `hiveT` is the beehive on its side (rows and columns
    swapped). -/
inductive Still | block | loaf | hive | hiveT | boat | pond | ship

/-- The cells of a still life. -/
def Still.cells : Still → GameState
  | .block => SL.block | .loaf => SL.loaf | .hive => SL.hive | .hiveT => SL.hive.image Prod.swap
  | .boat => SL.boat | .pond => SL.pond | .ship => SL.ship

/-- The box of a still life. -/
def Still.box : Still → BoundingBox
  | .block => SL.block_box | .loaf => SL.loaf_box | .hive => SL.hive_box
  | .hiveT => ⟨SL.hive_box.yMin, SL.hive_box.yMax, SL.hive_box.xMin, SL.hive_box.xMax⟩
  | .boat => SL.boat_box | .pond => SL.pond_box | .ship => SL.ship_box

/-! ## Patterns and states -/

/-- The ten patterns, as still lifes at offsets: the block, the loaf, and the shapes INC and
    REPAIR pass through. -/
def parts : Fin 10 → List (Still × ℤ × ℤ) := ![
  [(.block, 0, 0)],
  [(.loaf, 0, 0)],
  [(.hive, -6, -6), (.hiveT, -1, -11), (.hiveT, -1, -2), (.hive, 3, -6)],
  [(.hiveT, -1, -2), (.hive, 3, -6)],
  [(.hive, -8, -2), (.hiveT, -4, -8), (.hiveT, -3, 2)],
  [(.hive, -8, -6), (.block, -6, 5), (.boat, -4, -9), (.block, 3, 3)],
  [(.block, -6, 5), (.block, 3, 3)],
  [(.pond, -7, -2), (.block, -1, -2), (.hive, 2, -7)],
  [(.ship, -6, -1), (.block, -1, -2), (.hive, 2, -7)],
  [(.hiveT, 1, -2)]]

/-- The cells of pattern `i`. -/
def pat (i : Fin 10) : GameState := ((parts i).map fun c => tr c.1.cells c.2).foldr (· ∪ ·) ∅

/-- A board for pattern `i`: its parts' boxes, with a margin of two cells. -/
def patBoard (i : Fin 10) : BoundingBox :=
  expandBBox (((parts i).map fun c => c.1.box.translate c.2).foldr BoundingBox.union
    ((parts i).headD (.block, 0, 0)).1.box) 2

/-- A register state: a pattern, moved by an offset. -/
abbrev Raw := Fin 10 × ℤ × ℤ

/-- The cells of a state. -/
def cellsR (s : Raw) : GameState := tr (pat s.1) s.2

/-- The state one cell up and left. -/
def back (s : Raw) : Raw := (s.1, s.2 + (-1, -1))

-- Patterns and states unfold to moved tiles on the board.
attribute [local bitcert] cellsR pat parts Still.cells SL.block SL.loaf SL.hive SL.boat
  SL.pond SL.ship tr_union tr_tr tr_empty bpos Matrix.cons_val List.map_cons List.map_nil
  List.foldr_cons List.foldr_nil Prod.mk_add_mk Finset.union_empty

/-- **The patterns are still**, one generation on their boards. -/
theorem still_pat (i : Fin 10) : step (pat i) = pat i :=
  (certifyBV (pat i) (patBoard i) 1 (pat i)
    (by fin_cases i <;> simp (disch := decide) only [bitcert] <;> decide +kernel)).2

theorem still_raw (s : Raw) : step (cellsR s) = cellsR s := still_tr (still_pat s.1) s.2

/-! ## The entries -/

/-- An entry `(s, L, s', k)`: a glider on lane `L` turns state `s` at position 0 into state `s'`
    at position `k`. -/
abbrev Entry := Raw × ℤ × Raw × ℤ

/-- The same reaction one cell up and left. -/
def Entry.back (e : Entry) : Entry :=
  (RegisterTable.back e.1, e.2.1, RegisterTable.back e.2.2.1, e.2.2.2)

/-- INC's second reaction (the block one cell up and two left becomes four beehives). -/
def inc₂ : Entry := ((0, -1, -2), -5, (2, 0, 0), 0)

/-- INC's third reaction. -/
def inc₃ : Entry := ((2, 0, 0), -7, (3, 0, 0), 0)

/-- The certified entries. -/
def certified : List Entry :=
  [((0, 0, 0), -5, (0, -1, -2), 0), ((1, 0, 0), 2, (0, -2, -3), 0), inc₂,
   ((0, -1, -2), 5, (0, 0, 0), -1), inc₃, ((3, 0, 0), 0, (4, 0, 0), 0),
   ((4, 0, 0), 3, (5, 0, 0), 0),
   ((5, 0, 0), -5, (6, 0, 0), 0), ((6, 0, 0), 12, (0, 0, 0), 1), ((3, -1, -1), 5, (7, 0, 0), 0),
   ((7, 0, 0), 5, (8, 0, 0), 0), ((8, 0, 0), 12, (9, 0, 0), 0), ((9, 0, 0), -5, (0, 0, 0), 0)]

/-- The table: the certified entries and REPAIR's second and third reactions, which are INC's
    one cell up and left. -/
def entries : List Entry := certified ++ [inc₂.back, inc₃.back]

/-- The states: the sources of the entries (every result is one). -/
def State : Type := {s : Raw // s ∈ entries.map Prod.fst}

instance : DecidableEq State := inferInstanceAs (DecidableEq {s : Raw // s ∈ entries.map Prod.fst})

/-- The table: (state, lane) ↦ (state, shift). -/
def react (s : State) (L : ℤ) : Option (State × ℤ) :=
  match entries.find? fun e => e.1 = s.1 ∧ e.2.1 = L with
  | some e => if h : e.2.2.1 ∈ entries.map Prod.fst then some (⟨e.2.2.1, h⟩, e.2.2.2) else none
  | none => none

def start : ℤ := -18
def lo : ℤ := -47
def rlo : ℤ := -20
def llo : ℤ := -35
def lhi : ℤ := 30

/-- The board of every certificate: the cells of every run, with a clear ring. It, and its copy
one cell up and left, keep the table's bounds (`board_fits`). -/
def board : BoundingBox := ⟨-19, 8, -26, 9⟩

lemma board_fits (d : ℤ) (hd : d = 0 ∨ d = -1) :
    lo ≤ board.xMin + board.yMin + 2 * d ∧ rlo ≤ board.xMin + d ∧ llo ≤ board.yMin - board.xMax ∧
      board.yMax - board.xMin ≤ lhi := by
  simp only [board, lo, rlo, llo, lhi]
  omega

/-- The certificate of an entry: a glider at stage `start` against state `s` stays on the board
for 104 generations and leaves state `s'` at position `k`. -/
def Run : Entry → Prop
  | (s, L, s', k) => StaysIn (cellsR s ∪ tr glider (gpos L start)) [board] 104 ∧
    step^[104] (cellsR s ∪ tr glider (gpos L start)) = tr (cellsR s') (bpos k)

/-- **The certificates.** -/
theorem certified_run : ∀ e ∈ certified, Run e := by
  simp only [certified, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
    exact certifyBV _ _ 104 _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- What an entry gives the register: the run ends at the new state, every cell keeps the table's
bounds, and the shift is at least -1. -/
def Ok : Entry → Prop
  | (s, L, s', k) => step^[104] (cellsR s ∪ tr glider (gpos L start)) = tr (cellsR s') (bpos k) ∧
    (∀ j ≤ 104, ∀ p ∈ step^[j] (cellsR s ∪ tr glider (gpos L start)),
      lo ≤ dg p ∧ rlo ≤ p.1 ∧ llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi) ∧ -1 ≤ k

lemma ok_of {e : Entry} (hk : -1 ≤ e.2.2.2) (h : Run e) : Ok e := by
  obtain ⟨s, L, s', k⟩ := e
  refine ⟨h.2, fun j hj p hp => ?_, hk⟩
  obtain ⟨b', hb', h₁, h₂, h₃, h₄⟩ := h.1 j hj p hp
  rw [List.mem_singleton] at hb'
  subst hb'
  have := board_fits 0 (by omega)
  unfold dg
  omega

def gliderBox : BoundingBox := ⟨-2, 7, -2, 7⟩

theorem glider_run : step^[4] glider = tr glider (1, 1) :=
  (certifyBV glider gliderBox 4 _
    (by simp (disch := decide) only [bitcert]; decide +kernel)).2

/-- A property of every glider phase, read off its board. -/
lemma glider_all (P : ℤ × ℤ → Prop) (h : ∀ j < 4, ∀ p ∈ bitvecToFinset gliderBox
    ((step_bitboard gliderBox.rows gliderBox.cols)^[j] (finsetToBitVec glider gliderBox)), P p) :
    ∀ j < 4, ∀ p ∈ step^[j] glider, P p := by
  intro j hj p hp
  rw [certify_iter glider gliderBox 4 (by decide) (by decide) (by decide) (by decide +kernel)
    (BitCert.clear_of_phases _ 4 _ (by simp only [bitcert]; decide +kernel)) hj.le] at hp
  exact h j hj p hp

theorem glider_in : ∀ j < 4, ∀ p ∈ step^[j] glider, 0 ≤ dg p ∧ dg p ≤ 5 :=
  glider_all _ (by decide +kernel)

/-- **A reaction one cell up and left.** The glider meets the moved state one step early: for
    four generations it flies and the state sits (they are far apart), so the moved run is the
    original one four generations on, moved, and the result, being still, is the moved result. Its
    cells keep the bounds if the moved board does. -/
lemma ok_back {s s' : Raw} {L k : ℤ} (hk : -1 ≤ k)
    (hsep : ∀ p ∈ cellsR s, 2 * start + L + 11 ≤ dg p)
    (h : Run (s, L, s', k)) : Ok (Entry.back (s, L, s', k)) := by
  have hb := board_fits (-1) (by omega)
  set A := cellsR s ∪ tr glider (gpos L start) with hA
  have h4 : step^[4] A = cellsR s ∪ tr glider (gpos L (start + 1)) := by
    apply Finset.coe_injective
    rw [hA, ← stepSet_iterate_coe, Finset.coe_union, stepSet_iterate_union_farAt 4 (fun j _ => ?_),
      stepSet_iterate_coe, stepSet_iterate_coe, Function.iterate_fixed (still_raw s), iterate_tr,
      glider_run, tr_tr, Finset.coe_union]
    · congr 3
      ext <;> simp only [gpos, Prod.snd_add, Prod.fst_add] <;> ring
    · rw [stepSet_iterate_coe, stepSet_iterate_coe, Function.iterate_fixed (still_raw s),
        iterate_tr]
      refine farSets_of_dg fun p hp q hq => ?_
      obtain ⟨q₀, hq₀, rfl⟩ := mem_tr.mp hq
      have := glider_in j (by omega) q₀ hq₀
      have := hsep p hp
      simp only [dg, gpos, Prod.fst_add, Prod.snd_add] at *
      omega
  have hrun : ∀ j, step^[j] (cellsR (back s) ∪ tr glider (gpos L start)) =
      tr (step^[j + 4] A) (-1, -1) := by
    intro j
    rw [Function.iterate_add_apply, h4, ← iterate_tr, tr_union, tr_tr, cellsR, cellsR, back, tr_tr]
    congr 3
    ext <;> simp only [gpos, Prod.snd_add, Prod.fst_add] <;> ring
  have hend : ∀ j, 104 ≤ j → step^[j] A = step^[104] A := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, Function.iterate_add_apply, h.2,
      Function.iterate_fixed (still_tr (still_raw s') _)]
  refine ⟨?_, fun j hj p hp => ?_, hk⟩
  · rw [hrun, hend _ (by omega), h.2, cellsR, cellsR, back, tr_tr, tr_tr, tr_tr]
    congr 1
    ext <;> simp only [bpos, Prod.snd_add, Prod.fst_add] <;> ring
  · rw [hrun] at hp
    obtain ⟨q, hq, rfl⟩ := mem_tr.mp hp
    have hq' : q ∈ step^[min (j + 4) 104] A := by
      rcases le_total (j + 4) 104 with h' | h'
      · rwa [min_eq_left h']
      · rwa [min_eq_right h', ← hend _ h']
    obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h.1 _ (min_le_right _ _) q hq'
    rw [List.mem_singleton] at hc
    subst hc
    simp only [dg, Prod.fst_add, Prod.snd_add]
    omega

theorem entries_ok : ∀ e ∈ entries, Ok e := by
  simp only [entries, List.forall_mem_append, List.forall_mem_cons]
  refine ⟨fun e he => ok_of ?_ (certified_run e he), ?_, ?_, by simp⟩
  · revert e he
    decide
  · exact ok_back (by decide) (by decide +kernel) (certified_run inc₂ (by simp [certified]))
  · exact ok_back (by decide) (by decide +kernel) (certified_run inc₃ (by simp [certified]))

theorem react_ok {s s' : State} {L k : ℤ} (h : react s L = some (s', k)) :
    Ok (s.1, L, s'.1, k) := by
  unfold react at h
  split at h
  · rename_i e he
    split_ifs at h with hm
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h' := List.find?_some he
    simp only [decide_eq_true_eq] at h'
    obtain ⟨hs, rfl⟩ := h'
    obtain ⟨s₀, L₀, s₁, k₁⟩ := e
    have := entries_ok _ (List.mem_of_find?_eq_some he)
    simp only at hs
    exact hs ▸ this
  · simp at h

/-- What holds for the source of every entry holds for every state. -/
lemma all_states (P : Raw → Prop) (h : ∀ e ∈ entries, P e.1) (s : State) : P s.1 := by
  obtain ⟨e, he, hs⟩ := List.mem_map.mp s.2
  exact hs ▸ h e he

theorem start_far : ∀ e ∈ entries, ∀ p ∈ cellsR e.1, 2 * start + 12 + 5 + 6 ≤ dg p := by
  decide +kernel

theorem cells_lanes : ∀ e ∈ entries, ∀ p ∈ cellsR e.1, llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi := by
  decide +kernel

/-- **The register table.** -/
def table : Table where
  Shape := State
  glider := glider
  gW := 5
  glider_run := glider_run
  glider_in := glider_in
  glider_rows := glider_all _ (by decide +kernel)
  glider_lanes := glider_all _ (by decide +kernel)
  cells s := cellsR s.1
  still s := still_raw s.1
  react := react
  start := start
  q := 26
  q_pos := by norm_num
  lo := lo
  rlo := rlo
  llo := llo
  lhi := lhi
  Lmax := 12
  K := 1
  gap := 43
  cert _ _ _ _ h := (react_ok h).1
  cert_in _ _ _ _ h j hj p hp := ((react_ok h).2.1 j hj p hp).1
  cert_rows _ _ _ _ h j hj p hp := ((react_ok h).2.1 j hj p hp).2.1
  cert_lanes _ _ _ _ h j hj p hp := ((react_ok h).2.1 j hj p hp).2.2
  shift_ge _ _ _ _ h := (react_ok h).2.2
  cells_lanes := all_states (fun r => ∀ p ∈ cellsR r, llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi) cells_lanes
  start_far := all_states
    (fun r => ∀ p ∈ cellsR r, 2 * start + ((12 : ℕ) : ℤ) + ((5 : ℕ) : ℤ) + 6 ≤ dg p) start_far
  gap_glider := by norm_num
  gap_react := by norm_num [start, lo]
  gap_shift := by norm_num

end RegisterTable
