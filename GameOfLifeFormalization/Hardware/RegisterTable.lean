import GameOfLifeFormalization.Hardware.Basis
import GameOfLifeFormalization.Hardware.Register

/-!
# The sliding-block register table

The salvos were found by a search outside this repository; the certificates below are
all that the proof uses. INC: lanes −5, −5, −7, 0, 3, −5, 12; DEC: −5, 5;
REPAIR: 2, −5, −7, 5, 5, 12, −5 (loaf ↦ block 0). The 14 shapes (0 block, 1 loaf) and 15 entries,
each one certificate (a glider at stage −18 against a shape at 0, 104 generations), plus stillness
and the glider's period, are a register's only cell-level facts.
-/

open Register

namespace RegisterTable

/-- The south-east glider in phase 0. -/
def glider : GameState := {(0, 1), (1, 2), (2, 0), (2, 1), (2, 2)}

/-- Shape 0 (4 cells), RLE `oo$oo!`. -/
tile_file shape0 "bits/registerShapes.txt"

/-- Shape 1 (7 cells), RLE `bbo$bobo$obbo$boo!`. -/
tile_file shape1 "bits/registerShapes.txt"

/-- Shape 2 (4 cells), RLE `oo$oo!`. -/
tile_file shape2 "bits/registerShapes.txt"

/-- Shape 3 (24 cells), RLE `bbbbbbo$bbbbbobo$bbbbbobo$bbbbbbo$$boobbbbbbboo$obbobbbbbobbo$boobbbbbbboo$$bbbbbbo$bbbbbobo$bbbbbobo$bbbbbbo!`. -/
tile_file shape3 "bits/registerShapes.txt"

/-- Shape 4 (12 cells), RLE `bbbbboo$bbbbobbo$bbbbboo$$bo$obo$obo$bo!`. -/
tile_file shape4 "bits/registerShapes.txt"

/-- Shape 5 (18 cells), RLE `bbbbbbbo$bbbbbbobo$bbbbbbobo$bbbbbbbo$boo$obbobbbbbbboo$boobbbbbbbobbo$bbbbbbbbbbboo!`. -/
tile_file shape5 "bits/registerShapes.txt"

/-- Shape 6 (19 cells), RLE `bbbbo$bbbobo$bbbobobbbbbbbboo$bbbbobbbbbbbbboo$bo$obo$boo$$$$$bbbbbbbbbbbboo$bbbbbbbbbbbboo!`. -/
tile_file shape6 "bits/registerShapes.txt"

/-- Shape 7 (8 cells), RLE `bboo$bboo$$$$$$$$oo$oo!`. -/
tile_file shape7 "bits/registerShapes.txt"

/-- Shape 8 (4 cells), RLE `oo$oo!`. -/
tile_file shape8 "bits/registerShapes.txt"

/-- Shape 9 (24 cells), RLE `bbbbbbo$bbbbbobo$bbbbbobo$bbbbbbo$$boobbbbbbboo$obbobbbbbobbo$boobbbbbbboo$$bbbbbbo$bbbbbobo$bbbbbobo$bbbbbbo!`. -/
tile_file shape9 "bits/registerShapes.txt"

/-- Shape 10 (12 cells), RLE `bbbbboo$bbbbobbo$bbbbboo$$bo$obo$obo$bo!`. -/
tile_file shape10 "bits/registerShapes.txt"

/-- Shape 11 (18 cells), RLE `bbbbbboo$bbbbbobbo$bbbbbobbo$bbbbbboo$$$bbbbboo$bbbbboo$$bo$obo$obo$bo!`. -/
tile_file shape11 "bits/registerShapes.txt"

/-- Shape 12 (16 cells), RLE `bbbbbbboo$bbbbbbobo$bbbbbboo$$$bbbbboo$bbbbboo$$bo$obo$obo$bo!`. -/
tile_file shape12 "bits/registerShapes.txt"

/-- Shape 13 (6 cells), RLE `boo$obbo$boo!`. -/
tile_file shape13 "bits/registerShapes.txt"

/-- The shapes, at position 0. -/
def cells : Fin 14 → GameState := ![shape0, shape1, shape2, shape3, shape4, shape5, shape6,
  shape7, shape8, shape9, shape10, shape11, shape12, shape13]

/-- The entries `(s, L, s', k, b)`: a glider on lane `L` turns shape `s` at position 0 into
shape `s'` at position `k`, inside the certificate board `b`. -/
def entries : List (Fin 14 × ℤ × Fin 14 × ℤ × BoundingBox) :=
  [(0, -5, 2, 0, ⟨-20, 6, -25, 3⟩), (1, 2, 8, 0, ⟨-20, 1, -18, 1⟩),
   (2, -5, 3, 0, ⟨-20, 9, -25, 4⟩), (2, 5, 0, -1, ⟨-20, 2, -15, 4⟩),
   (3, -7, 4, 0, ⟨-20, 8, -27, 3⟩), (4, 0, 5, 0, ⟨-20, 8, -20, 8⟩),
   (5, 3, 6, 0, ⟨-20, 6, -17, 10⟩), (6, -5, 7, 0, ⟨-20, 6, -25, 8⟩),
   (7, 12, 0, 1, ⟨-20, 6, -8, 8⟩), (8, -5, 9, 0, ⟨-20, 8, -25, 3⟩),
   (9, -7, 10, 0, ⟨-20, 7, -27, 2⟩), (10, 5, 11, 0, ⟨-20, 7, -15, 3⟩),
   (11, 5, 12, 0, ⟨-20, 7, -15, 3⟩), (12, 12, 13, 0, ⟨-20, 9, -9, 10⟩),
   (13, -5, 0, 0, ⟨-20, 7, -25, 4⟩)]

/-- The table: (shape, lane) ↦ (shape, shift). -/
def react (s : Fin 14) (L : ℤ) : Option (Fin 14 × ℤ) :=
  (entries.find? fun e => e.1 = s ∧ e.2.1 = L).map fun e => (e.2.2.1, e.2.2.2.1)

def start : ℤ := -18
def lo : ℤ := -47
def rlo : ℤ := -20
def llo : ℤ := -35
def lhi : ℤ := 30

/-- What the certificate of an entry gives: the run ends at the new shape, every cell keeps
the table's bounds, and the shift is at least -1. -/
def Ok : Fin 14 × ℤ × Fin 14 × ℤ × BoundingBox → Prop
  | (s, L, s', k, _) => step^[104] (cells s ∪ tr glider (gpos L start)) = tr (cells s') (bpos k) ∧
    (∀ j ≤ 104, ∀ p ∈ step^[j] (cells s ∪ tr glider (gpos L start)),
      lo ≤ dg p ∧ rlo ≤ p.1 ∧ llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi) ∧ -1 ≤ k

lemma ok_of {s s' : Fin 14} {L k : ℤ} {b : BoundingBox} (hk : -1 ≤ k)
    (hb : lo ≤ b.xMin + b.yMin ∧ rlo ≤ b.xMin ∧ llo ≤ b.yMin - b.xMax ∧ b.yMax - b.xMin ≤ lhi)
    (h : StaysIn (cells s ∪ tr glider (gpos L start)) [b] 104 ∧
      step^[104] (cells s ∪ tr glider (gpos L start)) = tr (cells s') (bpos k)) :
    Ok (s, L, s', k, b) := by
  refine ⟨h.2, fun j hj p hp => ?_, hk⟩
  obtain ⟨b', hb', h₁, h₂, h₃, h₄⟩ := h.1 j hj p hp
  rw [List.mem_singleton] at hb'; subst hb'; unfold dg; omega

theorem entries_ok : ∀ e ∈ entries, Ok e := by
  simp only [entries, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
    apply ok_of (by decide) (by decide) <;>
    exact certifyBV _ _ 104 _
      (by simp (disch := decide) only [cells, Matrix.cons_val, bitcert]; decide +kernel)

theorem react_ok {s s' : Fin 14} {L k : ℤ} (h : react s L = some (s', k)) :
    Ok (s, L, s', k, ⟨0, 0, 0, 0⟩) := by
  simp only [react, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨s₀, L₀, s₁, k₁, b⟩, he, rfl, rfl⟩ := h
  have h := List.find?_some he
  simp only [decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact entries_ok (s₀, L₀, s₁, k₁, b) (List.mem_of_find?_eq_some he)

/-- A tile is a still life if one step of its board, padded by 2, gives it back. -/
lemma tile_still (b : BoundingBox) (x : BitVec (b.rows * b.cols))
    (hv : b.xMin ≤ b.xMax ∧ b.yMin ≤ b.yMax)
    (h : BitCert.runOK (expandBBox b 2) 1 (BitVec.ofNat _ (BitCert.place b (expandBBox b 2) x.toNat))
      (BitVec.ofNat _ (BitCert.place b (expandBBox b 2) x.toNat)) = true) :
    step (bitvecToFinset b x) = bitvecToFinset b x := by
  have hi : BitCert.Inside b (expandBBox b 2) := by simp only [BitCert.Inside, expandBBox]; omega
  refine (certifyBV _ _ 1 _ ⟨⟨?_, ?_, ?_⟩, BitCert.tile_in _ _ _ hi, BitCert.tile_in _ _ _ hi, ?_⟩).2
  · simp only [BoundingBox.cols, expandBBox]; omega
  all_goals first | (simp only [expandBBox]; omega) | rwa [BitCert.finsetToBitVec_tile _ _ _ hi hv]

theorem still_all (s : Fin 14) : step (cells s) = cells s := by
  fin_cases s <;> exact tile_still _ _ (by decide) (by decide +kernel)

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

theorem start_far : ∀ s, ∀ p ∈ cells s, 2 * start + 12 + 5 + 6 ≤ dg p := by decide +kernel

theorem cells_lanes : ∀ s, ∀ p ∈ cells s, llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi := by decide +kernel

/-- **The register table.** -/
def table : Table where
  Shape := Fin 14
  glider := glider
  gW := 5
  glider_run := glider_run
  glider_in := glider_all _ (by decide +kernel)
  glider_rows := glider_all _ (by decide +kernel)
  glider_lanes := glider_all _ (by decide +kernel)
  cells := cells
  still := still_all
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
  cells_lanes := cells_lanes
  start_far := start_far
  gap_glider := by norm_num
  gap_react := by norm_num [start, lo]
  gap_shift := by norm_num

end RegisterTable
