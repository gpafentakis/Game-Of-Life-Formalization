import GameOfLifeFormalization.Topology
import Mathlib.Algebra.CharP.Defs

/-!
# Boards as bit strings

A box `b` holds `b.rows * b.cols` cells; cell `(r, c)` is bit `r * cols + c`. `step_bitboard` is
one Life generation on such a bit string, computed bit-parallel from the eight neighbour boards
(the four diagonal ones are row shifts of the east and west boards). `getLsbD_step_bitboard`: each
bit is the Life rule on the decoded cells; `decode_iterate`: while the outer ring
stays clear, iterating `step_bitboard` is iterating `step`.
-/

open LifeSet

def to1DIdx (cols : ℕ) (i j : ℕ) : ℕ := i * cols + j

def leftColMask (rows cols : ℕ) : BitVec (rows * cols) :=
  (List.range rows).foldl (fun acc r =>
    acc ||| ((1 : BitVec (rows * cols)) <<< (r * cols))) 0

def rightColMask (rows cols : ℕ) : BitVec (rows * cols) := leftColMask rows cols <<< (cols - 1)

def bitAdder (b0 b1 b2 x : BitVec n) : BitVec n × BitVec n × BitVec n :=
  let carry0 := b0 &&& x
  let b0'    := b0 ^^^ x
  let carry1 := b1 &&& carry0
  let b1'    := b1 ^^^ carry0
  let b2'    := b2 ^^^ carry1
  (b0', b1', b2')

/-- One generation: the neighbour boards `n, s, e, w, ne, nw, se, sw` summed by a 3-bit counter. -/
def step_bitboard (rows cols : ℕ) (bv : BitVec (rows * cols)) : BitVec (rows * cols) :=
  let e  := (bv &&& ~~~rightColMask rows cols) <<< 1
  let w  := (bv &&& ~~~leftColMask rows cols) >>> 1
  let zero : BitVec (rows * cols) := BitVec.ofNat (rows * cols) 0
  let (b0, b1, b2) := (zero, zero, zero)
  let (b0, b1, b2) := bitAdder b0 b1 b2 (bv >>> cols)
  let (b0, b1, b2) := bitAdder b0 b1 b2 (bv <<< cols)
  let (b0, b1, b2) := bitAdder b0 b1 b2 e
  let (b0, b1, b2) := bitAdder b0 b1 b2 w
  let (b0, b1, b2) := bitAdder b0 b1 b2 (e >>> cols)
  let (b0, b1, b2) := bitAdder b0 b1 b2 (w >>> cols)
  let (b0, b1, b2) := bitAdder b0 b1 b2 (w <<< cols)
  let (b0, b1, b2) := bitAdder b0 b1 b2 (e <<< cols)
  (~~~b2 &&& b1 &&& b0) ||| (bv &&& (~~~b2 &&& b1 &&& ~~~b0))

def BoundingBox.rows (b : BoundingBox) : ℕ := (b.xMax - b.xMin + 1).toNat

def BoundingBox.cols (b : BoundingBox) : ℕ := (b.yMax - b.yMin + 1).toNat

def BoundingBox.fromIdx (b : BoundingBox) (r c : ℕ) : ℤ × ℤ := (b.xMin + r, b.yMin + c)

/-- Encode the cells of `g` inside `b`. -/
def finsetToBitVec (g : GameState) (b : BoundingBox) : BitVec (b.rows * b.cols) :=
  let coords : List (ℕ × ℕ) :=
    (List.range b.rows).flatMap fun r => (List.range b.cols).map fun c => (r, c)
  coords.foldl (fun acc rc =>
    if b.fromIdx rc.1 rc.2 ∈ g then
      acc ||| ((1 : BitVec (b.rows * b.cols)) <<< to1DIdx b.cols rc.1 rc.2)
    else acc
  ) 0

/-- Decode a board into its live cells. -/
def bitvecToFinset (b : BoundingBox) (bv : BitVec (b.rows * b.cols)) : GameState :=
  (Finset.range b.rows).biUnion fun r =>
    (Finset.range b.cols).filter (fun c =>
        let idx := to1DIdx b.cols r c
        bv.getLsbD idx)
      |>.image (fun c => b.fromIdx r c)

lemma BoundingBox.contains_iff (b : BoundingBox) (p : ℤ × ℤ) :
    b.contains p = true ↔ b.xMin ≤ p.1 ∧ p.1 ≤ b.xMax ∧ b.yMin ≤ p.2 ∧ p.2 ≤ b.yMax := by
  simp [BoundingBox.contains,Bool.and_eq_true, decide_eq_true_eq, and_assoc]

lemma mod_idx {cols k c : ℕ} (hc : c < cols) : (k * cols + c) % cols = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

lemma lt_idx {rows cols k c : ℕ} (hc : c < cols) : k * cols + c < rows * cols ↔ k < rows := by
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

lemma idx_eq {cols k c n : ℕ} (hc : c < cols) : k * cols + c = n * cols ↔ k = n ∧ c = 0 := by
  constructor
  · intro h
    have h0 : c = 0 := by simpa [mod_idx hc] using congrArg (· % cols) h
    subst h0; exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (by simpa using h), rfl⟩
  · rintro ⟨rfl, rfl⟩; simp

lemma to1DIdx_lt {b : BoundingBox} {r c : ℕ} (hr : r < b.rows) (hc : c < b.cols) :
    to1DIdx b.cols r c < b.rows * b.cols := (lt_idx hc).2 hr

lemma to1DIdx_inj_of_lt {b : BoundingBox} {r c r' c' : ℕ} (hc : c < b.cols) (hc' : c' < b.cols)
    (h : to1DIdx b.cols r c = to1DIdx b.cols r' c') : r = r' ∧ c = c' := by
  have e : c = c' := by simpa [to1DIdx, mod_idx hc, mod_idx hc'] using congrArg (· % b.cols) h
  subst e; exact ⟨Nat.eq_of_mul_eq_mul_right (m := b.cols) (by omega) (by simpa [to1DIdx] using h), rfl⟩

lemma getLsbD_one_shiftLeft {w n i : ℕ} (hn : n < w) :
    ((1 : BitVec w) <<< n).getLsbD i = decide (i = n) := by
  have := BitVec.getLsbD_twoPow (w := w) n i
  rw [BitVec.twoPow] at this; exact this.trans (by simp [hn, eq_comm])

lemma getLsbD_finsetToBitVec_foldl
    (g : GameState) (b : BoundingBox)
    (coords : List (ℕ × ℕ))
    (hbound : ∀ rc ∈ coords, rc.1 < b.rows ∧ rc.2 < b.cols)
    (acc : BitVec (b.rows * b.cols))
    {r c : ℕ} (hr : r < b.rows) (hc : c < b.cols) :
    (coords.foldl (fun acc rc =>
        if b.fromIdx rc.1 rc.2 ∈ g then
          acc ||| ((1 : BitVec (b.rows * b.cols)) <<< to1DIdx b.cols rc.1 rc.2)
        else acc) acc).getLsbD (to1DIdx b.cols r c)
     = (acc.getLsbD (to1DIdx b.cols r c)
       || (decide ((r, c) ∈ coords) && decide (b.fromIdx r c ∈ g))) := by
  induction coords generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨r₀, c₀⟩ := hd
    obtain ⟨hr₀, hc₀⟩ := hbound (r₀, c₀) List.mem_cons_self
    have htl : ∀ rc ∈ tl, rc.1 < b.rows ∧ rc.2 < b.cols :=
      fun rc h => hbound rc (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    by_cases h_in : b.fromIdx r₀ c₀ ∈ g
    · rw [if_pos h_in, ih _]
      by_cases hpair : (r, c) = (r₀, c₀)
      -- Same cell: bit gets set by this step.
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft (to1DIdx_lt hr hc)]
        simp [h_in]
      · -- Different cell: by injectivity, the OR'd bit is at a different index.
        have hidx_ne : to1DIdx b.cols r c ≠ to1DIdx b.cols r₀ c₀ := by
          intro heq
          obtain ⟨e1, e2⟩ := to1DIdx_inj_of_lt hc hc₀ heq
          exact hpair (by rw [e1, e2])
        simp [BitVec.getLsbD_or,List.mem_cons, hpair]
        grind
      omega
    · rw [if_neg h_in, ih htl]
      by_cases hpair : (r, c) = (r₀, c₀) <;> grind
lemma getLsbD_finsetToBitVec (g : GameState) (b : BoundingBox) {r c : ℕ} (hr : r < b.rows)
    (hc : c < b.cols) :
    (finsetToBitVec g b).getLsbD (to1DIdx b.cols r c) = decide (b.fromIdx r c ∈ g) := by
  unfold finsetToBitVec
  have hbound : ∀ rc ∈ (List.range b.rows).flatMap
        (fun r => (List.range b.cols).map fun c => (r, c)),
      rc.1 < b.rows ∧ rc.2 < b.cols := by
    intro rc hrc
    grind
  have hmem : (r, c) ∈ (List.range b.rows).flatMap
      (fun r => (List.range b.cols).map fun c => (r, c)) := by
    grind
  rw [getLsbD_finsetToBitVec_foldl g b _ hbound 0 hr hc]
  simp [hmem]

def boolStep (n s e w ne nw se sw c : Bool) : Bool :=
  let step (acc : Bool × Bool × Bool) (x : Bool) : Bool × Bool × Bool :=
    let (b0, b1, b2) := acc
    let carry0 := b0 && x
    let b0'    := b0 ^^ x
    let carry1 := b1 && carry0
    let b1'    := b1 ^^ carry0
    let b2'    := b2 ^^ carry1
    (b0', b1', b2')
  let (b0, b1, b2) := [n, s, e, w, ne, nw, se, sw].foldl step (false, false, false)
  let eq3 := !b2 && b1 && b0
  let eq2 := !b2 && b1 && !b0
  eq3 || (c && eq2)

lemma getLsbD_leftColMask (rows cols : ℕ) (hcols : 0 < cols) (i : ℕ) :
    (leftColMask rows cols).getLsbD i = (decide (i < rows * cols) && decide (i % cols = 0)) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < cols ∧ i = k * cols + c :=
    ⟨i / cols, i % cols, Nat.mod_lt _ hcols, (Nat.div_add_mod' i cols).symm⟩
  simp only [mod_idx hc, lt_idx hc]; rw [leftColMask]
  suffices ∀ n ≤ rows, ((List.range n).foldl (fun acc r =>
      acc ||| ((1 : BitVec (rows * cols)) <<< (r * cols))) 0).getLsbD (k * cols + c) =
      (decide (k < n) && decide (c = 0)) from this rows le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih (by omega), getLsbD_one_shiftLeft (by simpa using (lt_idx (c := 0) hcols).2 hn)]
    simp only [idx_eq hc]
    by_cases h : c = 0 <;> simp [h, Nat.le_iff_lt_or_eq]

lemma getLsbD_rightColMask (rows cols : ℕ) (hcols : 0 < cols) (i : ℕ) :
    (rightColMask rows cols).getLsbD i =
      (decide (i < rows * cols) && decide (i % cols = cols - 1)) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < cols ∧ i = k * cols + c :=
    ⟨i / cols, i % cols, Nat.mod_lt _ hcols, (Nat.div_add_mod' i cols).symm⟩
  rw [rightColMask, BitVec.getLsbD_shiftLeft, getLsbD_leftColMask _ _ hcols, mod_idx hc]
  rcases Nat.lt_or_ge c (cols - 1) with h | h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h, show c ≠ cols - 1 by omega]
    have e : k * cols + c - (cols - 1) = (k - 1) * cols + (c + 1) := by
      rw [Nat.sub_mul]; have := Nat.le_mul_of_pos_left cols hk; omega
    rw [e, mod_idx (by omega)]; simp; omega
  · have e : k * cols + c - (cols - 1) = k * cols + 0 := by omega
    rw [e, mod_idx hcols]
    simp [show c = cols - 1 by omega, Nat.mul_lt_mul_right hcols]
    exact (lt_idx (show cols - 1 < cols by omega)).1

/-- Cell `(r, c)` of a board, `false` off it. -/
def cellAt (rows cols : ℕ) (bv : BitVec (rows * cols)) (r c : ℤ) : Bool :=
  decide (0 ≤ r ∧ r < rows ∧ 0 ≤ c ∧ c < cols) && bv.getLsbD (r.toNat * cols + c.toNat)

lemma cellAt_nat {rows cols : ℕ} (bv : BitVec (rows * cols)) (k c : ℕ) :
    cellAt rows cols bv k c = (decide (k < rows ∧ c < cols) && bv.getLsbD (k * cols + c)) := by
  simp [cellAt]

lemma nat_cast_sub_one {c : ℕ} (h : 0 < c) : (c : ℤ) - 1 = ((c - 1 : ℕ) : ℤ) := by omega

section
variable {rows cols r c : ℕ} (hr : r < rows) (hc : c < cols) (bv : BitVec (rows * cols))
include hr hc

lemma bit_w : ((bv &&& ~~~leftColMask rows cols) >>> 1).getLsbD (r * cols + c) =
    cellAt rows cols bv r (c + 1) := by
  have hcols : 0 < cols := by omega
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_leftColMask _ _ hcols]
  rcases Nat.lt_or_ge (c + 1) cols with hc1 | hc1
  · have e : 1 + (r * cols + c) = r * cols + (c + 1) := by omega
    rw [e, mod_idx hc1, ← Nat.cast_succ, cellAt_nat]; simp [hr, hc1, (lt_idx hc1).2 hr]
  · have e : 1 + (r * cols + c) = (r + 1) * cols + 0 := by rw [add_mul]; omega
    rw [e, mod_idx hcols]; simp [cellAt]; omega

lemma bit_e : ((bv &&& ~~~rightColMask rows cols) <<< 1).getLsbD (r * cols + c) =
    cellAt rows cols bv r (c - 1) := by
  have hcols : 0 < cols := by omega
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_rightColMask _ _ hcols]
  rcases Nat.eq_zero_or_pos c with rfl | hc1
  · rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp [cellAt]
    have e : r * cols + 0 - 1 = (r - 1) * cols + (cols - 1) := by
      rw [Nat.sub_mul]; have := Nat.le_mul_of_pos_left cols hr1; omega
    rw [e, mod_idx (by omega)]; simp [cellAt]
  · have e : r * cols + c - 1 = r * cols + (c - 1) := by omega
    rw [e, mod_idx (by omega), nat_cast_sub_one hc1, cellAt_nat]
    simp [hr, (lt_idx hc).2 hr, (lt_idx (show c - 1 < cols by omega)).2 hr,
      show c - 1 ≠ cols - 1 by omega, show c - 1 < cols by omega]
    exact fun _ => by omega

lemma bit_center : bv.getLsbD (r * cols + c) = cellAt rows cols bv r c := by
  rw [cellAt_nat]; simp [hr, hc]

/-- A board whose cell `(r', c)` is cell `(r', z)` of `bv`, shifted up a row. -/
lemma bit_up {X : BitVec (rows * cols)} {z : ℤ}
    (hX : ∀ r' < rows, X.getLsbD (r' * cols + c) = cellAt rows cols bv r' z) :
    (X >>> cols).getLsbD (r * cols + c) = cellAt rows cols bv (r + 1) z := by
  rw [BitVec.getLsbD_ushiftRight, show cols + (r * cols + c) = (r + 1) * cols + c by rw [add_mul]; omega]
  by_cases h : r + 1 < rows
  · rw [hX _ h]; push_cast; rfl
  · rw [BitVec.getLsbD_of_ge _ _ (not_lt.1 ((lt_idx hc).not.2 h))]; simp [cellAt]; omega

/-- The same board shifted down a row. -/
lemma bit_down {X : BitVec (rows * cols)} {z : ℤ}
    (hX : ∀ r' < rows, X.getLsbD (r' * cols + c) = cellAt rows cols bv r' z) :
    (X <<< cols).getLsbD (r * cols + c) = cellAt rows cols bv (r - 1) z := by
  rw [BitVec.getLsbD_shiftLeft]
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp [hc, cellAt]
  have e : r * cols + c - cols = (r - 1) * cols + c := by
    rw [Nat.sub_mul]; have := Nat.le_mul_of_pos_left cols hr1; omega
  rw [e, hX _ (by omega), nat_cast_sub_one hr1]
  simp [(lt_idx hc).2 hr, show ¬ r * cols + c < cols by nlinarith]
end

lemma step_bitboard_bit {rows cols i : ℕ} (bv : BitVec (rows * cols)) (hi : i < rows * cols) :
    (step_bitboard rows cols bv).getLsbD i = boolStep ((bv >>> cols).getLsbD i)
      ((bv <<< cols).getLsbD i) (((bv &&& ~~~rightColMask rows cols) <<< 1).getLsbD i)
      (((bv &&& ~~~leftColMask rows cols) >>> 1).getLsbD i)
      ((((bv &&& ~~~rightColMask rows cols) <<< 1) >>> cols).getLsbD i)
      ((((bv &&& ~~~leftColMask rows cols) >>> 1) >>> cols).getLsbD i)
      ((((bv &&& ~~~leftColMask rows cols) >>> 1) <<< cols).getLsbD i)
      ((((bv &&& ~~~rightColMask rows cols) <<< 1) <<< cols).getLsbD i) (bv.getLsbD i) := by
  simp [step_bitboard, boolStep, bitAdder, hi]

/-- The counter computes the Life rule on any nine cells. -/
lemma boolStep_nbrs (m : ℤ → ℤ → Bool) :
    boolStep (m 1 0) (m (-1) 0) (m 0 (-1)) (m 0 1) (m 1 (-1)) (m 1 1) (m (-1) 1) (m (-1) (-1))
      (m 0 0) = let n := (neighborOffsets.filter fun d => m d.1 d.2).length
        if m 0 0 then n == 2 || n == 3 else n == 3 := by
  simp only [neighborOffsets, List.filter_cons, List.filter_nil]
  generalize m 1 0 = a; generalize m (-1) 0 = b; generalize m 0 (-1) = c
  generalize m 0 1 = d; generalize m 1 (-1) = e; generalize m 1 1 = f
  generalize m (-1) 1 = g; generalize m (-1) (-1) = h; generalize m 0 0 = i
  revert a b c d e f g h i; decide

lemma mem_bitvecToFinset_cell {b : BoundingBox} {bv : BitVec (b.rows * b.cols)} {q : ℤ × ℤ} :
    q ∈ bitvecToFinset b bv ↔ cellAt b.rows b.cols bv (q.1 - b.xMin) (q.2 - b.yMin) = true := by
  obtain ⟨x, y⟩ := q
  rw [cellAt, Bool.and_eq_true, decide_eq_true_iff]
  simp only [bitvecToFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, to1DIdx, BoundingBox.fromIdx, Prod.ext_iff]
  constructor
  · rintro ⟨r, hr, c, ⟨hc, hb⟩, rfl, rfl⟩; simpa [hr, hc] using hb
  · rintro ⟨⟨h1, h2, h3, h4⟩, hb⟩
    exact ⟨_, by omega, _, ⟨by omega, hb⟩, by omega, by omega⟩

lemma bitvecToFinset_in {b : BoundingBox} {bv : BitVec (b.rows * b.cols)} {p : ℤ × ℤ}
    (hp : p ∈ bitvecToFinset b bv) : b.contains p = true := by
  rw [mem_bitvecToFinset_cell, cellAt, Bool.and_eq_true, decide_eq_true_iff] at hp
  rw [BoundingBox.contains_iff]; simp only [BoundingBox.rows, BoundingBox.cols] at hp; omega

lemma cellAt_of_contains {b : BoundingBox} (x : BitVec (b.rows * b.cols)) {q : ℤ × ℤ}
    (hq : b.contains q = true) : cellAt b.rows b.cols x (q.1 - b.xMin) (q.2 - b.yMin) =
      x.getLsbD (to1DIdx b.cols (q.1 - b.xMin).toNat (q.2 - b.yMin).toNat) := by
  rw [BoundingBox.contains_iff] at hq
  simp only [cellAt, to1DIdx, BoundingBox.rows, BoundingBox.cols]
  rw [decide_eq_true (by omega), Bool.true_and]

/-- **One step on the board is one Life step**, cell by cell. -/
lemma getLsbD_step_bitboard (b : BoundingBox) (bv : BitVec (b.rows * b.cols)) (p : ℤ × ℤ)
    (hp : b.contains p = true) :
    (step_bitboard b.rows b.cols bv).getLsbD
        (to1DIdx b.cols (p.1 - b.xMin).toNat (p.2 - b.yMin).toNat) =
      decide (p ∈ step (bitvecToFinset b bv)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (BoundingBox.contains_iff b p).mp hp
  obtain ⟨r, er⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  obtain ⟨c, ec⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h3)
  have hr : r < b.rows := by unfold BoundingBox.rows; omega
  have hc : c < b.cols := by unfold BoundingBox.cols; omega
  have K : ∀ x y : ℤ, decide ((p.1 + x, p.2 + y) ∈ bitvecToFinset b bv) =
      cellAt b.rows b.cols bv (r + x) (c + y) := fun x y => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_bitvecToFinset_cell]
    rw [show p.1 + x - b.xMin = r + x by omega, show p.2 + y - b.yMin = c + y by omega]
  have hn : liveNeighbors (bitvecToFinset b bv) p.1 p.2 =
      (neighborOffsets.filter fun d => cellAt b.rows b.cols bv (r + d.1) (c + d.2)).length := by
    unfold liveNeighbors; congr 1; exact List.filter_congr fun d _ => K d.1 d.2
  have hm : decide (p ∈ step (bitvecToFinset b bv)) =
      let n := liveNeighbors (bitvecToFinset b bv) p.1 p.2
      if decide (p ∈ bitvecToFinset b bv) then n == 2 || n == 3 else n == 3 := by
    by_cases h : p ∈ bitvecToFinset b bv <;> simp [mem_step, h, beq_eq_decide]
  have K0 : decide (p ∈ bitvecToFinset b bv) = cellAt b.rows b.cols bv r c := by simpa using K 0 0
  rw [er, ec, Int.toNat_natCast, Int.toNat_natCast, to1DIdx, step_bitboard_bit bv ((lt_idx hc).2 hr),
    bit_up hr hc bv (fun r' h => bit_center h hc bv), bit_down hr hc bv (fun r' h => bit_center h hc bv),
    bit_e hr hc, bit_w hr hc, bit_up hr hc bv (fun r' h => bit_e h hc bv),
    bit_up hr hc bv (fun r' h => bit_w h hc bv), bit_down hr hc bv (fun r' h => bit_w h hc bv),
    bit_down hr hc bv (fun r' h => bit_e h hc bv), bit_center hr hc, hm, hn, K0]
  exact boolStep_nbrs fun x y => cellAt b.rows b.cols bv (r + x) (c + y)

lemma getLsbD_finsetToBitVec_idx (g : GameState) {b : BoundingBox} {q : ℤ × ℤ}
    (hq : b.contains q = true) : (finsetToBitVec g b).getLsbD
      (to1DIdx b.cols (q.1 - b.xMin).toNat (q.2 - b.yMin).toNat) = decide (q ∈ g) := by
  obtain ⟨h1, h2, h3, h4⟩ := (BoundingBox.contains_iff b q).mp hq
  rw [getLsbD_finsetToBitVec g b (by unfold BoundingBox.rows; omega)
    (by unfold BoundingBox.cols; omega)]
  congr 2; simp only [BoundingBox.fromIdx]; ext <;> simp <;> omega

theorem roundtrip (g : GameState) (b : BoundingBox)
    (_hvalid : 0 ≤ b.xMax - b.xMin) (_hvalid2 : 0 ≤ b.yMax - b.yMin) :
    bitvecToFinset b (finsetToBitVec g b) = restrictToBox g b := by
  ext q
  by_cases hq : b.contains q = true
  · rw [mem_bitvecToFinset_cell, cellAt_of_contains _ hq, getLsbD_finsetToBitVec_idx g hq]
    simp [restrictToBox, hq]
  · simp only [restrictToBox, Finset.mem_filter, hq, Bool.false_eq_true, and_false, iff_false]
    exact fun h => hq (bitvecToFinset_in h)

/-- Decoding commutes with the step, up to the box. -/
lemma bitvecToFinset_step (b : BoundingBox) (bv : BitVec (b.rows * b.cols)) :
    bitvecToFinset b (step_bitboard b.rows b.cols bv) =
      restrictToBox (step (bitvecToFinset b bv)) b := by
  ext q
  by_cases hq : b.contains q = true
  · rw [mem_bitvecToFinset_cell, cellAt_of_contains _ hq, getLsbD_step_bitboard b bv q hq]
    simp [restrictToBox, hq]
  · simp only [restrictToBox, Finset.mem_filter, hq, Bool.false_eq_true, and_false, iff_false]
    exact fun h => hq (bitvecToFinset_in h)

def onRing (b : BoundingBox) (p : ℤ × ℤ) : Bool :=
  b.contains p && (decide (p.1 = b.xMin) || decide (p.1 = b.xMax) ||
                   decide (p.2 = b.yMin) || decide (p.2 = b.yMax))

lemma step_stays_in_box_of_ringClear (b : BoundingBox) (s : GameState)
    (hin : ∀ p ∈ s, b.contains p = true) (hring : ∀ p ∈ s, onRing b p = false) :
    ∀ p ∈ step s, b.contains p = true := by
  intro p hp
  obtain ⟨q, hq, hdist⟩ := step_contained_in_neighborhood s p hp
  have h := hring q hq
  simp only [onRing, hin q hq, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨h1, h2, h3, h4⟩ := (BoundingBox.contains_iff b q).1 (hin q hq)
  have hx := (le_max_left _ _).trans hdist; have hy := (le_max_right _ _).trans hdist
  simp only [Int.toNat_le, abs_le] at hx hy
  rw [BoundingBox.contains_iff]; omega

/-- A bit index lies on the outer ring of the box. -/
def onBoundaryRing (b : BoundingBox) (idx : ℕ) : Bool :=
  let r := idx / b.cols
  let c := idx % b.cols
  decide (r = 0) || decide (r + 1 = b.rows) ||
  decide (c = 0) || decide (c + 1 = b.cols)

/-- No live bit on the outer ring. -/
def boundaryRingClear (b : BoundingBox) (bv : BitVec (b.rows * b.cols)) : Bool :=
  (List.range (b.rows * b.cols)).all (fun idx =>
    !bv.getLsbD idx || !onBoundaryRing b idx)

/-- Boundary ring clear at every bitvec step 0..n. -/
def boundaryClearForSteps (b : BoundingBox) (bv : BitVec (b.rows * b.cols)) (n : ℕ) : Bool :=
  (List.range (n + 1)).all (fun k =>
    boundaryRingClear b ((step_bitboard b.rows b.cols)^[k] bv))
lemma ringClear_of_boundaryRingClear (b : BoundingBox) (bv : BitVec (b.rows * b.cols))
    (hcols : 0 < b.cols) (h : boundaryRingClear b bv = true) :
    ∀ p ∈ bitvecToFinset b bv, onRing b p = false := by
  intro p hp
  have hin := bitvecToFinset_in hp
  rw [mem_bitvecToFinset_cell, cellAt_of_contains _ hin] at hp
  obtain ⟨h1, h2, h3, h4⟩ := (BoundingBox.contains_iff b p).1 hin
  have hr : (p.1 - b.xMin).toNat < b.rows := by unfold BoundingBox.rows; omega
  have hc : (p.2 - b.yMin).toNat < b.cols := by unfold BoundingBox.cols; omega
  have := List.all_eq_true.1 h _ (List.mem_range.2 (to1DIdx_lt hr hc))
  rw [to1DIdx] at this hp
  have hd : ((p.1 - b.xMin).toNat * b.cols + (p.2 - b.yMin).toNat) / b.cols = (p.1 - b.xMin).toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hcols, Nat.div_eq_of_lt hc, zero_add]
  simp only [onBoundaryRing, hp, mod_idx hc, hd, Bool.not_true, Bool.false_or, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  simp only [onRing, hin, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  simp only [BoundingBox.rows, BoundingBox.cols] at this hr hc
  omega

/-- While the ring is clear, the decoded boards are the Life generations of `g`. -/
lemma decode_iterate (b : BoundingBox) (g : GameState) (n : ℕ) (hcols : 0 < b.cols)
    (hvalid : 0 ≤ b.xMax - b.xMin) (hvalid2 : 0 ≤ b.yMax - b.yMin)
    (hg_in : ∀ p ∈ g, b.contains p = true)
    (hclear : boundaryClearForSteps b (finsetToBitVec g b) n = true) :
    ∀ k ≤ n, step^[k] g = bitvecToFinset b ((step_bitboard b.rows b.cols)^[k] (finsetToBitVec g b))
  | 0, _ => by rw [Function.iterate_zero_apply, Function.iterate_zero_apply, roundtrip g b hvalid hvalid2,
      restrictToBox_eq_self g b hg_in]
  | k + 1, hk => by
    have ih := decode_iterate b g n hcols hvalid hvalid2 hg_in hclear k (by omega)
    have hc := List.all_eq_true.1 hclear k (List.mem_range.2 (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bitvecToFinset_step, ← ih,
      restrictToBox_eq_self]
    exact step_stays_in_box_of_ringClear b _ (fun p hp => bitvecToFinset_in (ih ▸ hp))
      (ih ▸ ringClear_of_boundaryRingClear b _ hcols hc)

