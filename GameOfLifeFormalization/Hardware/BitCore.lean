import GameOfLifeFormalization.BitsFile
import GameOfLifeFormalization.BitvecLayer
import Mathlib.Data.Nat.Bitwise

/-!
# Bit-board facts the kernel can check

The cell-by-cell side conditions of a board certificate, restated as whole-bit-string operations
that the kernel's big-number arithmetic checks by `decide +kernel`: `blit` places a tile or a box
mask in a board (`finsetToBitVec_tile`, `boxMask`); the ring is clear when the board is in the
interior mask (`ringClear_of_mask`); `runOK` checks the ring at every step and the final board;
decoded boards lie in boxes (`mem_boxes_of_mask`, `phases_in_boxes`); unions and
sparse patterns encode bit by bit. `BitCert` builds `certifyBV` on top, discharged by `bitcert`.
-/

namespace BitCert

/-- Box `b` lies inside box `c` (the same as `BoundingBox.Sub`, which is defined later). -/
def Inside (b c : BoundingBox) : Prop :=
  c.xMin ≤ b.xMin ∧ b.xMax ≤ c.xMax ∧ c.yMin ≤ b.yMin ∧ b.yMax ≤ c.yMax

instance (b c : BoundingBox) : Decidable (Inside b c) := by unfold Inside; infer_instance

/-- Rows `0 … k-1` of `src` (pitch `sp`, width `w`) copied to rows `dr …` of a board of
    pitch `dp`, starting at column `dc`. -/
def blit (src sp w dp dr dc : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blit src sp w dp dr dc k ||| (((src >>> (k * sp)) &&& (2 ^ w - 1)) <<< ((dr + k) * dp + dc))

/-- Where a row segment lands: cell `(r, c)` of a board of pitch `D` lies in the segment of
    width `w` at column `a` of row `m` exactly when `r = m` and `a ≤ c < a + w`. -/
lemma row_window {D m a w r c : ℕ} (hc : c < D) (haw : a + w ≤ D) :
    (m * D + a ≤ r * D + c ∧ r * D + c - (m * D + a) < w) ↔ (r = m ∧ a ≤ c ∧ c < a + w) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy r m with h | h | h
    · have := Nat.mul_le_mul_right D (show r + 1 ≤ m from h)
      rw [Nat.add_mul, one_mul] at this
      generalize r * D = P at *; generalize m * D = Q at *
      omega
    · subst h; omega
    · have := Nat.mul_le_mul_right D (show m + 1 ≤ r from h)
      rw [Nat.add_mul, one_mul] at this
      generalize r * D = P at *; generalize m * D = Q at *
      omega
  · rintro ⟨rfl, h1, h2⟩
    generalize r * D = P
    omega

lemma testBit_blit (src sp w dp dr dc r c : ℕ) (hc : c < dp) (hw : dc + w ≤ dp) :
    ∀ k, (blit src sp w dp dr dc k).testBit (r * dp + c) =
      (decide (dr ≤ r ∧ r < dr + k ∧ dc ≤ c ∧ c < dc + w) &&
        src.testBit ((r - dr) * sp + (c - dc)))
  | 0 => by
    simp only [blit, Nat.zero_testBit]
    have : ¬ (dr ≤ r ∧ r < dr + 0 ∧ dc ≤ c ∧ c < dc + w) := by omega
    rw [decide_eq_false this, Bool.false_and]
  | k + 1 => by
    rw [blit, Nat.testBit_lor, testBit_blit src sp w dp dr dc r c hc hw k, Nat.testBit_shiftLeft,
      Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    have hwin := row_window (m := dr + k) (r := r) (a := dc) (w := w) hc hw
    by_cases hk : r = dr + k ∧ dc ≤ c ∧ c < dc + w
    · obtain ⟨rfl, h1, h2⟩ := hk
      have e : (dr + k) * dp + c - ((dr + k) * dp + dc) = c - dc := by omega
      simp [e, h1, h2, show (dr + k) * dp + dc ≤ (dr + k) * dp + c by omega,
        show c - dc < w by omega, show dr + k - dr = k by omega]
    · have hoff := not_and.mp (mt hwin.mp hk)
      have e : (dr ≤ r ∧ r < dr + (k + 1) ∧ dc ≤ c ∧ c < dc + w) ↔
          (dr ≤ r ∧ r < dr + k ∧ dc ≤ c ∧ c < dc + w) := by omega
      simp only [e]
      by_cases h1 : (dr + k) * dp + dc ≤ r * dp + c <;> simp [h1, hoff]

lemma mem_bitvecToFinset {b : BoundingBox} {x : BitVec (b.rows * b.cols)} {p : ℤ × ℤ} :
    p ∈ bitvecToFinset b x ↔
      ∃ r < b.rows, ∃ c < b.cols, x.toNat.testBit (r * b.cols + c) = true ∧ b.fromIdx r c = p := by
  unfold bitvecToFinset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter, to1DIdx,
    BitVec.testBit_toNat]
  constructor
  · rintro ⟨r, hr, c, ⟨hc, hb⟩, rfl⟩; exact ⟨r, hr, c, hc, hb, rfl⟩
  · rintro ⟨r, hr, c, hc, hb, rfl⟩; exact ⟨r, hr, c, ⟨hc, hb⟩, rfl⟩

/-- Two boards agree when they agree at every cell. -/
lemma board_ext {b : BoundingBox} {x y : BitVec (b.rows * b.cols)}
    (h : ∀ r < b.rows, ∀ c < b.cols, x.getLsbD (to1DIdx b.cols r c) = y.getLsbD (to1DIdx b.cols r c)) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hcols : 0 < b.cols := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
  rw [← Nat.div_add_mod' i b.cols]
  exact h _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)) _ (Nat.mod_lt _ hcols)

/-- The offset of box `b'` inside box `b`. -/
def dRow (b' b : BoundingBox) : ℕ := (b'.xMin - b.xMin).toNat
def dCol (b' b : BoundingBox) : ℕ := (b'.yMin - b.yMin).toNat

/-- **A tile on a board**: the tile stored on its own box `b'`, copied row by row onto the
    board `b` that contains it. -/
def place (b' b : BoundingBox) (x : ℕ) : ℕ :=
  blit x b'.cols b'.cols b.cols (dRow b' b) (dCol b' b) b'.rows

lemma finsetToBitVec_tile (b' b : BoundingBox) (x : BitVec (b'.rows * b'.cols)) (h : Inside b' b)
    (hv : b'.xMin ≤ b'.xMax ∧ b'.yMin ≤ b'.yMax) :
    finsetToBitVec (bitvecToFinset b' x) b = BitVec.ofNat _ (place b' b x.toNat) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine board_ext fun r hr c hc => ?_
  rw [getLsbD_finsetToBitVec _ _ hr hc, BitVec.getLsbD_ofNat, decide_eq_true (to1DIdx_lt hr hc)]
  unfold to1DIdx place
  have hw : dCol b' b + b'.cols ≤ b.cols := by simp only [dCol, BoundingBox.cols]; omega
  rw [testBit_blit _ _ _ _ _ _ _ _ hc hw, Bool.true_and]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_bitvecToFinset]
  simp only [BoundingBox.fromIdx, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r', hr', c', hc', hb, e1, e2⟩
    have er : r' = r - dRow b' b := by simp only [dRow]; omega
    have ec : c' = c - dCol b' b := by simp only [dCol]; omega
    subst er ec
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hb⟩ <;>
      simp only [dRow, dCol, BoundingBox.rows, BoundingBox.cols] at * <;> omega
  · rintro ⟨⟨q1, q2, q3, q4⟩, hb⟩
    refine ⟨r - dRow b' b, ?_, c - dCol b' b, ?_, hb, ?_, ?_⟩ <;>
      simp only [dRow, dCol, BoundingBox.rows, BoundingBox.cols] at * <;> omega

/-- The interior of board `b`: every cell off its outer ring. -/
def interior (b : BoundingBox) : ℕ := blit (2 ^ (b.cols - 2) - 1) 0 (b.cols - 2) b.cols 1 1 (b.rows - 2)

/-- **The ring is clear** when the board lies in its interior. -/
lemma ringClear_of_mask (b : BoundingBox) (bv : BitVec (b.rows * b.cols))
    (h : bv.toNat &&& interior b = bv.toNat) : boundaryRingClear b bv = true := by
  unfold boundaryRingClear
  rw [List.all_eq_true]
  intro idx hidx
  rw [List.mem_range] at hidx
  cases hb : bv.getLsbD idx
  · rfl
  · have hcols : 0 < b.cols := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
    have hM : (interior b).testBit idx = true := by
      have := congrArg (fun m => m.testBit idx) h
      simp only [Nat.testBit_land, BitVec.testBit_toNat] at this
      rw [hb, Bool.true_and] at this; exact this
    have hi : idx = idx / b.cols * b.cols + idx % b.cols := (Nat.div_add_mod' idx b.cols).symm
    rw [hi, interior, testBit_blit _ _ _ _ _ _ _ _ (Nat.mod_lt _ hcols) (by omega)] at hM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hM
    simp only [onBoundaryRing, Bool.not_true, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- The cells of board `b` inside the box `c` (which lies in `b`). -/
def boxMask (b c : BoundingBox) : ℕ := blit (2 ^ c.cols - 1) 0 c.cols b.cols (dRow c b) (dCol c b) c.rows

/-- The cells of board `b` inside one of the boxes `cs`. -/
def boxesMask (b : BoundingBox) : List BoundingBox → ℕ
  | [] => 0
  | c :: cs => boxMask b c ||| boxesMask b cs

/-- **A decoded board lies in boxes** when it lies in their mask. -/
lemma mem_boxes_of_mask (b : BoundingBox) (cs : List BoundingBox)
    (hs : ∀ c ∈ cs, Inside c b ∧ c.yMin ≤ c.yMax) (x : BitVec (b.rows * b.cols))
    (h : x.toNat &&& boxesMask b cs = x.toNat) : ∀ p ∈ bitvecToFinset b x, ∃ c ∈ cs, c.contains p = true := by
  intro p hp
  obtain ⟨r, hr, k, hk, hb, rfl⟩ := mem_bitvecToFinset.mp hp
  have hM : (boxesMask b cs).testBit (r * b.cols + k) = true := by
    have := congrArg (fun m => m.testBit (r * b.cols + k)) h
    simp only [Nat.testBit_land] at this
    rw [hb, Bool.true_and] at this; exact this
  clear h hp
  induction cs with
  | nil => simp [boxesMask] at hM
  | cons c cs ih =>
    simp only [boxesMask, Nat.testBit_or, Bool.or_eq_true] at hM
    rcases hM with hM | hM
    · obtain ⟨⟨h1, h2, h3, h4⟩, hv⟩ := hs c (List.mem_cons_self ..)
      have hw : dCol c b + c.cols ≤ b.cols := by simp only [dCol, BoundingBox.cols]; omega
      rw [boxMask, testBit_blit _ _ _ _ _ _ _ _ hk hw] at hM
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
      obtain ⟨⟨q1, q2, q3, q4⟩, -⟩ := hM
      refine ⟨c, List.mem_cons_self .., ?_⟩
      rw [BoundingBox.contains_iff]
      simp only [BoundingBox.fromIdx, dRow, dCol, BoundingBox.rows, BoundingBox.cols] at *
      omega
    · obtain ⟨c', hc', hp'⟩ := ih (fun c hc => hs c (List.mem_cons_of_mem _ hc)) hM
      exact ⟨c', List.mem_cons_of_mem _ hc', hp'⟩

/-- Walk `n` steps from `x`: the board stays in its interior at every step, and ends at `y`. -/
def runOK (b : BoundingBox) : ℕ → BitVec (b.rows * b.cols) → BitVec (b.rows * b.cols) → Bool
  | 0, x, y => (x.toNat &&& interior b == x.toNat) && x == y
  | n + 1, x, y => (x.toNat &&& interior b == x.toNat) && runOK b n (step_bitboard b.rows b.cols x) y

lemma boundaryClearForSteps_succ (b : BoundingBox) (bv : BitVec (b.rows * b.cols)) (n : ℕ) :
    boundaryClearForSteps b bv (n + 1) =
      (boundaryRingClear b bv && boundaryClearForSteps b (step_bitboard b.rows b.cols bv) n) := by
  unfold boundaryClearForSteps
  rw [List.range_succ_eq_map, List.all_cons, List.all_map]
  congr 1

lemma runOK_spec (b : BoundingBox) :
    ∀ (n : ℕ) (x y : BitVec (b.rows * b.cols)), runOK b n x y = true →
      boundaryClearForSteps b x n = true ∧ (step_bitboard b.rows b.cols)^[n] x = y
  | 0, x, y, h => by
    simp only [runOK, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨?_, h.2⟩
    simp [boundaryClearForSteps, ringClear_of_mask b x h.1]
  | n + 1, x, y, h => by
    simp only [runOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hc, hy⟩ := runOK_spec b n _ y h.2
    refine ⟨?_, by rw [Function.iterate_succ_apply]; exact hy⟩
    rw [boundaryClearForSteps_succ, ringClear_of_mask b x h.1, hc]; rfl

/-- Walk `n` steps from `x`, checking that the board lies in mask `M` at each step `< n`. -/
def phasesOK (b : BoundingBox) (M : ℕ) : ℕ → BitVec (b.rows * b.cols) → Bool
  | 0, _ => true
  | n + 1, x => (x.toNat &&& M == x.toNat) && phasesOK b M n (step_bitboard b.rows b.cols x)

lemma phasesOK_spec (b : BoundingBox) (M : ℕ) :
    ∀ (n : ℕ) (x : BitVec (b.rows * b.cols)), phasesOK b M n x = true →
      ∀ r < n, ((step_bitboard b.rows b.cols)^[r] x).toNat &&& M =
        ((step_bitboard b.rows b.cols)^[r] x).toNat
  | 0, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, x, h, r, hr => by
    simp only [phasesOK, Bool.and_eq_true, beq_iff_eq] at h
    cases r with
    | zero => exact h.1
    | succ r =>
      rw [Function.iterate_succ_apply]
      exact phasesOK_spec b M n _ h.2 r (by omega)

/-- The ring stays clear for `n` steps when steps `0 … n` lie in the interior. -/
lemma clear_of_phases (b : BoundingBox) (n : ℕ) (x : BitVec (b.rows * b.cols))
    (h : phasesOK b (interior b) (n + 1) x = true) : boundaryClearForSteps b x n = true :=
  List.all_eq_true.mpr fun j hj =>
    ringClear_of_mask b _ (phasesOK_spec b _ _ x h j (List.mem_range.mp hj))

/-- **Every phase lies in the boxes**, checked by one walk. -/
lemma phases_in_boxes (b : BoundingBox) (cs : List BoundingBox) (hs : ∀ c ∈ cs, Inside c b ∧ c.yMin ≤ c.yMax)
    (n : ℕ) (x : BitVec (b.rows * b.cols)) (h : phasesOK b (boxesMask b cs) n x = true) :
    ∀ r < n, ∀ p ∈ bitvecToFinset b ((step_bitboard b.rows b.cols)^[r] x), ∃ c ∈ cs, c.contains p = true :=
  fun r hr => mem_boxes_of_mask b cs hs _ (phasesOK_spec b _ n x h r hr)

/-- The bit index of cell `p` on board `b`. -/
def idx (b : BoundingBox) (p : ℤ × ℤ) : ℕ := (p.1 - b.xMin).toNat * b.cols + (p.2 - b.yMin).toNat

/-- The bit of one cell (none off the board). -/
def cellBit (b : BoundingBox) (p : ℤ × ℤ) : ℕ := if b.contains p then 1 <<< idx b p else 0

/-- A small pattern, cell by cell. -/
def sparse (b : BoundingBox) (s : GameState) : ℕ := s.fold (· ||| ·) 0 (cellBit b)

@[bitcert] lemma finsetToBitVec_union (g h : GameState) (b : BoundingBox) :
    finsetToBitVec (g ∪ h) b = finsetToBitVec g b ||| finsetToBitVec h b := by
  refine board_ext fun r hr c hc => ?_
  rw [BitVec.getLsbD_or, getLsbD_finsetToBitVec _ _ hr hc, getLsbD_finsetToBitVec _ _ hr hc,
    getLsbD_finsetToBitVec _ _ hr hc]
  simp only [Finset.mem_union, Bool.decide_or]

@[bitcert] lemma finsetToBitVec_empty (b : BoundingBox) : finsetToBitVec ∅ b = 0 := by
  refine board_ext fun r hr c hc => ?_
  rw [getLsbD_finsetToBitVec _ _ hr hc]; simp

lemma finsetToBitVec_singleton (b : BoundingBox) (p : ℤ × ℤ) :
    finsetToBitVec {p} b = BitVec.ofNat _ (cellBit b p) := by
  refine board_ext fun r hr k hc => ?_
  rw [getLsbD_finsetToBitVec _ _ hr hc, BitVec.getLsbD_ofNat, decide_eq_true (to1DIdx_lt hr hc),
    Bool.true_and, cellBit, to1DIdx]
  simp only [Finset.mem_singleton]
  split_ifs with hp
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.eq_iff_iff, decide_eq_true_iff,
      decide_eq_true_iff]
    rw [BoundingBox.contains_iff] at hp
    constructor
    · rintro rfl
      simp only [idx, BoundingBox.fromIdx, add_sub_cancel_left, Int.toNat_natCast]
    · intro e
      unfold idx at e
      have hw : (p.2 - b.yMin).toNat + 1 ≤ b.cols := by simp only [BoundingBox.cols]; omega
      have := (row_window (D := b.cols) (m := (p.1 - b.xMin).toNat) (a := (p.2 - b.yMin).toNat)
        (w := 1) (r := r) (c := k) hc hw).mp (by rw [e]; simp)
      obtain ⟨h1, h2, h3⟩ := this
      simp only [BoundingBox.fromIdx]
      ext <;> simp only <;> omega
  · rw [Nat.zero_testBit, Bool.eq_false_iff, ne_eq, decide_eq_true_iff]
    rintro rfl
    apply hp
    rw [BoundingBox.contains_iff]
    simp only [BoundingBox.fromIdx, BoundingBox.cols, BoundingBox.rows] at *
    omega

lemma ofNat_or (w x y : ℕ) : BitVec.ofNat w x ||| BitVec.ofNat w y = BitVec.ofNat w (x ||| y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, Nat.testBit_lor]
  cases decide (i < w) <;> simp

/-- A small pattern, cell by cell (low priority: a tile is placed by its `_enc` first). -/
@[bitcert low] lemma finsetToBitVec_sparse (b : BoundingBox) (s : GameState) :
    finsetToBitVec s b = BitVec.ofNat _ (sparse b s) := by
  induction s using Finset.induction_on with
  | empty => rw [finsetToBitVec_empty, sparse, Finset.fold_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.insert_eq, finsetToBitVec_union, finsetToBitVec_singleton, ih, ofNat_or, sparse,
      sparse, ← Finset.insert_eq, Finset.fold_insert ha]

/-- A tile lies in every box that contains its own box. -/
lemma tile_in (b' b : BoundingBox) (x : BitVec (b'.rows * b'.cols)) (h : Inside b' b) :
    ∀ p ∈ bitvecToFinset b' x, b.contains p = true := by
  intro p hp
  obtain ⟨r, hr, c, hc, -, rfl⟩ := mem_bitvecToFinset.mp hp
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [BoundingBox.contains_iff]
  simp only [BoundingBox.fromIdx, BoundingBox.rows, BoundingBox.cols] at *
  omega

@[bitcert] lemma union_in (g h : GameState) (b : BoundingBox) :
    (∀ p ∈ g ∪ h, b.contains p = true) ↔
      (∀ p ∈ g, b.contains p = true) ∧ ∀ p ∈ h, b.contains p = true :=
  Finset.forall_mem_union

@[bitcert] lemma empty_in (b : BoundingBox) : (∀ p ∈ (∅ : GameState), b.contains p = true) ↔ True := by
  simp

attribute [bitcert] and_true true_and

/-- The final board of a run is the pattern `t` when the bits agree. -/
lemma decode_eq (b : BoundingBox) (t : GameState) (hv : 0 ≤ b.xMax - b.xMin)
    (hv2 : 0 ≤ b.yMax - b.yMin) (ht : ∀ p ∈ t, b.contains p = true) :
    bitvecToFinset b (finsetToBitVec t b) = t := by
  rw [roundtrip t b hv hv2, restrictToBox_eq_self t b ht]

end BitCert
