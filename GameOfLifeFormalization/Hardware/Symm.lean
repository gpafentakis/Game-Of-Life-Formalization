import GameOfLifeFormalization.Hardware.Envelope

/-!
# Symmetry: transport of envelopes, ports and pieces

Life commutes with the quarter turn (`iterate_step_rotate90`, `LGate.rotate`), and so does
everything the layouts use: containment, covering and separation (`BoundingBox.Sub.rotate90`,
`Covered.rotate`, `BoxSep.rotate90`, `BoxesSep.rotate`), ports (`Port.advance_rotate`) and pieces
(`Piece.rotate`). So a fact certified in one orientation holds in all four: only the base turns
`EN`, `ES` are checked, the other six are turns of them, and `rotN k` indexes tables by orientation.
-/

namespace BoundingBox

/-- The `k`-fold quarter turn of a box. -/
def rotN (k : ℕ) (b : BoundingBox) : BoundingBox := BoundingBox.rotate90^[k] b

lemma rotN_succ (k : ℕ) (b : BoundingBox) : b.rotN (k + 1) = (b.rotN k).rotate90 :=
  Function.iterate_succ_apply' _ _ _

lemma Sub.rotate90 {b c : BoundingBox} (h : b.Sub c) : b.rotate90.Sub c.rotate90 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [BoundingBox.Sub, BoundingBox.rotate90]
  omega

end BoundingBox

/-- Box lists turned a quarter turn. -/
def rotBoxes (bs : List BoundingBox) : List BoundingBox := bs.map (·.rotate90)

/-- **Covering is invariant under the quarter turn.** -/
lemma LGate.Covered.rotate {bs E : List BoundingBox} (h : LGate.Covered bs E) :
    LGate.Covered (rotBoxes bs) (rotBoxes E) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨e, he, hs⟩ := h a ha
  exact ⟨_, List.mem_map_of_mem he, hs.rotate90⟩

/-- The `k`-fold quarter turn of a port. -/
def Port.rotN (k : ℕ) (p : Port) : Port := Port.rotate^[k] p

lemma Port.rotN_succ (k : ℕ) (p : Port) : p.rotN (k + 1) = (p.rotN k).rotate :=
  Function.iterate_succ_apply' _ _ _

lemma Port.later_rotate (p : Port) (k : ℕ) : (p.later k).rotate = p.rotate.later k := by
  obtain ⟨d, x, l⟩ := p
  cases d <;> simp [Port.later, Port.rotate, rot90, Direction.delta, Direction.ccw] <;> ring

lemma Port.later_rotN (k : ℕ) (p : Port) (t : ℕ) : (p.later t).rotN k = (p.rotN k).later t :=
  (Function.Semiconj.iterate_right (f := fun q : Port => q.later t) (ga := Port.rotate)
    (fun q => (Port.later_rotate q t).symm) k p).symm

namespace LGate

variable {n m : ℕ}

/-- The `k`-fold quarter turn of a gate. -/
def rotN (k : ℕ) (g : LGate n m) : LGate n m := LGate.rotate^[k] g

lemma rotN_succ (k : ℕ) (g : LGate n m) : g.rotN (k + 1) = (g.rotN k).rotate :=
  Function.iterate_succ_apply' _ _ _

@[simp] lemma rotate_inp (g : LGate n m) (i : Fin n) : g.rotate.inp i = (g.inp i).rotate := rfl
@[simp] lemma rotate_out (g : LGate n m) (j : Fin m) : g.rotate.out j = (g.out j).rotate := rfl
@[simp] lemma rotate_tight (g : LGate n m) : g.rotate.tight = rotBoxes g.tight := rfl
@[simp] lemma rotate_procs (g : LGate n m) : g.rotate.procs = rotBoxes g.procs := rfl

lemma rotN_inp (k : ℕ) (g : LGate n m) (i : Fin n) : (g.rotN k).inp i = (g.inp i).rotN k :=
  Function.Semiconj.iterate_right (f := fun g : LGate n m => g.inp i) (fun g => rotate_inp g i) k g

lemma rotN_out (k : ℕ) (g : LGate n m) (j : Fin m) : (g.rotN k).out j = (g.out j).rotN k :=
  Function.Semiconj.iterate_right (f := fun g : LGate n m => g.out j) (fun g => rotate_out g j) k g

lemma rotN_tight (k : ℕ) (g : LGate n m) : (g.rotN k).tight = rotBoxes^[k] g.tight :=
  Function.Semiconj.iterate_right (f := LGate.tight) rotate_tight k g

lemma rotN_procs (k : ℕ) (g : LGate n m) : (g.rotN k).procs = rotBoxes^[k] g.procs :=
  Function.Semiconj.iterate_right (f := LGate.procs) rotate_procs k g

/-- **A cover, turned `k` times.** -/
lemma Covered.rotN (k : ℕ) {bs E : List BoundingBox} (h : Covered bs E) :
    Covered (rotBoxes^[k] bs) (E.map (·.rotN k)) := by
  induction k with
  | zero => simpa [BoundingBox.rotN] using h
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show E.map (·.rotN (k + 1)) = rotBoxes (E.map (·.rotN k)) by
        simp [rotBoxes, BoundingBox.rotN_succ]]
    exact Covered.rotate ih

end LGate
