import GameOfLifeFormalization.Hardware.Circuit

/-!
# Mirror images of gates

Life is symmetric under every lattice map that permutes the eight neighbour
offsets (`step_image_of`). For the mirror `(i, j) ↦ (-i, j)` this gives
`LGate.reflect`. It turns a left-turning tile into a right-turning one, and a
fork whose copy leaves north into one whose copy leaves south.

A mirrored LWSS is an LWSS two generations later (`LWSSDir_reflect`), so a
mirrored port has its lag moved on by `2`.
-/

def mirrorPt (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, p.2)

lemma mirrorPt_mirrorPt (p : ℤ × ℤ) : mirrorPt (mirrorPt p) = p := by simp [mirrorPt]

lemma mirrorPt_add (p q : ℤ × ℤ) : mirrorPt (p + q) = mirrorPt p + mirrorPt q := by
  simp only [mirrorPt, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]

lemma iterate_step_refl (s : GameState) (k : ℕ) :
    step^[k] (s.image mirrorPt) = (step^[k] s).image mirrorPt :=
  step_image_lin _ _ mirrorPt_mirrorPt mirrorPt_mirrorPt mirrorPt_add (by decide) s k

/-- The heading after the mirror. -/
def Direction.mirror : Direction → Direction
  | .east => .east | .north => .south | .west => .west | .south => .north

/-- Where the mirrored LWSS sits, two generations on. -/
def Direction.mirrorShift : Direction → ℤ × ℤ
  | .east => (-4, -1) | .north => (-1, 4) | .west => (4, 1) | .south => (1, -4)

/-- A mirrored LWSS is an LWSS two generations later: computed once for the east-bound
    ship, and carried to the others by the rotations, which commute with the mirror. -/
lemma LWSSDir_reflect (d : Direction) :
    (LWSSDir d).image mirrorPt = step^[2] ((LWSSDir d.mirror).image (· + d.mirrorShift)) := by
  have east : LWSSOnly.image mirrorPt = step^[2] (LWSSOnly.image (· + (-4, -1))) := by
    decide +kernel
  have h : (LWSSOnly.image (· + (-4, -1))).image d.mirror.rot
      = (LWSSOnly.image d.mirror.rot).image (· + d.mirrorShift) := by
    simp only [Finset.image_image, show d.mirrorShift = d.mirror.rot (-4, -1) by cases d <;> rfl]
    exact Finset.image_congr fun q _ => by cases d <;> simp [Direction.mirror, Direction.rot, add_comm]
  have hc : mirrorPt ∘ d.rot = d.mirror.rot ∘ mirrorPt := funext fun p => by
    cases d <;> simp [mirrorPt, Direction.rot, Direction.mirror]
  rw [LWSSDir, LWSSDir, Finset.image_image, hc, ← Finset.image_image, east, ← iterate_step_dir, h]

/-- A port after the mirror. -/
def Port.reflect (p : Port) : Port :=
  (⟨p.dir.mirror, mirrorPt p.phase + p.dir.mirrorShift, p.lag⟩ : Port).later 2

lemma Port.ship_reflect (p : Port) : p.reflect.ship = p.ship.image mirrorPt := by
  have key : step^[2] ((LWSSDir p.dir.mirror).image (· + (mirrorPt p.phase + p.dir.mirrorShift)))
      = ((LWSSDir p.dir).image (· + p.phase)).image mirrorPt := by
    have h : (LWSSDir p.dir.mirror).image (· + (mirrorPt p.phase + p.dir.mirrorShift))
        = ((LWSSDir p.dir.mirror).image (· + p.dir.mirrorShift)).image (· + mirrorPt p.phase) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro q _
      simp only [Function.comp_apply]
      abel
    rw [h, iterate_step_translate, ← LWSSDir_reflect, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro q _
    simp only [Function.comp_apply, mirrorPt_add]
  rw [Port.reflect, Port.ship_later]
  simp only [Port.ship]
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, key,
    iterate_step_refl]

/-- The mirror image of a box. -/
def BoundingBox.reflect (b : BoundingBox) : BoundingBox := ⟨-b.xMax, -b.xMin, b.yMin, b.yMax⟩

lemma inBox_reflect {b : BoundingBox} {p : ℤ × ℤ} (h : InBox b p) : InBox b.reflect (mirrorPt p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [InBox, BoundingBox.reflect, mirrorPt]
  omega

/-- The mirror as a lattice symmetry. -/
def LatticeMap.refl : LatticeMap :=
  ⟨mirrorPt, iterate_step_refl, Port.reflect, Port.ship_reflect, BoundingBox.reflect, inBox_reflect⟩

namespace LGate

variable {n m : ℕ}

/-- The mirror image of a gate: same truth table and latency. -/
def reflect (g : LGate n m) : LGate n m := g.map LatticeMap.refl

end LGate
