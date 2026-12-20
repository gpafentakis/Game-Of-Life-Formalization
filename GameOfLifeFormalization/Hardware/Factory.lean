import GameOfLifeFormalization.Hardware.RegisterTable

/-!
# The register glider factory

Kit tiles keep a ship's position class (port cell corrected per heading, mod 2) and lag parity; so
the bus feeds one class at even lag, and every clean glider-making collision of two such ships
leaves debris. A factory therefore takes
one *gated* ship (even lag) and two *clock* ships (odd lag, always present): gated + clock make a
south-east glider and a block that the cleaner deletes; without the gated ship, clock and cleaner
annihilate. Kind `false`: gated west, clock north, south cleaner; kind `true`: gated north, clock
west, east cleaner. The kinds use lanes and stages of opposite parity (`ZoneCore.Geo.σf`). Each kind has `cert` (all three ships: the glider at
`corner b`) and `cert_idle` (clock ships: nothing), both in 160 generations; `offset` places a factory's glider on any lane and stage.
-/

open Register RegisterTable

namespace Factory

/-- The ships of a factory of kind `b`: `0` gated, `1` clock, `2` cleaner. -/
def ports : Bool → Fin 3 → Port
  | false => ![⟨.west, (5, 32), 2⟩, ⟨.north, (34, 0), 3⟩, ⟨.south, (-53, 3), 3⟩]
  | true => ![⟨.north, (32, 0), 2⟩, ⟨.west, (5, 32), 3⟩, ⟨.east, (0, -53), 3⟩]

/-- The two clock ships: what a factory gets when its command is absent. -/
def idle (b : Bool) : GameState := (ports b 1).ship ∪ (ports b 2).ship

/-- All three ships: what a factory gets when its command is present. -/
def ships (b : Bool) : GameState := (ports b 0).ship ∪ idle b

/-- Where the glider is after the run (`gpos L s = (s, s + L)`). -/
def corner : Bool → ℤ × ℤ
  | false => (6, 0)
  | true => (1, 6)

/-- The region of both runs. -/
def box : Bool → BoundingBox
  | false => ⟨-53, 34, -8, 33⟩
  | true => ⟨-7, 33, -53, 32⟩

/-- **The factory certificate**, for both kinds. -/
theorem cert (b : Bool) :
    StaysIn (ships b) [box b] 160 ∧ step^[160] (ships b) = tr glider (corner b) := by
  cases b <;> exact certifyBV _ _ 160 _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- **The idle certificate**: the clock ships alone annihilate. -/
theorem cert_idle (b : Bool) : StaysIn (idle b) [box b] 160 ∧ step^[160] (idle b) = ∅ := by
  cases b <;> exact certifyBV _ _ 160 _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- The factory of kind `b` placed so that its glider is on lane `L` at stage `σ`. -/
def offset (b : Bool) (L σ : ℤ) : ℤ × ℤ := (σ - (corner b).1, σ + L - (corner b).2)

lemma offset_corner (b : Bool) (L σ : ℤ) : corner b + offset b L σ = gpos L σ := by
  cases b <;> simp only [offset, corner, gpos, Prod.mk_add_mk, Prod.mk.injEq] <;>
    constructor <;> ring

/-- Both boxes, relative to the glider: rows `-59..32`, columns `-59..33` around `corner`. -/
lemma box_rel (b : Bool) :
    -59 ≤ (box b).xMin - (corner b).1 ∧ (box b).xMax - (corner b).1 ≤ 32 ∧
      -59 ≤ (box b).yMin - (corner b).2 ∧ (box b).yMax - (corner b).2 ≤ 33 := by
  cases b <;> decide

end Factory
