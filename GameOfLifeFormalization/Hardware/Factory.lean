import GameOfLifeFormalization.Hardware.RegisterTable

/-!
# The register glider factory

Kit tiles keep a ship's position class (port cell corrected per heading, mod 2) and its phase
(lag less two for a vertical heading, mod 4); so the bus feeds one class, and no clean
glider-making collision of two such ships exists. A factory therefore takes one *gated* ship (the
bus's class) and two *clock* ships (always present, the class one column over), all three at
phase 2: with the gated ship they make one south-east glider; without it, clock and cleaner
annihilate. Kind `false`: gated north, clock west, east cleaner; kind `true`: gated north, clock
south, west cleaner. The kinds use lanes and stages of opposite parity (`ZoneCore.Geo.σf`).

A ship's arrival time, mod 8, is fixed by its port (the skewers move it by multiples of 8), and it
depends on the glider's lane mod 4. So each kind also comes *early*: the same run four generations
on, every ship two cells further and the glider one step further. A variant `v` is a kind and
whether it is early. Each variant has `cert` (all three ships: the glider at `corner v`) and
`cert_idle` (clock ships: nothing), both in 160 generations; `offset` places a factory's glider on
any lane and stage.
-/

open Register RegisterTable

namespace Factory

/-- A factory variant: its kind, and whether it is early. -/
abbrev Var := Bool × Bool

/-- The ships of a factory of kind `b`: `0` gated, `1` clock, `2` cleaner. -/
def base : Bool → Fin 3 → Port
  | false => ![⟨.north, (77, -13), 0⟩, ⟨.west, (0, 74), 2⟩, ⟨.east, (-9, -87), 2⟩]
  | true => ![⟨.north, (69, 0), 0⟩, ⟨.south, (-86, 0), 0⟩, ⟨.west, (-6, 77), 2⟩]

/-- The ships of variant `v`: an early factory's are four generations on. -/
def ports (v : Var) (j : Fin 3) : Port := if v.2 then (base v.1 j).later 4 else base v.1 j

/-- The two clock ships: what a factory gets when its command is absent. -/
def idle (v : Var) : GameState := (ports v 1).ship ∪ (ports v 2).ship

/-- All three ships: what a factory gets when its command is present. -/
def ships (v : Var) : GameState := (ports v 0).ship ∪ idle v

/-- Where the glider of kind `b` is after the run (`gpos L s = (s, s + L)`). -/
def corner₀ : Bool → ℤ × ℤ
  | false => (-4, -10)
  | true => (-5, 3)

/-- Where the glider of variant `v` is after the run: one step further if early. -/
def corner (v : Var) : ℤ × ℤ := if v.2 then corner₀ v.1 + (1, 1) else corner₀ v.1

/-- The region of both runs of a kind, early or not. -/
def box (v : Var) : BoundingBox := match v.1 with
  | false => ⟨-11, 79, -88, 75⟩
  | true => ⟨-88, 71, -6, 78⟩

/-- **The factory certificate**, for every variant. -/
theorem cert (v : Var) :
    StaysIn (ships v) [box v] 160 ∧ step^[160] (ships v) = tr glider (corner v) := by
  obtain ⟨b, e⟩ := v
  cases b <;> cases e <;>
    exact certifyBV _ _ 160 _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- **The idle certificate**: the clock ships alone annihilate. -/
theorem cert_idle (v : Var) : StaysIn (idle v) [box v] 160 ∧ step^[160] (idle v) = ∅ := by
  obtain ⟨b, e⟩ := v
  cases b <;> cases e <;>
    exact certifyBV _ _ 160 _ (by simp (disch := decide) only [bitcert]; decide +kernel)

/-- The stage shift of a variant: kind `false` one stage upstream, early one more. -/
def shift (v : Var) : ℤ := (if v.1 then 0 else 1) + (if v.2 then 1 else 0)

lemma shift_bounds (v : Var) : 0 ≤ shift v ∧ shift v ≤ 2 := by
  obtain ⟨b, e⟩ := v; cases b <;> cases e <;> decide

/-- The factory of variant `v` placed so that its glider is on lane `L` at stage `σ`. -/
def offset (v : Var) (L σ : ℤ) : ℤ × ℤ := (σ - (corner v).1, σ + L - (corner v).2)

lemma offset_corner (v : Var) (L σ : ℤ) : corner v + offset v L σ = gpos L σ := by
  ext <;> simp only [offset, gpos, Prod.fst_add, Prod.snd_add] <;> ring

/-- Every box, relative to the glider: rows `-84..83`, columns `-79..85` around `corner`. -/
lemma box_rel (v : Var) :
    -84 ≤ (box v).xMin - (corner v).1 ∧ (box v).xMax - (corner v).1 ≤ 83 ∧
      -79 ≤ (box v).yMin - (corner v).2 ∧ (box v).yMax - (corner v).2 ≤ 85 := by
  obtain ⟨b, e⟩ := v; cases b <;> cases e <;> decide

end Factory
