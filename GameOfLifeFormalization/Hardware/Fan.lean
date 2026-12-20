import GameOfLifeFormalization.Hardware.OddTree

noncomputable section

/-!
# The fan

48 lanes of latency `2 Lg` in the middle stage's order: lanes `15 z + j` (`j < 14`), the gated lanes
of zone `z`, east from `(408 (base z + gm j), xo)` (lag 2) to the cut `xo + Lg`; lane `15 z + 14`,
the token, from `A_z` (lag 1) south, `SE` onto row `τ_z = 408 base z − 420`, east; lanes `45 + z`,
the token's return, north from `B_z` (lag 3) for `Lg / 2` periods.
-/

set_option linter.unusedVariables false

namespace Fan

open LGate LGate.Piece Loop Route OddTree.Geo

variable (G : TokenReturn.Geo)

namespace Geo

def base (z : ℕ) : ℕ := 5 + 110 * z
def zz (z : Fin 3) : ℤ := ((z : ℕ) : ℤ)
/-- The row of zone `z`'s token on the cut. -/
def tau (z : Fin 3) : ℤ := 1620 + Frame.zonePitch * zz z
lemma half_ok (G : TokenReturn.Geo) : Kit.ships ≤ G.Lg / 2 ∧ Kit.ships ∣ G.Lg / 2 := by
  have := G.hLg'; obtain ⟨t, ht⟩ := G.hLg
  exact ⟨by (simp only [consts] at *; omega), ⟨t, by (simp only [consts] at *; omega)⟩⟩

def kLegs (G : TokenReturn.Geo) (z : Fin 3) : List Polyline.Leg := [⟨.SE, (tau z, xc G z)⟩]
def kp₀ (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.south, (Az z, xc G z), 0⟩
def kF (G : TokenReturn.Geo) (z : Fin 3) : Port := ⟨.east, (tau z, G.xo + G.Lg - 30), 0⟩

/-- The token's corner tile: `SE` at the row `τ_z`. -/
def kT (G : TokenReturn.Geo) (z : Fin 3) : List BoundingBox :=
  Polyline.tiles (Polyline.ray (kF G z)) (kLegs G z)

end Geo

open Geo

attribute [layout] kT kLegs kp₀ kF turnA_T turnA_P turnA_inp turnA_out tau Geo.zz OddTree.Geo.zz

variable (z : Fin 3)

/-- The token route's envelope: the descent, the turn and the run east. -/
def tokE : List BoundingBox :=
  [⟨Az z - 3, tau z - 30, xc G z - 6, xc G z + 6⟩,
   ⟨tau z - 150, tau z + 80, xc G z - 80, G.xo + G.Lg + 10⟩]

/-- **The token's route at lag 0**, by the polyline theorem. -/
theorem kSpec : LaneSpec (kp₀ G z) ⟨.east, (tau z, G.xo + G.Lg), 0⟩ (2 * G.Lg) (kT G z)
    (tokE G z) :=
  Polyline.laneSpec (Polyline.ray (kF G z)) _ (kLegs G z) (by layout_close [tokE])

/-- **The token's route**, at lag 1. -/
theorem tokSpec : LaneSpec ⟨.south, (Az z, xc G z), 1⟩ ⟨.east, (tau z, G.xo + G.Lg), 1⟩
    (2 * G.Lg) (kT G z) (tokE G z) :=
  (kSpec G z).delay 1 (by layout_close [tokE]) (by layout_close [tokE])

def tok : Piece := (tokSpec G z).piece

lemma tok_T : Covered (tok G z).T (kT G z) := (tokSpec G z).T

/-- The row index of the zone's gated input `j` (`ZoneModule.inPort`): inputs `0, …, 12`
    run upward from row `12`, input `13` is the lowest. -/
def gm (j : ℕ) : ℕ := 12 - j + 13 * (j / 13)

/-- Gated lane `m` of zone `z`. -/
def gated (z m : ℕ) : Piece :=
  Piece.ray ⟨.east, (408 * ((base z + m : ℕ) : ℤ), G.xo), 2⟩ (G.Lg / 2) (half_ok G).1 (half_ok G).2

/-- The return of zone `z`'s token. -/
def tret : Piece := Piece.ray ⟨.north, (Bz z, G.xt z), 3⟩ (G.Lg / 2) (half_ok G).1 (half_ok G).2

/-- Lane `i` of the fan. -/
def lane (i : Fin 48) : Piece :=
  if h : (i : ℕ) < 45 then
    if (i : ℕ) % 15 < 14 then gated G ((i : ℕ) / 15) (gm ((i : ℕ) % 15))
    else tok G ⟨(i : ℕ) / 15, by omega⟩
  else tret G ⟨(i : ℕ) - 45, by omega⟩

/-- Envelope of lane `i`. -/
def E (i : Fin 48) : List BoundingBox :=
  if h : (i : ℕ) < 45 then
    if (i : ℕ) % 15 < 14 then (gated G ((i : ℕ) / 15) (gm ((i : ℕ) % 15))).P
    else tokE G ⟨(i : ℕ) / 15, by omega⟩
  else (tret G ⟨(i : ℕ) - 45, by omega⟩).P

lemma lane_latency (i : Fin 48) : (lane G i).g.latency = 2 * G.Lg := by
  unfold lane; split
  · split
    · simp only [gated, Piece.ray_latency]; layout_close
    · exact (tokSpec G _).latency
  · simp only [tret, Piece.ray_latency]; layout_close

lemma lane_cov (i : Fin 48) :
    Covered (lane G i).g.tight (E G i) ∧ Covered (lane G i).g.procs (E G i) := by
  unfold lane E; split
  · split
    · exact ⟨(gated G _ _).hT.trans (fun b hb => by simp [gated] at hb), (gated G _ _).hP⟩
    · exact ⟨(tok G _).hT.trans ((tok_T G _).trans (by layout_close [tokE])),
        (tok G _).hP.trans (tokSpec G _).P⟩
  · exact ⟨(tret G _).hT.trans (fun b hb => by simp [tret] at hb), (tret G _).hP⟩

lemma E_sep (i j : Fin 48) (h : i < j) : BoxesSep (E G i) (E G j) := by
  unfold E
  split_ifs <;> simp only [gated, tret, tokE, tau, Geo.zz, Az, Bz, xc, base, gm, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat] <;> layout_close

/-- **The fan.** -/
def bus : {g : LGate 48 48 // IsBus (fun i => (lane G i).g) (fun i => (lane G i).T) (E G)
    (2 * G.Lg) g} :=
  lanes 48 (fun i => (lane G i).g) (fun i => (lane G i).T) (E G) (2 * G.Lg) (lane_latency G)
    (fun i => (lane G i).hfn) (fun i => (lane G i).hper) (lane_cov G) (fun i => (lane G i).hT)
    (E_sep G)

end Fan
