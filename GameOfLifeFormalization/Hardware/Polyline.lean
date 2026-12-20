import GameOfLifeFormalization.Hardware.Turns
import GameOfLifeFormalization.Hardware.Wrap
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Routes from polylines

A one-lane route is a rectilinear polyline: a start port, corners (a turn type `t` and the vertex
`V` where its lines meet), an end port. **Every polyline with even legs and enough clearance is a
route** (`route_exists`, by induction from the end, `suffix_exists`): each turn's delay is the
unique `a ∈ [0, 14]` making the next wire `0 mod 30` and is never named; the latency `60 + 2 base₀ +
sufLat` is a closed formula in the vertices; the only closing condition is that the legs sum to `0
mod 30`; bodies lie in the vertices' tiles (`tiles`), work in their work boxes and segments
(`workL`), and clearance is a list of box separations (`OK`). `laneSpec` and `LaneSpec.delay`
package it.
-/

namespace Loop

lemma ex_cons {p : BoundingBox → Prop} {a : BoundingBox} {l : List BoundingBox} :
    (∃ x ∈ a :: l, p x) ↔ p a ∨ ∃ x ∈ l, p x := by simp
lemma bs_nil_l {bs : List BoundingBox} : BoxesSep [] bs ↔ True :=
  ⟨fun _ => trivial, fun _ _ ha => absurd ha List.not_mem_nil⟩
lemma bs_nil_r {as : List BoundingBox} : BoxesSep as [] ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hb => absurd hb List.not_mem_nil⟩
lemma bs_cons_l {a : BoundingBox} {as bs : List BoundingBox} :
    BoxesSep (a :: as) bs ↔ (∀ b ∈ bs, BoxSep a b) ∧ BoxesSep as bs := by
  simp [BoxesSep]
lemma bs_append_l {as as' bs : List BoundingBox} :
    BoxesSep (as ++ as') bs ↔ BoxesSep as bs ∧ BoxesSep as' bs := by
  simp only [BoxesSep, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨h₁, h₂⟩ a (ha | ha); exacts [h₁ a ha, h₂ a ha]

end Loop

open LGate LGate.Piece in
/-- **What a one-lane layout module provides**, and nothing of how: a piece from `p` to `q`
    of latency `L` whose bodies lie in the tile region `RT` and whose work lies in `RP`.
    A module proves its spec once (here usually by `Polyline.route_exists`); its users take
    the piece by `LaneSpec.piece` and see only the five facts. -/
structure LaneSpec (p q : Port) (L : ℕ) (RT RP : List BoundingBox) : Prop where
  ex : ∃ a : Piece, a.g.inp 0 = p ∧ a.g.out 0 = q ∧ a.g.latency = L ∧
    Covered a.T RT ∧ Covered a.P RP

namespace LaneSpec

open LGate LGate.Piece

variable {p q : Port} {L : ℕ} {RT RP : List BoundingBox} (h : LaneSpec p q L RT RP)

/-- Some piece with the spec. -/
noncomputable def piece : Piece := Classical.choose h.ex

lemma inp : h.piece.g.inp 0 = p := (Classical.choose_spec h.ex).1
lemma out : h.piece.g.out 0 = q := (Classical.choose_spec h.ex).2.1
lemma latency : h.piece.g.latency = L := (Classical.choose_spec h.ex).2.2.1
lemma T : Covered h.piece.T RT := (Classical.choose_spec h.ex).2.2.2.1
lemma P : Covered h.piece.P RP := (Classical.choose_spec h.ex).2.2.2.2

end LaneSpec

namespace Polyline

/-- East and west are horizontal. -/
def horiz : Direction → Bool
  | .east | .west => true
  | _ => false

open LGate LGate.Piece Route

/-- The coordinate across the heading: the row of a horizontal lane, the column of a vertical. -/
def lat (p : Port) : ℤ :=
  match p.dir with
  | .east | .west => p.phase.1
  | .north | .south => p.phase.2

/-- The coordinate along the heading, increasing forward. -/
def alg (p : Port) : ℤ :=
  match p.dir with
  | .east => p.phase.2
  | .west => -p.phase.2
  | .north => -p.phase.1
  | .south => p.phase.1

@[simp] lemma advance_dir (p : Port) (M : ℕ) : (p.advance M).dir = p.dir := rfl
@[simp] lemma advance_lag (p : Port) (M : ℕ) : (p.advance M).lag = p.lag := rfl

lemma lat_advance (p : Port) (M : ℕ) : lat (p.advance M) = lat p := by
  obtain ⟨d, ⟨r, c⟩, l⟩ := p
  cases d <;> simp [lat, Port.advance, Direction.delta]

lemma alg_advance (p : Port) (M : ℕ) : alg (p.advance M) = alg p + 2 * M := by
  obtain ⟨d, ⟨r, c⟩, l⟩ := p
  cases d <;> simp [alg, Port.advance, Direction.delta] <;> ring

/-- Two ports on one lane: `q` is `M` periods ahead of `p`. -/
lemma advance_eq {p q : Port} (M : ℕ) (hd : p.dir = q.dir) (hl : p.lag = q.lag)
    (hlat : lat p = lat q) (hal : alg q = alg p + 2 * M) : p.advance M = q := by
  obtain ⟨d, ⟨r, c⟩, l⟩ := p
  obtain ⟨d', ⟨r', c'⟩, l'⟩ := q
  simp only at hd hl
  subst hd hl
  cases d <;> simp only [lat, alg] at hlat hal <;>
    simp only [Port.advance, Direction.delta, Port.mk.injEq, Prod.mk_add_mk, Prod.smul_mk,
      smul_eq_mul, Prod.mk.injEq, true_and, and_true] <;> omega

/-- The corridor of a port advanced by `a`, for `M` periods, lies in the corridor of the port
    for `N ≥ a + M` periods. -/
lemma corridor_advance_sub (p : Port) (a M N : ℕ) (h : a + M ≤ N) :
    ((p.advance a).corridor M).Sub (p.corridor N) := by
  obtain ⟨d, ⟨r, c⟩, l⟩ := p
  cases d <;>
    simp only [Port.advance, Port.corridor, ShipBox, Direction.delta, Prod.mk_add_mk, Prod.smul_mk,
      smul_eq_mul, BoundingBox.Sub] <;> omega

lemma subr (b : BoundingBox) : b.Sub b := by unfold BoundingBox.Sub; omega

/-- A corner: a turn and its vertex (input line, output line). -/
structure Leg where
  t : Turn
  V : ℤ × ℤ

/-- Where a turn's vertex sits in the tile's own frame (delay 0). -/
def off (t : Turn) : ℤ × ℤ :=
  if Polyline.horiz (turnIn t).dir then ((turnIn t).phase.1, (turnOut t).phase.2)
  else ((turnOut t).phase.1, (turnIn t).phase.2)

/-- The translation that puts the tile of `s` on its vertex. -/
def Leg.T (s : Leg) : ℤ × ℤ := s.V - off s.t

/-- The input port of the placed turn with delay `a`. -/
def Leg.inP (s : Leg) (a : ℕ) : Port := ((turnIn s.t).advance a).translate s.T
/-- The output port of the placed turn with delay `a`. -/
def Leg.outP (s : Leg) (a : ℕ) : Port := ((turnOut s.t).advance a).translate s.T

/-- The bodies of the placed turn, every delay `a < 15`. -/
def Leg.tile (s : Leg) : BoundingBox := (turnT s.t).translate s.T
/-- The work of the placed turn, every delay `a < 15`. -/
def Leg.work (s : Leg) : BoundingBox := (turnP s.t).translate s.T

/-- The placed turn with delay `a`. -/
def Leg.piece (s : Leg) (a : ℕ) (ha : a < Kit.ships) : Piece := (turnA s.t a ha).translate s.T

lemma Leg.piece_inp (s : Leg) (a ha) : (s.piece a ha).g.inp 0 = s.inP a := by
  simp only [Leg.piece, Piece.translate_g, LGate.translate_inp, turnA_inp, Leg.inP]
lemma Leg.piece_out (s : Leg) (a ha) : (s.piece a ha).g.out 0 = s.outP a := by
  simp only [Leg.piece, Piece.translate_g, LGate.translate_out, turnA_out, Leg.outP]
lemma Leg.piece_latency (s : Leg) (a ha) : (s.piece a ha).g.latency = Kit.latency := turnA_latency _ _ _

lemma Leg.outP_advance (s : Leg) (a : ℕ) : s.outP a = (s.outP 0).advance a := by
  simp only [Leg.outP, Port.translate, Port.advance, Nat.cast_zero, zero_smul, add_zero,
    Port.mk.injEq, true_and, and_true]
  abel

lemma Leg.inP_advance (s : Leg) (a : ℕ) : s.inP a = (s.inP 0).advance a := by
  simp only [Leg.inP, Port.translate, Port.advance, Nat.cast_zero, zero_smul, add_zero,
    Port.mk.injEq, true_and, and_true]
  abel

/-- The usual tail: a ray of 15 periods from `F` (to `F.advance 15`). -/
def ray (F : Port) : Piece := Piece.ray F 15 le_rfl (dvd_refl Kit.ships)

@[simp] lemma ray_inp (F : Port) : (ray F).g.inp 0 = F := rfl
@[simp] lemma ray_out (F : Port) : (ray F).g.out 0 = F.advance Kit.ships := rfl
@[simp] lemma ray_T (F : Port) : (ray F).T = [] := rfl
@[simp] lemma ray_P (F : Port) : (ray F).P = [F.corridor Kit.ships] := rfl
@[simp] lemma ray_latency (F : Port) : (ray F).g.latency = 60 := rfl

variable (E : Piece)

/-- What follows a corner at delay 0: the next corner's input, or the tail's input. -/
def nxt0 : List Leg → Port
  | [] => E.g.inp 0
  | s :: _ => s.inP 0

/-- The leg after corner `s`: from its output (delay 0) to what follows (delay 0), in cells. -/
def base (s : Leg) (r : List Leg) : ℤ := alg (nxt0 E r) - alg (s.outP 0)

/-- The input of the route of a suffix (its first turn at its delay). -/
def sufIn : List Leg → Port
  | [] => E.g.inp 0
  | s :: r => s.inP ((((alg (sufIn r) - alg (s.outP 0)) / 2) % 15).toNat)

/-- The delay of the first turn of a suffix (0 for the bare tail). -/
def fd : List Leg → ℕ
  | [] => 0
  | s :: r => (((alg (sufIn E r) - alg (s.outP 0)) / 2) % 15).toNat

lemma sufIn_cons (s : Leg) (r : List Leg) : sufIn E (s :: r) = s.inP (fd E (s :: r)) := rfl

/-- The slack of a segment box: the most the next corner's delay can be (none at the tail). -/
def sl : List Leg → ℕ
  | [] => 0
  | _ :: _ => 14

/-- The segment box of the leg after corner `s`: from its output at delay 0 past the next
    input at any delay, so it holds that leg's wire, whatever the delays. -/
def seg (s : Leg) (r : List Leg) : BoundingBox :=
  (s.outP 0).corridor ((base E s r / 2).toNat + sl r)

/-- The bodies of a suffix: the corner tiles and the tail's bodies. -/
def tiles : List Leg → List BoundingBox
  | [] => E.T
  | s :: r => s.tile :: tiles r

/-- The work of a suffix. -/
def workL : List Leg → List BoundingBox
  | [] => E.T ++ E.P
  | s :: r => s.work :: s.tile :: seg E s r :: workL r

/-- The latency of a suffix, delays removed. -/
def sufLat : List Leg → ℤ
  | [] => E.g.latency
  | s :: r => Kit.latency + 2 * base E s r + sufLat r

/-- The legs of a suffix, summed. -/
def sumBase : List Leg → ℤ
  | [] => 0
  | s :: r => base E s r + sumBase r

/-- **Clearance of a suffix.** Each corner's leg is even and at least 30 cells long, lies on
    the lines of its neighbours, and its tile, work and segment boxes are clear of everything
    after it. -/
def OK : List Leg → Prop
  | [] => True
  | s :: r =>
    (s.outP 0).dir = (nxt0 E r).dir ∧ (nxt0 E r).lag = 0 ∧ (s.outP 0).lag = 0 ∧
    lat (s.outP 0) = lat (nxt0 E r) ∧ 2 ∣ base E s r ∧ Kit.pitch ≤ base E s r ∧
    BoxesSep [s.tile] (tiles E r) ∧ BoxesSep [s.work] (tiles E r) ∧
    BoxesSep [s.tile] (workL E r) ∧
    BoxesSep [s.tile] [seg E s r] ∧ BoxesSep [seg E s r] (tiles E r) ∧ OK r

lemma tiles_workL : ∀ l : List Leg, Covered (tiles E l) (workL E l)
  | [] => fun b hb => ⟨b, List.mem_append_left _ hb, subr _⟩
  | s :: r => by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp [workL], subr _⟩
    · obtain ⟨e, he, hs⟩ := tiles_workL r b hb
      exact ⟨e, by simp [workL, he], hs⟩

/-- The input of a suffix lies on the line of its first corner, at the right heading. -/
lemma sufIn_eq (l : List Leg) : sufIn E l = (nxt0 E l).advance (fd E l) := by
  cases l with
  | nil => simp [sufIn, nxt0, fd, Port.advance]
  | cons s r => rw [sufIn_cons, nxt0, Leg.inP_advance]

lemma alg_sufIn (l : List Leg) : alg (sufIn E l) = alg (nxt0 E l) + 2 * fd E l := by
  rw [sufIn_eq, alg_advance]

/-- The first delay is below 15 and closes the wire before it mod 30. -/
lemma fd_lt (l : List Leg) : fd E l < Kit.ships := by
  cases l with
  | nil => simp [fd]
  | cons s r => simp only [fd]; (simp only [consts] at *; omega)

lemma fd_le_sl (l : List Leg) : fd E l ≤ sl l := by
  cases l with
  | nil => simp [fd, sl]
  | cons s r => have := fd_lt E (s :: r); simp only [sl]; (simp only [consts] at *; omega)

/-- **The delays telescope**: twice the first delay is the sum of the legs, mod 30. -/
lemma fd_mod : ∀ l : List Leg, OK E l → (2 * (fd E l : ℤ)) % Kit.pitch = sumBase E l % Kit.pitch
  | [], _ => by simp [fd, sumBase]
  | s :: r, h => by
    have ih := fd_mod r h.2.2.2.2.2.2.2.2.2.2.2
    have he := h.2.2.2.2.1
    have hb : alg (sufIn E r) - alg (s.outP 0) = base E s r + 2 * fd E r := by
      rw [alg_sufIn]; unfold base; ring
    simp only [fd, sumBase]
    rw [hb]
    obtain ⟨k, hk⟩ := he
    (simp only [consts] at *; omega)

/-- **A joint on one lane.** `c` leaves at `p` on the lane that `b` enters at `q`, a multiple of
    30 cells ahead, and the wire between lies in `S`: `c`, the wire and `b` make one piece. -/
lemma join (c b : Piece) {p q : Port} (hp : c.g.out 0 = p) (hq : b.g.inp 0 = q)
    (hd : p.dir = q.dir) (hl : p.lag = q.lag) (hlat : lat p = lat q)
    (hw : 30 ∣ alg q - alg p) (hw0 : 0 < alg q - alg p) {S : BoundingBox}
    (hS : (p.corridor ((alg q - alg p) / 2).toNat).Sub S) {TE PE : List BoundingBox}
    (hbT : Covered b.T TE) (hbP : Covered b.P PE) (hTP : Covered TE PE)
    (h₁ : BoxesSep c.T TE) (h₂ : BoxesSep c.P TE) (h₃ : BoxesSep c.T PE) (h₄ : BoxesSep c.T [S])
    (h₅ : BoxesSep [S] TE) :
    ∃ d : Piece, d.g.inp 0 = c.g.inp 0 ∧ d.g.out 0 = b.g.out 0 ∧
      (d.g.latency : ℤ) = c.g.latency + 2 * (alg q - alg p) + b.g.latency ∧
      Covered d.T (c.T ++ TE) ∧ Covered d.P (c.P ++ c.T ++ S :: PE) := by
  subst hp hq
  obtain ⟨t, ht⟩ := hw
  have hS' : Covered [c.cor ((alg (b.g.inp 0) - alg (c.g.out 0)) / 2).toNat] [S] := by
    intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ⟨_, List.mem_singleton_self _, hS⟩
  refine ⟨c.cat _ b ⟨⟨t.toNat, by simp only [consts]; omega⟩, by omega,
    advance_eq _ hd hl hlat (by omega), BoxesSep.of_covered (Covered.refl _) hbT h₁,
    BoxesSep.of_covered (Covered.refl _) hbT h₂, BoxesSep.of_covered (Covered.refl _) hbP h₃,
    BoxesSep.of_covered (Covered.refl _) hS' h₄, BoxesSep.of_covered hS' hbT h₅⟩,
    rfl, rfl, by rw [cat_latency]; push_cast; omega, (Covered.refl _).left.append hbT.right, ?_⟩
  intro x hx
  simp only [cat_P, List.mem_append, List.mem_singleton] at hx
  rcases hx with (((h | h) | rfl) | h) | h
  iterate 2 exact ⟨x, by simp [h], subr _⟩
  · exact ⟨S, by simp, hS⟩
  · obtain ⟨e, he, hs⟩ := (hbT.trans hTP) x h; exact ⟨e, by simp [he], hs⟩
  · obtain ⟨e, he, hs⟩ := hbP x h; exact ⟨e, by simp [he], hs⟩

/-- **The route of a suffix exists**, entered at `sufIn`, leaving where the tail leaves. -/
theorem suffix_exists (hE : (E.g.inp 0).lag = 0) : ∀ l : List Leg, OK E l →
    ∃ b : Piece, b.g.inp 0 = sufIn E l ∧ b.g.out 0 = E.g.out 0 ∧
      (b.g.latency : ℤ) + 4 * fd E l = sufLat E l ∧ Covered b.T (tiles E l) ∧
      Covered b.P (workL E l)
  | [], _ => ⟨E, rfl, rfl, by simp [fd, sufLat], Covered.refl _,
      fun b hb => ⟨b, List.mem_append_right _ hb, subr _⟩⟩
  | s :: r, h => by
    obtain ⟨hd, hlag, hlag', hlat, he, h30, hTT, hPT, hTP, hTS, hST, hr⟩ := h
    obtain ⟨b, hbi, hbo, hbl, hbT, hbP⟩ := suffix_exists hE r hr
    have hb : alg (sufIn E r) - alg (s.outP 0) = base E s r + 2 * fd E r := by
      rw [alg_sufIn]; unfold base; ring
    have hamod : fd E (s :: r) = (((base E s r + 2 * fd E r) / 2) % 15).toNat := by
      show (((alg (sufIn E r) - alg (s.outP 0)) / 2) % 15).toNat = _
      rw [hb]
    have ha : fd E (s :: r) < 15 := fd_lt E _
    have hfr := fd_lt E r
    have hsl := fd_le_sl E r
    generalize hga : fd E (s :: r) = a at hamod ha
    have hwa : alg (sufIn E r) - alg (s.outP a) = base E s r + 2 * fd E r - 2 * a := by
      rw [Leg.outP_advance, alg_advance]; linarith
    obtain ⟨k, hk⟩ := he
    obtain ⟨d, hdi, hdo, hdl, hdT, hdP⟩ := join (s.piece a ha) b (Leg.piece_out ..) hbi
      (by rw [Leg.outP_advance, advance_dir, hd, sufIn_eq, advance_dir])
      (by rw [Leg.outP_advance, advance_lag, hlag', sufIn_eq, advance_lag, hlag])
      (by rw [Leg.outP_advance, lat_advance, hlat, sufIn_eq, lat_advance])
      (by rw [hwa]; exact ⟨(base E s r + 2 * fd E r - 2 * a) / 30, by omega⟩)
      (by rw [hwa]; (simp only [consts] at *; omega)) (S := seg E s r)
      (by rw [hwa, seg, Leg.outP_advance]; apply corridor_advance_sub; omega)
      hbT hbP (tiles_workL E r) hTT hPT hTP hTS hST
    refine ⟨d, by rw [hdi, Leg.piece_inp, sufIn_cons, hga], by rw [hdo, hbo], ?_, hdT, hdP⟩
    rw [hdl, Leg.piece_latency, hwa]; simp only [sufLat]; omega

/-- The first leg: from the end of the start ray (15 periods from `p`) to the first corner. -/
def base₀ (p : Port) (l : List Leg) : ℤ := alg (nxt0 E l) - alg (p.advance Kit.ships)

/-- The segment box of the first leg. -/
def seg₀ (p : Port) (l : List Leg) : BoundingBox :=
  (p.advance Kit.ships).corridor ((base₀ E p l / 2).toNat + sl l)

/-- **The start of a route.** -/
def Start (p : Port) (l : List Leg) : Prop :=
  p.dir = (nxt0 E l).dir ∧ p.lag = 0 ∧ (nxt0 E l).lag = 0 ∧ lat p = lat (nxt0 E l) ∧
    Kit.pitch ≤ base₀ E p l ∧ (base₀ E p l + sumBase E l) % Kit.pitch = 0 ∧
    BoxesSep [p.corridor Kit.ships] (tiles E l) ∧ BoxesSep [seg₀ E p l] (tiles E l)

/-- The work region of a route: the start corridor, the first segment, the corners' work. -/
def work (p : Port) (l : List Leg) : List BoundingBox := p.corridor Kit.ships :: seg₀ E p l :: workL E l

/-- What a route along the polyline is: its ends, its latency (no delay appears), its bodies
    in the corners' tiles, its work in the start corridor, the first segment and the rest. -/
def Spec (p : Port) (l : List Leg) (b : Piece) : Prop :=
  b.g.inp 0 = p ∧ b.g.out 0 = E.g.out 0 ∧
    (b.g.latency : ℤ) = 60 + 2 * base₀ E p l + sufLat E l ∧ Covered b.T (tiles E l) ∧
    Covered b.P (p.corridor Kit.ships :: seg₀ E p l :: workL E l)

/-- **Every clear polyline is a route.** -/
theorem route_exists (p : Port) (l : List Leg) (hE : (E.g.inp 0).lag = 0) (hs : Start E p l)
    (hl : OK E l) : ∃ b : Piece, Spec E p l b := by
  obtain ⟨hd, hlag, hlag0, hlat, h30, hmod, hcT, hsT⟩ := hs
  obtain ⟨b, hbi, hbo, hbl, hbT, hbP⟩ := suffix_exists E hE l hl
  have hfm := fd_mod E l hl
  have hfl := fd_le_sl E l
  have hwa : alg (sufIn E l) - alg (p.advance Kit.ships) = base₀ E p l + 2 * fd E l := by
    rw [alg_sufIn]; unfold base₀; ring
  obtain ⟨d, hdi, hdo, hdl, hdT, hdP⟩ := join (Piece.ray p Kit.ships le_rfl (dvd_refl _)) b
    (Piece.ray_out ..) hbi (by rw [advance_dir, hd, sufIn_eq, advance_dir])
    (by rw [advance_lag, hlag, sufIn_eq, advance_lag, hlag0])
    (by rw [lat_advance, hlat, sufIn_eq, lat_advance])
    (by rw [hwa]; exact ⟨(base₀ E p l + 2 * fd E l) / 30, by (simp only [consts] at *; omega)⟩)
    (by rw [hwa]; (simp only [consts] at *; omega)) (S := seg₀ E p l)
    (by
      rw [hwa, seg₀]
      simpa [Port.advance] using corridor_advance_sub (p.advance Kit.ships) 0
        ((base₀ E p l + 2 * fd E l) / 2).toNat ((base₀ E p l / 2).toNat + sl l) (by omega))
    hbT hbP (tiles_workL E l) (fun x hx => by simp at hx) hcT (fun x hx => by simp at hx)
    (fun x hx => by simp at hx) hsT
  refine ⟨d, by rw [hdi, Piece.ray_inp], by rw [hdo, hbo], ?_, hdT, hdP⟩
  rw [hdl, Piece.ray_latency, hwa]; (simp only [consts] at *; omega)

/-- A separation from a route's tiles gives one from its bodies. -/
lemma sep_of_cov {X T E : List BoundingBox} (hc : Covered T E) (h : BoxesSep X E) : BoxesSep X T :=
  BoxesSep.of_covered (Covered.refl X) hc h

/-- A property of boxes that holds for sub-boxes holds for the bodies, from the tiles. -/
lemma forall_of_cov {P : BoundingBox → Prop} {T E : List BoundingBox} (hc : Covered T E)
    (hmono : ∀ b e, b.Sub e → P e → P b) (h : ∀ e ∈ E, P e) : ∀ b ∈ T, P b := by
  intro b hb
  obtain ⟨e, he, hs⟩ := hc b hb
  exact hmono b e hs (h e he)

lemma Sub.translate {b e : BoundingBox} (h : b.Sub e) (d : ℤ × ℤ) :
    (b.translate d).Sub (e.translate d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [BoundingBox.Sub, BoundingBox.translate]
  omega

/-- **A clear polyline is a lane**: the route of the polyline theorem meets any spec whose
    out port and latency are the route's and whose regions cover its tiles and work. -/
theorem laneSpec (p : Port) (l : List Leg) {q : Port} {L : ℕ} {RT RP : List BoundingBox}
    (hP : Covered (work E p l) RP) (hE : (E.g.inp 0).lag = 0 := by rfl)
    (hs : Start E p l := by layout_close) (hl : OK E l := by layout_close)
    (hq : E.g.out 0 = q := by layout_close) (hL : 60 + 2 * base₀ E p l + sufLat E l = L := by
      layout_close) (hT : Covered (tiles E l) RT := by exact Covered.refl _) :
    LaneSpec p q L RT RP := by
  obtain ⟨b, hi, ho, hb, bT, bP⟩ := route_exists E p l hE hs hl
  exact ⟨b, hi, ho.trans hq, by omega, bT.trans hT, bP.trans hP⟩

/-- A delayed piece's work: its work, its bodies and its out corridor. -/
lemma delay_P_cov {p : Piece} {d : ℕ} {hd hi ho} {Pc Tc C : List BoundingBox} (hP : Covered p.P Pc)
    (hT : Covered p.T Tc) (h : Covered (Pc ++ Tc ++ [(p.g.out 0).corridor 1]) C) :
    Covered (p.delay d hd hi ho).P C := by
  change Covered (p.P ++ p.T ++ [(p.g.out 0).corridor 1]) C
  intro b hb
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with (hb | hb) | rfl
  · obtain ⟨e, he, hs⟩ := hP b hb
    obtain ⟨c, hc, hs'⟩ := h e (List.mem_append_left _ (List.mem_append_left _ he))
    exact ⟨c, hc, hs.trans hs'⟩
  · obtain ⟨e, he, hs⟩ := hT b hb
    obtain ⟨c, hc, hs'⟩ := h e (List.mem_append_left _ (List.mem_append_right _ he))
    exact ⟨c, hc, hs.trans hs'⟩
  · exact h _ (List.mem_append_right _ (List.mem_singleton_self _))

lemma later_of_lag {p : Port} {d : ℕ} (hp : p.lag = 0) (hd : d < 4) :
    p.later d = ⟨p.dir, p.phase, d⟩ := by
  obtain ⟨dir, ph, lag⟩ := p
  simp only at hp; subst hp
  simp [Port.later, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd]

/-- **A lane, `d` generations later**, from ends at lag 0 clear of its tiles. Its work region
    must hold its tiles and its out corridor. -/
theorem _root_.LaneSpec.delay {p q : Port} {L : ℕ} {RT RP : List BoundingBox}
    (h : LaneSpec p q L RT RP) (d : ℕ) (hTP : Covered RT RP) (hoP : Covered [q.corridor 1] RP)
    (hd : d < 4 := by norm_num) (hp : p.lag = 0 := by rfl) (hq : q.lag = 0 := by rfl)
    (hi : BoxesSep [p.corridor 1] RT := by layout_close)
    (ho : BoxesSep [q.corridor 1] RT := by layout_close) : LaneSpec ⟨p.dir, p.phase, d⟩ ⟨q.dir, q.phase, d⟩ L RT RP := by
  obtain ⟨a, hai, hao, hal, haT, haP⟩ := h.ex
  refine ⟨a.delay d hd.le (by rw [hai]; exact sep_of_cov haT hi) (by rw [hao]; exact sep_of_cov haT ho),
    ?_, ?_, hal, haT, delay_P_cov haP haT (by rw [hao]; exact ((Covered.refl _).append hTP).append hoP)⟩
  · rw [Piece.delay_inp, hai, later_of_lag hp hd]
  · rw [Piece.delay_out, hao, later_of_lag hq hd]

end Polyline

attribute [layout] Polyline.OK Polyline.Start Polyline.nxt0 Polyline.base Polyline.base₀
  Polyline.seg Polyline.seg₀ Polyline.sl Polyline.work Polyline.tiles Polyline.workL
  Polyline.sumBase Polyline.sufLat Polyline.lat Polyline.ray_inp Polyline.ray_out Polyline.ray_T
  Polyline.ray_P Polyline.ray_latency Polyline.alg Polyline.Leg.inP Polyline.Leg.outP
  Polyline.Leg.tile Polyline.Leg.work Polyline.Leg.T Polyline.off Polyline.horiz LGate.Piece.turnIn
  LGate.Piece.turnOut LGate.Piece.turnT LGate.Piece.turnP Loop.bs_nil_l Loop.bs_nil_r Loop.bs_cons_l
  Loop.bs_append_l IsEmpty.forall_iff true_and Prod.mk_sub_mk Nat.cast_zero Nat.cast_ofNat add_zero
  mul_zero ite_true ite_false Bool.false_eq_true if_true if_false

attribute [layout] LGate.Covered List.forall_mem_append Loop.ex_cons or_false
  BoundingBox.Sub
