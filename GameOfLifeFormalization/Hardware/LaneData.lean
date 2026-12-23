import GameOfLifeFormalization.Hardware.Polyline

/-!
# Zone lanes as data

A zone lane leaves the cut on row `ρ` at column `cs`: a lead ray, a skewer (`skewerX`) setting its
latency `C`, and a *head*, a polyline through a few corners (`TSpec`) to the output `Q`, built by
`Polyline.suffix_exists` (delays computed, not searched). So a lane is one line of data (`Lane`)
with a decidable certificate `Lane.Ok`; a `LaneData` carries it, and only its ports, latency,
function and envelopes are used. `g2` is the lane turned half a turn (for the clock lanes).
-/

namespace Feed

open LGate LGate.Piece Route Polyline

/-- A turn and its two lines (row for east/west wires, column for north/south). -/
structure TSpec where
  t : Turn
  inL : ℤ
  outL : ℤ

/-- Clear of the lane's band west of column `c`: east of `c`, or in rows
    outside the band `ρ - A₁ .. ρ + A₂` of the kit bus (with the margin of `BoxSep`). -/
def Clear (ρ c : ℤ) (b : BoundingBox) : Prop :=
  c ≤ b.yMin ∨ b.xMax + 3 ≤ ρ - kitG.A₁ ∨ ρ + kitG.A₂ + 3 ≤ b.xMin

/-- Where a body of the head may lie: clear of the band west of `x - 49`, and
    clear of the lane's last wire (rows `ρ - 1 .. ρ + 4`) west of `x + 10`. -/
def TClear (ρ x : ℤ) (b : BoundingBox) : Prop :=
  Clear ρ (x - 49) b ∧ (x + 10 ≤ b.yMin ∨ b.xMax + 3 ≤ ρ - 1 ∨ ρ + 7 ≤ b.xMin)

instance (ρ c : ℤ) (b : BoundingBox) : Decidable (Clear ρ c b) := by unfold Clear; infer_instance
instance (ρ x : ℤ) (b : BoundingBox) : Decidable (TClear ρ x b) := by unfold TClear; infer_instance

/-- The band of the lane up to its head: bodies, and work. -/
def bandT (ρ cs x : ℤ) : BoundingBox := ⟨ρ - kitG.A₁, ρ + kitG.A₂, cs + 70, x - 63⟩
def bandP (ρ cs x : ℤ) : BoundingBox := ⟨ρ - kitG.A₁, ρ + kitG.A₂, cs, x + 7⟩

/-- A corner spec as a polyline corner: the vertex is where its in-line meets its out-line. -/
def TSpec.leg (s : TSpec) : Leg :=
  ⟨s.t, if horiz (turnIn s.t).dir then (s.inL, s.outL) else (s.outL, s.inL)⟩

/-- The port 15 periods before `Q`, on its line. -/
def back (Q : Port) : Port := ⟨Q.dir, Q.phase - (Kit.ships : ℤ) • Q.dir.delta, Q.lag⟩

lemma back_advance (Q : Port) : (back Q).advance Kit.ships = Q := by
  cases Q; simp [back, Port.advance]

/-- The corners of a head. -/
def legsOf (ts : List TSpec) : List Leg := ts.map TSpec.leg

/-- The bodies' envelope of a head: its corner tiles. -/
def envT (ts : List TSpec) (Q : Port) : List BoundingBox := tiles (ray (back Q)) (legsOf ts)
/-- The work's envelope of a head: the polyline's work boxes and the output's first period. -/
def envP (ts : List TSpec) (Q : Port) : List BoundingBox :=
  workL (ray (back Q)) (legsOf ts) ++ [Q.corridor 1]

instance condDec (E : Piece) (s : Leg) (r : List Leg) : Decidable (Cond E s r) :=
  inferInstanceAs (Decidable ((s.outP (lg E (s :: r))).dir = (nxt0 E r).dir ∧
    (s.outP (lg E (s :: r))).lag = (nxt0 E r).lag ∧
    lat (s.outP (lg E (s :: r))) = lat (nxt0 E r) ∧ 2 ∣ base E s r ∧ Kit.pitch ≤ base E s r ∧
    BoxesSep s.tile (tiles E r) ∧ BoxesSep s.work (tiles E r) ∧ BoxesSep s.tile (workL E r) ∧
    BoxesSep s.tile [seg E s r] ∧ BoxesSep [seg E s r] (tiles E r)))

instance okDec (E : Piece) : ∀ l : List Leg, Decidable (OK E l)
  | [] => inferInstanceAs (Decidable True)
  | s :: r =>
    have := okDec E r
    inferInstanceAs (Decidable (Cond E s r ∧ OK E r))

/-- Boxes all far from every box with property `Q` are far from a list of such boxes. -/
lemma sep_of {as bs : List BoundingBox} {Q : BoundingBox → Prop} (hb : ∀ e ∈ bs, Q e)
    (h : ∀ a ∈ as, ∀ e, Q e → BoxSep a e) : BoxesSep as bs := fun a ha e he => h a ha e (hb e he)

lemma sep_cons {a b : BoundingBox} {bs : List BoundingBox} :
    BoxesSep [a] (b :: bs) ↔ BoxSep a b ∧ BoxesSep [a] bs := by simp [BoxesSep]

/-- **A zone lane as data**: the head's corners `ts` and output port `Q`; the head is entered
    on row `ρ` at column `x` and takes `Λ` generations; the lane starts at column `cs`, takes
    `C` generations with a skewer of skew `S`, and is started `k` generations late. -/
structure Lane where
  ts : List TSpec
  Q : Port
  ρ : ℤ
  x : ℤ
  Λ : ℕ
  cs : ℤ
  C : ℕ
  S : ℕ
  k : ℕ

namespace Lane

variable (l : Lane)

/-- **What a lane needs.** The head: its corners are clear (`OK`), it enters on row `ρ` at
    column `x` at lag 0 and takes `Λ` generations, its bodies are clear of the band west of `x - 49` and
    of the last wire (`TClear`), its work of the band west of `x - 60`, and its output of its
    bodies. The numbers: the skew `S` makes up the latency `C`, both latencies are whole kit
    periods, and the skewer has room. The start and the output are clear of the band. -/
def Ok : Prop :=
  OK (ray (back l.Q)) (legsOf l.ts) ∧
    sufIn (ray (back l.Q)) (legsOf l.ts) = ⟨.east, (l.ρ, l.x), 0⟩ ∧
    sufLat (ray (back l.Q)) (legsOf l.ts) - 4 * fd (ray (back l.Q)) (legsOf l.ts) = l.Λ ∧
    (∀ b ∈ envT l.ts l.Q, TClear l.ρ l.x b) ∧
    (∀ b ∈ workL (ray (back l.Q)) (legsOf l.ts), Clear l.ρ (l.x - 60) b) ∧
    BoxesSep [l.Q.corridor 1] (envT l.ts l.Q) ∧ Kit.period ∣ l.Λ ∧ Kit.period ∣ l.C ∧
    (l.S : ℤ) = l.C - 2 * (l.x - l.cs) - l.Λ ∧ 8 ∣ l.S ∧ LaneUnit.minSkew ≤ l.S ∧
    2 * (l.S : ℤ) ≤ 3 * (l.x - l.cs - 180) ∧ l.k ≤ 4 ∧ BoxSep (l.Q.corridor 1) (bandT l.ρ l.cs l.x)

instance : Decidable l.Ok := by unfold Ok; infer_instance

variable {l} (h : l.Ok)
include h

/-- The head, by the polyline theorem, with its corner tiles and work boxes as envelopes. -/
lemma head_ex : ∃ b : Piece, b.g.inp 0 = ⟨.east, (l.ρ, l.x), 0⟩ ∧ b.g.out 0 = l.Q ∧
    b.g.latency = l.Λ ∧ b.T = envT l.ts l.Q ∧ b.P = workL (ray (back l.Q)) (legsOf l.ts) := by
  obtain ⟨hok, hin, hlat, -⟩ := h
  obtain ⟨b, hbi, hbo, hbl, hbT, hbP⟩ := suffix_exists _ _ hok
  exact ⟨⟨⟨b.g, _, _, b.hT.trans hbT, b.hP.trans hbP⟩, b.hper, b.hlat, b.hfn⟩, hbi.trans hin,
    hbo.trans (back_advance l.Q), show b.g.latency = l.Λ by omega, rfl, rfl⟩

/-- The skewer's length: it ends 60 columns before the head. -/
def X (l : Lane) : ℕ := (l.x - l.cs - 120).toNat

lemma room : 8 ∣ l.S ∧ LaneUnit.minSkew ≤ l.S ∧ Kit.period ∣ 2 * l.X + l.S ∧ 2 * l.S + 180 ≤ 3 * l.X := by
  obtain ⟨-, -, -, -, -, -, ⟨a, ha⟩, ⟨c, hc⟩, hS, h8, hS₀, hr, -⟩ := h
  exact ⟨h8, hS₀, ⟨c - a - 4, by unfold X; (simp only [consts] at *; omega)⟩, by unfold X; omega⟩

lemma X_eq : (l.X : ℤ) = l.x - l.cs - 120 := by have := h.2.2.2.2.2.2.2.2.2.2.2.1; unfold X; omega

/-- The skewer. -/
noncomputable def unit : LaneUnit kitG :=
  Classical.choose (skewerX l.S l.X (room h).1 (room h).2.1 (room h).2.2.1 (room h).2.2.2)

lemma unit_spec : (unit h).skew = l.S ∧ (unit h).X = l.X :=
  Classical.choose_spec (skewerX l.S l.X (room h).1 (room h).2.1 (room h).2.2.1 (room h).2.2.2)

/-- The lead ray, then the skewer, then the head. -/
def lead (l : Lane) : Piece := Piece.ray ⟨.east, (l.ρ, l.cs), 0⟩ 15 le_rfl (dvd_refl Kit.ships)
noncomputable def sk : Piece := (ofUnit (unit h)).translate (l.ρ, l.cs + 60)
noncomputable def head : Piece := Classical.choose (head_ex h)

lemma head_spec : (head h).g.inp 0 = ⟨.east, (l.ρ, l.x), 0⟩ ∧ (head h).g.out 0 = l.Q ∧
    (head h).g.latency = l.Λ ∧ (head h).T = envT l.ts l.Q ∧
    (head h).P = workL (ray (back l.Q)) (legsOf l.ts) := Classical.choose_spec (head_ex h)

lemma sk_out : (sk h).g.out 0 = ⟨.east, (l.ρ, l.x - 60), 0⟩ := by
  have := X_eq h
  simp only [sk, translate_g, LGate.translate_out, ofUnit, (unit h).hout 0, (unit_spec h).2]
  simp [BusGeom.lane, Port.translate]; omega

attribute [layout] Piece.Cond Piece.cat_T Piece.cat_P Piece.cat_out Piece.cat_inp Piece.cor
  Piece.ray_T Piece.ray_P Piece.ray_out Piece.ray_inp lead sk translate_T translate_P ofUnit unitT
  unitP TClear Clear bandT bandP unit_spec Lane.X Prod.fst_add Prod.snd_add Prod.smul_fst
  Prod.smul_snd

lemma c₁ : (lead l).Cond 15 (sk h) := by
  have := X_eq h
  refine ⟨dvd_rfl, by norm_num, ?_, ?_⟩
  · simp only [lead, sk, Piece.ray_out, translate_g, LGate.translate_inp, ofUnit, (unit h).hinp 0]
    simp [BusGeom.lane, Port.translate, Port.advance, Direction.delta]; ring
  · simp only [layout]; omega

lemma c₂ : ((lead l).cat 15 (sk h) (c₁ h)).Cond 30 (head h) := by
  obtain ⟨hi, -, -, hT, hP⟩ := head_spec h
  have := X_eq h
  refine ⟨⟨2, rfl⟩, by norm_num, ?_, ?_⟩
  · rw [cat_out, sk_out, hi]; simp [Port.advance, Direction.delta]
  · rw [hT, hP]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | refine sep_of h.2.2.2.1 ?_ | refine sep_of h.2.2.2.2.1 ?_ | skip
    all_goals ((try simp only [Piece.cor, cat_out, sk_out]); simp only [layout]; (repeat' apply And.intro) <;> (intros; omega))

/-- The lane before its delay. -/
noncomputable def raw : Piece := ((lead l).cat 15 (sk h) (c₁ h)).cat 30 (head h) (c₂ h)

lemma raw_T : (raw h).T = bandT l.ρ l.cs l.x :: envT l.ts l.Q := by
  simp only [raw, cat_T, (head_spec h).2.2.2.1, lead, sk, Piece.ray_T, translate_T, ofUnit,
    (unit_spec h).2, List.map_cons, List.map_nil, List.nil_append, List.cons_append, unitT,
    BoundingBox.translate, bandT, Lane.X]
  have := X_eq h
  congr 2 <;> omega

lemma raw_out : (raw h).g.out 0 = l.Q := (head_spec h).2.1

lemma inp_sep : BoxesSep [((raw h).g.inp 0).corridor 1] (raw h).T := by
  have := X_eq h
  rw [raw_T, sep_cons]
  refine ⟨?_, sep_of h.2.2.2.1 ?_⟩ <;> simp only [raw, cat_inp, lead, Piece.ray_inp] <;>
    simp only [layout] <;> intros <;> omega

/-- **The lane**, `k` generations late. -/
noncomputable def lane : Piece := (raw h).delay l.k h.2.2.2.2.2.2.2.2.2.2.2.2.1 (inp_sep h)
  (by rw [raw_out, raw_T, sep_cons]; exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.1⟩)

end Lane

/-- A lane with its certificate. -/
structure LaneData extends Lane where
  ok : toLane.Ok

namespace LaneData

open Lane

variable (d : LaneData)

/-- The lane's gate (irreducible: only its facts below are used). -/
@[irreducible] noncomputable def g : LGate 1 1 := (lane d.ok).g

/-- Envelope of the bodies. -/
def T : List BoundingBox := bandT d.ρ d.cs d.x :: envT d.ts d.Q
/-- Envelope of the work. -/
def P : List BoundingBox := bandP d.ρ d.cs d.x :: (envT d.ts d.Q ++ envP d.ts d.Q)

lemma inp : d.g.inp 0 = (⟨.east, (d.ρ, d.cs), 0⟩ : Port).later d.k := by unfold g; rfl
lemma out : d.g.out 0 = d.Q.later d.k := by
  unfold g; show ((raw d.ok).g.out 0).later d.k = _; rw [raw_out]
lemma latency : d.g.latency = d.C := by
  have := X_eq d.ok; have hs := (unit_spec d.ok).1; have h3 := (head_spec d.ok).2.2.1
  have := d.ok.2.2.2.2.2.2.2.2.1
  simp only [LaneUnit.skew, (unit_spec d.ok).2] at hs
  unfold g; show (raw d.ok).g.latency = _
  simp only [raw, cat_latency, lead, Piece.ray_latency, sk, translate_g, LGate.translate_latency,
    ofUnit, h3]
  omega
lemma period_dvd_C : Kit.period ∣ d.C := d.ok.2.2.2.2.2.2.2.1
lemma fn : d.g.fn = id := by unfold g; exact (lane d.ok).hfn
lemma period : d.g.period ∣ Kit.period := by unfold g; exact (lane d.ok).hper
lemma tight : Covered d.g.tight d.T := by
  unfold g; show Covered _ (bandT d.ρ d.cs d.x :: envT d.ts d.Q); rw [← raw_T d.ok]
  exact (lane d.ok).hT
lemma procs : Covered d.g.procs d.P := by
  obtain ⟨-, -, -, hT, hP⟩ := head_spec d.ok
  have := X_eq d.ok
  have hl : (lane d.ok).P = (raw d.ok).P ++ (raw d.ok).T ++ [d.Q.corridor 1] := by
    rw [← raw_out d.ok]; rfl
  unfold g; refine (lane d.ok).hP.trans ?_
  rw [hl, raw_T]
  simp only [raw, cat_P, cat_T, hT, hP, Piece.cor, cat_out, sk_out]
  simp only [lead, sk, Piece.ray_P, Piece.ray_T, Piece.ray_out, translate_T, translate_P, ofUnit,
    (unit_spec d.ok).2, Covered, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_nil]
  have hb (b : BoundingBox) (h : b.Sub (bandP d.ρ d.cs d.x)) : ∃ e ∈ d.P, b.Sub e :=
    ⟨_, List.mem_cons_self .., h⟩
  have hm (b : BoundingBox) (h : b ∈ d.P) : ∃ e ∈ d.P, b.Sub e := ⟨b, h, subr b⟩
  refine ⟨hb _ ?_, hb _ ?_, hb _ ?_, hb _ ?_, hb _ ?_, hb _ ?_,
    ⟨⟨fun b h => hm b ?_, fun b h => hm b ?_⟩, hb _ ?_, fun b h => hm b ?_⟩, hm _ ?_⟩
  all_goals first
    | simp [P, envP, *]
    | (simp only [BoundingBox.Sub, bandP, bandT, unitT, unitP, BoundingBox.translate,
        Port.corridor, ShipBox, Port.advance, Direction.delta, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, kitG_A₁, kitG_A₂]; omega)

lemma T_P : Covered d.T d.P := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨bandP d.ρ d.cs d.x, by simp [P], by simp only [BoundingBox.Sub, bandT, bandP]; omega⟩
  · exact ⟨b, by simp [P, hb], by unfold BoundingBox.Sub; omega⟩

/-- Boxes turned half a turn. -/
def rot2 (bs : List BoundingBox) : List BoundingBox := rotBoxes (rotBoxes bs)

lemma covered_rot2 {bs E : List BoundingBox} (h : Covered bs E) : Covered (rot2 bs) (rot2 E) :=
  Covered.rotate (Covered.rotate h)

/-- The lane turned half a turn. -/
noncomputable def g2 : LGate 1 1 := d.g.rotate.rotate

lemma g2_inp : d.g2.inp 0 = ((⟨.east, (d.ρ, d.cs), 0⟩ : Port).later d.k).rotate.rotate := by
  change (d.g.inp 0).rotate.rotate = _; rw [d.inp]
lemma g2_out : d.g2.out 0 = (d.Q.later d.k).rotate.rotate := by
  change (d.g.out 0).rotate.rotate = _; rw [d.out]

end LaneData

end Feed
