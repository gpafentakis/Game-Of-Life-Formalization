import GameOfLifeFormalization.Hardware.Circuit
import GameOfLifeFormalization.Logic.Bus

/-!
# Compiling bus circuits to Life

A *standard block* of width `w` is an `LGate w w` with ports on east lanes `P` rows apart (input `i`
at `(i·P, 0)`, output at `(i·P, X)`), latency `2X + σk` (skew `σk`), bodies in columns `[10, X-3]`
and work in `[-3, X+8]` of a fixed row band. `seq` (30 columns apart), `par` (stacked, by rows),
`rays` and `stackSub` keep these. A `BusKit` gives blocks for the four bus primitives and a skew-`σ`
identity bump; `compile` turns every `Bus` circuit into a block (equalising skews and widths before
`par`), `compile_fn` is its correctness, and `kit_complete`: every Boolean function is one standard
block, given a constant-true lane.
-/

/-- Lane spacing `P`, the band of rows a block may use (`A₁` above lane 0,
    `A₂` below the last lane) and the skew unit `σ`. -/
structure BusGeom where
  P   : ℕ
  A₁  : ℕ
  A₂  : ℕ
  hA₁ : 1 ≤ A₁
  hA₂ : 4 ≤ A₂
  hP  : A₁ + A₂ + 2 < P
  /-- The skew unit. -/
  σ   : ℕ
  hσ  : Kit.period ∣ σ

namespace BusGeom

variable (G : BusGeom)

/-- Lane `i` at column `c`. -/
def lane (i : ℕ) (c : ℤ) : Port := ⟨.east, ((i : ℤ) * G.P, c), 0⟩

/-- The band of rows of a block of width `w`. -/
def RowsOK (w : ℕ) (b : BoundingBox) : Prop :=
  -(G.A₁ : ℤ) ≤ b.xMin ∧ b.xMax ≤ ((w : ℤ) - 1) * G.P + G.A₂

/-- The rows of a block of width `w`, columns `lo` to `hi`. -/
def Band (w : ℕ) (lo hi : ℤ) (b : BoundingBox) : Prop := G.RowsOK w b ∧ lo ≤ b.yMin ∧ b.yMax ≤ hi

/-- Where the bodies of a block of width `w` and length `X` may lie. -/
abbrev TightOK (w : ℕ) (X : ℤ) : BoundingBox → Prop := G.Band w 10 (X - 3)

/-- Where a block of width `w` and length `X` may work. -/
abbrev ProcOK (w : ℕ) (X : ℤ) : BoundingBox → Prop := G.Band w (-3) (X + 8)

instance (w : ℕ) (b : BoundingBox) : Decidable (G.RowsOK w b) := by unfold RowsOK; infer_instance
instance (w : ℕ) (lo hi : ℤ) (b : BoundingBox) : Decidable (G.Band w lo hi b) := by
  unfold Band; infer_instance

/-- The corridor of lane `i` from column `c` for `M` periods. -/
lemma lane_corridor (i : ℕ) (c : ℤ) (M : ℕ) :
    (G.lane i c).corridor M = ⟨(i : ℤ) * G.P - 1, (i : ℤ) * G.P + 4, c, c + 7 + 2 * (M : ℤ)⟩ := by
  simp [lane, Port.corridor, ShipBox]

/-- Lane `i`, moved down `w` lanes, is lane `w + i`. -/
lemma lane_lower (w i : ℕ) (c : ℤ) : (G.lane i c).translate ((w : ℤ) * G.P, 0) = G.lane (w + i) c := by
  simp only [lane, Port.translate, Port.mk.injEq, true_and, and_true]; ext <;> simp; ring

/-- Corridors of distinct lanes are far apart. -/
lemma lane_far (i j : ℕ) (hij : i ≠ j) (c c' : ℤ) (M M' : ℕ) :
    BoxSep ((G.lane i c).corridor M) ((G.lane j c').corridor M') := by
  wlog h : i < j generalizing i j c c' M M'
  · exact (this j i hij.symm c' c M' M (by omega)).symm
  rw [lane_corridor, lane_corridor]
  have hP : 8 ≤ G.P := by have := G.hA₁; have := G.hA₂; have := G.hP; omega
  have : ((i : ℤ) + 1) * G.P ≤ (j : ℤ) * G.P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  left; show (i : ℤ) * G.P + 4 + 2 < (j : ℤ) * G.P - 1
  nlinarith

/-- A lane corridor lies in the band. -/
lemma lane_corridor_rows {w : ℕ} (i : Fin w) (c : ℤ) (M : ℕ) :
    G.RowsOK w ((G.lane i c).corridor M) := by
  rw [lane_corridor]
  have hi : (i : ℤ) + 1 ≤ w := by exact_mod_cast i.isLt
  have hA₁ := G.hA₁; have hA₂ := G.hA₂
  constructor
  · show -(G.A₁ : ℤ) ≤ (i : ℤ) * G.P - 1
    have : (0 : ℤ) ≤ (i : ℤ) * G.P := by positivity
    omega
  · show (i : ℤ) * G.P + 4 ≤ ((w : ℤ) - 1) * G.P + G.A₂
    have : (i : ℤ) * G.P ≤ ((w : ℤ) - 1) * G.P :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega

end BusGeom

lemma BoxesSep.of_cols {as bs : List BoundingBox} (c : ℤ)
    (ha : ∀ a ∈ as, a.yMax ≤ c) (hb : ∀ b ∈ bs, c + 3 ≤ b.yMin) : BoxesSep as bs :=
  fun a h₁ b h₂ => Or.inr (Or.inr (Or.inl (by have := ha a h₁; have := hb b h₂; omega)))

lemma BoxesSep.of_rows {as bs : List BoundingBox} (r : ℤ)
    (ha : ∀ a ∈ as, a.xMax ≤ r) (hb : ∀ b ∈ bs, r + 3 ≤ b.xMin) : BoxesSep as bs :=
  fun a h₁ b h₂ => Or.inl (by have := ha a h₁; have := hb b h₂; omega)

lemma mem_map_translate {l : List BoundingBox} {T : ℤ × ℤ} {b : BoundingBox}
    (h : b ∈ l.map (·.translate T)) : ∃ a ∈ l, b = a.translate T := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨a, ha, rfl⟩

/-- A placed gate on `w` lanes of the bus `G`: inputs at column 0, outputs at column `X`,
    period and latency on the kit's clock, everything inside the block's region. A
    `StdBlock` fixes the latency to `2X + σk`; a `LaneUnit` is a one-lane identity block. -/
structure Block (G : BusGeom) (w : ℕ) where
  g      : LGate w w
  X      : ℕ
  hinp   : ∀ i : Fin w, g.inp i = G.lane i 0
  hout   : ∀ i : Fin w, g.out i = G.lane i X
  hper   : g.period ∣ Kit.period
  hlat   : Kit.period ∣ g.latency
  htight : ∀ b ∈ g.tight, G.TightOK w X b
  hprocs : ∀ b ∈ g.procs, G.ProcOK w X b

namespace Block

variable {G : BusGeom} {w : ℕ}

/-- `B` placed 30 columns after `A`. -/
abbrev shifted (A : Block G w) (B : Block G w) : LGate w w :=
  B.g.translate (0, (A.X : ℤ) + Kit.pitch)

/-- A band, shifted `A.X + 30` columns. -/
lemma shifted_band {L : List BoundingBox} {lo hi : ℤ} (hL : ∀ a ∈ L, G.Band w lo hi a) (A : Block G w)
    {b : BoundingBox} (hb : b ∈ L.map (·.translate (0, (A.X : ℤ) + Kit.pitch))) :
    G.Band w (lo + A.X + Kit.pitch) (hi + A.X + Kit.pitch) b := by
  obtain ⟨a, ha, rfl⟩ := mem_map_translate hb
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hL a ha
  simp only [BoundingBox.translate]
  exact ⟨⟨by simpa using h₁, by simpa using h₂⟩, by dsimp only; omega, by dsimp only; omega⟩

lemma out_corridor (A : Block G w) (j : Fin w) :
    (A.g.out j).corridor Kit.ships = ⟨(j : ℤ) * G.P - 1, (j : ℤ) * G.P + 4, A.X, A.X + 37⟩ := by
  rw [A.hout, G.lane_corridor]; congr 1

def seqSpec (A B : Block G w) : LGate.SeqSpec A.g (shifted A B) where
  M := Kit.ships
  wire j := by
    simp only [LGate.translate, LGate.map, LatticeMap.shift, A.hout, B.hinp, BusGeom.lane, Port.advance, Port.translate,
      Direction.delta, Port.mk.injEq, true_and, and_true]
    ext <;> simp
  div₂₁ := dvd_trans B.hper A.hlat
  div₁M := by simpa using A.hper
  div₂M := by simpa using B.hper
  div₁₂ := dvd_trans A.hper B.hlat
  sep_bodies := BoxesSep.of_cols ((A.X : ℤ) - 3) (fun a ha => (A.htight a ha).2.2)
    (fun b hb => by have := (shifted_band B.htight A hb).2.1; (simp only [consts] at *; omega))
  sep_proc₁ := BoxesSep.of_cols ((A.X : ℤ) + 8) (fun a ha => (A.hprocs a ha).2.2)
    (fun b hb => by have := (shifted_band B.htight A hb).2.1; (simp only [consts] at *; omega))
  sep_proc₂ := BoxesSep.of_cols ((A.X : ℤ) - 3) (fun a ha => (A.htight a ha).2.2)
    (fun b hb => by have := (shifted_band B.hprocs A hb).2.1; (simp only [consts] at *; omega))
  sep_w₁ j := BoxesSep.of_cols ((A.X : ℤ) - 3) (fun a ha => (A.htight a ha).2.2)
    (fun b hb => by rw [List.mem_singleton] at hb; subst hb; rw [out_corridor]; simp)
  sep_w₂ j := BoxesSep.of_cols ((A.X : ℤ) + 37)
    (fun b hb => by rw [List.mem_singleton] at hb; subst hb; rw [out_corridor])
    (fun b hb => by have := (shifted_band B.htight A hb).2.1; (simp only [consts] at *; omega))
  sep_ww i j hij := by rw [A.hout, A.hout]; exact G.lane_far i j (Fin.val_ne_of_ne hij) _ _ _ _

/-- `A` then `B`. -/
def seq (A B : Block G w) : Block G w where
  g := A.g.seq (shifted A B) (seqSpec A B)
  X := A.X + Kit.pitch + B.X
  hinp i := A.hinp i
  hout i := by
    show (B.g.out i).translate _ = _
    rw [B.hout]
    simp only [BusGeom.lane, Port.translate, Port.mk.injEq, true_and, and_true]
    ext <;> simp; ring
  hper := Nat.lcm_dvd A.hper B.hper
  hlat := by
    show Kit.period ∣ A.g.latency + 4 * Kit.ships + B.g.latency
    exact dvd_add (dvd_add A.hlat ⟨1, rfl⟩) B.hlat
  htight b hb := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hr, h₁, h₂⟩ := A.htight b hb
      exact ⟨hr, h₁, by push_cast; omega⟩
    · obtain ⟨hr, h₁, h₂⟩ := shifted_band B.htight A hb
      exact ⟨hr, by omega, by push_cast; (simp only [consts] at *; omega)⟩
  hprocs b hb := by
    have hA : ∀ b ∈ A.g.procs, G.ProcOK w (A.X + Kit.pitch + B.X : ℕ) b := fun b hb => by
      obtain ⟨hr, h₁, h₂⟩ := A.hprocs b hb; exact ⟨hr, h₁, by push_cast; omega⟩
    have hAt : ∀ b ∈ A.g.tight, G.ProcOK w (A.X + Kit.pitch + B.X : ℕ) b := fun b hb => by
      obtain ⟨hr, h₁, h₂⟩ := A.htight b hb; exact ⟨hr, by omega, by push_cast; omega⟩
    have hBt : ∀ b ∈ (shifted A B).tight, G.ProcOK w (A.X + Kit.pitch + B.X : ℕ) b := fun b hb => by
      obtain ⟨hr, h₁, h₂⟩ := shifted_band B.htight A hb; exact ⟨hr, by omega, by push_cast; (simp only [consts] at *; omega)⟩
    have hBp : ∀ b ∈ (shifted A B).procs, G.ProcOK w (A.X + Kit.pitch + B.X : ℕ) b := fun b hb => by
      obtain ⟨hr, h₁, h₂⟩ := shifted_band B.hprocs A hb; exact ⟨hr, by omega, by push_cast; (simp only [consts] at *; omega)⟩
    have hC : ∀ b ∈ (seqSpec A B).corridors, G.ProcOK w (A.X + Kit.pitch + B.X : ℕ) b := fun b hb => by
      obtain ⟨j, rfl⟩ := mem_ofFn_iff'.mp hb
      show G.ProcOK w _ ((A.g.out j).corridor Kit.ships)
      refine ⟨by rw [A.hout]; exact G.lane_corridor_rows j _ _, ?_⟩
      rw [out_corridor]; push_cast; constructor <;> (simp only [consts] at *; omega)
    change b ∈ (seqSpec A B).procs at hb
    simp only [LGate.SeqSpec.procs, List.mem_append] at hb
    rcases hb with (((hb | hb) | (hb | hb | hb)) | (hb | hb))
    exacts [hA b hb, hBt b hb, hAt b hb, hC b hb, hBt b hb, hAt b hb, hBp b hb]

end Block

/-- A placed gate on `w` lanes of the bus `G`: inputs at column 0, outputs at
    column `X`, latency `2X + σk`, everything inside the block's region. -/
structure StdBlock (G : BusGeom) (w : ℕ) where
  g      : LGate w w
  X      : ℕ
  k      : ℕ
  hinp   : ∀ i : Fin w, g.inp i = G.lane i 0
  hout   : ∀ i : Fin w, g.out i = G.lane i X
  hper   : g.period ∣ Kit.period
  hlat   : g.latency = 2 * X + G.σ * k
  hX     : Kit.pitch ∣ X
  htight : ∀ b ∈ g.tight, G.TightOK w X b
  hprocs : ∀ b ∈ g.procs, G.ProcOK w X b

namespace LGate

/-- No lanes: an empty gate of latency `L`. -/
def void (L : ℕ) : LGate 0 0 :=
  free Fin.elim0 Fin.elim0 id L ([])
    (fun x => by
      have : signals (Fin.elim0 : Fin 0 → Port) x = ∅ := by simp [signals]
      rw [this, Finset.union_empty]; exact StaysIn.empty)
    (fun x => by
      have : ∀ y, signals (Fin.elim0 : Fin 0 → Port) y = ∅ := fun y => by simp [signals]
      simp only [this, Finset.union_empty]; exact dead_stays_dead ∅ _ rfl)

end LGate

namespace StdBlock

variable {G : BusGeom} {w w₁ w₂ : ℕ}

lemma lat60 (A : StdBlock G w) : Kit.period ∣ A.g.latency := by
  rw [A.hlat]; obtain ⟨q, hq⟩ := A.hX; obtain ⟨s, hs⟩ := G.hσ
  exact ⟨q + s * A.k, by rw [hq, hs]; (simp only [consts]; ring)⟩

/-- The block as a `Block`. -/
def toBlock (A : StdBlock G w) : Block G w :=
  ⟨A.g, A.X, A.hinp, A.hout, A.hper, A.lat60, A.htight, A.hprocs⟩

/-- `A` then `B` (`Block.seq`); the skews add. -/
def seq (A B : StdBlock G w) : StdBlock G w where
  __ := A.toBlock.seq B.toBlock
  k := A.k + B.k
  hlat := by
    change A.g.latency + 4 * Kit.ships + B.g.latency = 2 * (A.X + Kit.pitch + B.X) + _
    rw [A.hlat, B.hlat]; (simp only [consts]; ring)
  hX := by have := A.hX; have := B.hX; change Kit.pitch ∣ A.X + Kit.pitch + B.X; (simp only [consts] at *; omega)

@[simp] lemma seq_fn (A B : StdBlock G w) : (A.seq B).g.fn = BFun.seq A.g.fn B.g.fn := rfl
@[simp] lemma seq_k (A B : StdBlock G w) : (A.seq B).k = A.k + B.k := rfl

/-- `B` placed on the lanes below those of `A`. -/
abbrev lowered (_A : StdBlock G w₁) (B : StdBlock G w₂) : LGate w₂ w₂ :=
  B.g.translate ((w₁ : ℤ) * G.P, 0)

lemma lowered_box {w₁ : ℕ} {l : List BoundingBox} {b : BoundingBox}
    (hb : b ∈ l.map (·.translate ((w₁ : ℤ) * G.P, 0)))
    (hl : ∀ a ∈ l, G.RowsOK w₂ a) :
    ∃ a ∈ l, b = a.translate ((w₁ : ℤ) * G.P, 0) ∧
      (w₁ : ℤ) * G.P - G.A₁ ≤ b.xMin ∧ b.xMax ≤ ((w₁ : ℤ) + w₂ - 1) * G.P + G.A₂ := by
  obtain ⟨a, ha, rfl⟩ := mem_map_translate hb
  obtain ⟨h₁, h₂⟩ := hl a ha
  refine ⟨a, ha, rfl, ?_, ?_⟩ <;> simp only [BoundingBox.translate]
  · linarith
  · nlinarith

def parSpec (A : StdBlock G w₁) (B : StdBlock G w₂) (hX : A.X = B.X) (hk : A.k = B.k) :
    LGate.ParSpec A.g (lowered A B) where
  hlat := by show A.g.latency = B.g.latency; rw [A.hlat, B.hlat, hX, hk]
  sep_bodies := BoxesSep.of_rows (((w₁ : ℤ) - 1) * G.P + G.A₂)
    (fun a ha => (A.htight a ha).1.2)
    (fun b hb => by
      obtain ⟨_, _, _, h, _⟩ := lowered_box hb (fun a ha => (B.htight a ha).1)
      have := G.hP; nlinarith)
  sep_proc := BoxesSep.of_rows (((w₁ : ℤ) - 1) * G.P + G.A₂)
    (fun a ha => (A.hprocs a ha).1.2)
    (fun b hb => by
      obtain ⟨_, _, _, h, _⟩ := lowered_box hb (fun a ha => (B.hprocs a ha).1)
      have := G.hP; nlinarith)

lemma rows_mono_left {b : BoundingBox} (h : G.RowsOK w₁ b) : G.RowsOK (w₁ + w₂) b := by
  refine ⟨h.1, h.2.trans ?_⟩
  have : (0 : ℤ) ≤ (w₂ : ℤ) * G.P := by positivity
  push_cast; nlinarith

lemma lowered_rows {a : BoundingBox} (h : G.RowsOK w₂ a) :
    G.RowsOK (w₁ + w₂) (a.translate ((w₁ : ℤ) * G.P, 0)) := by
  obtain ⟨h₁, h₂⟩ := h
  have : (0 : ℤ) ≤ (w₁ : ℤ) * G.P := by positivity
  simp only [BusGeom.RowsOK, BoundingBox.translate]; push_cast; constructor <;> linarith

/-- `A` above `B`, both of the same shape. -/
def par (A : StdBlock G w₁) (B : StdBlock G w₂) (hX : A.X = B.X) (hk : A.k = B.k) :
    StdBlock G (w₁ + w₂) where
  g := A.g.par (lowered A B) (parSpec A B hX hk)
  X := A.X
  k := A.k
  hinp := Fin.addCases (fun i => (Fin.append_left _ _ i).trans (A.hinp i))
    (fun i => (Fin.append_right _ _ i).trans (by
      show (B.g.inp i).translate _ = _; rw [B.hinp]; exact G.lane_lower ..))
  hout := Fin.addCases (fun i => (Fin.append_left _ _ i).trans (A.hout i))
    (fun i => (Fin.append_right _ _ i).trans (by
      show (B.g.out i).translate _ = _; rw [B.hout, ← hX]; exact G.lane_lower ..))
  hper := Nat.lcm_dvd A.hper B.hper
  hlat := A.hlat
  hX := A.hX
  htight b hb := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hr, h₁, h₂⟩ := A.htight b hb; exact ⟨rows_mono_left hr, h₁, h₂⟩
    · obtain ⟨a, ha, rfl⟩ := mem_map_translate hb
      obtain ⟨hr, h₃, h₄⟩ := B.htight a ha
      exact ⟨lowered_rows hr, by simpa [BoundingBox.translate] using h₃,
        by simpa [BoundingBox.translate, hX] using h₄⟩
  hprocs b hb := by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hr, h₁, h₂⟩ := A.hprocs b hb; exact ⟨rows_mono_left hr, h₁, h₂⟩
    · obtain ⟨a, ha, rfl⟩ := mem_map_translate hb
      obtain ⟨hr, h₃, h₄⟩ := B.hprocs a ha
      exact ⟨lowered_rows hr, by simpa [BoundingBox.translate] using h₃,
        by simpa [BoundingBox.translate, hX] using h₄⟩

@[simp] lemma par_fn (A : StdBlock G w₁) (B : StdBlock G w₂) (hX hk) :
    (A.par B hX hk).g.fn = BFun.par A.g.fn B.g.fn := rfl

/-- `w` straight lanes of length `30n`. -/
def rays (G : BusGeom) (w n : ℕ) : StdBlock G w where
  g := LGate.free (fun i => G.lane i 0) (fun i => G.lane i (30 * n)) id (60 * n)
      (List.ofFn fun i : Fin w => (G.lane i 0).corridor (Kit.ships * n))
      (fun x => by
        rw [Finset.union_empty]
        exact ((signals_evolve _ (Kit.ships * n)
          (fun i j h => G.lane_far i j (Fin.val_ne_of_ne h) _ _ _ _) x).1).mono_time (by (simp only [consts] at *; omega)))
      (fun x => by
        rw [Finset.union_empty, Finset.empty_union,
          (signals_evolve _ (Kit.ships * n)
            (fun i j h => G.lane_far i j (Fin.val_ne_of_ne h) _ _ _ _) x).2 (60 * n) (by (simp only [consts] at *; omega))]
        congr 1
        funext i
        simp only [Port.later, BusGeom.lane, Direction.delta, Port.mk.injEq, true_and]
        refine ⟨?_, by omega⟩
        rw [show (0 + 60 * n) / 4 = Kit.ships * n by (simp only [consts] at *; omega)]
        ext <;> simp; ring)
  X := Kit.pitch * n
  k := 0
  hinp _ := rfl
  hout i := by show G.lane i _ = G.lane i _; push_cast; rfl
  hper := one_dvd _
  hlat := by simp only [LGate.free_latency, consts]; ring
  hX := dvd_mul_right _ _
  htight b hb := by simp at hb
  hprocs b hb := by
    obtain ⟨i, rfl⟩ := mem_ofFn_iff'.mp hb
    refine ⟨G.lane_corridor_rows i _ _, ?_⟩
    rw [G.lane_corridor]
    exact ⟨by simp, by simp only; push_cast; (simp only [consts] at *; omega)⟩

/-- The block of width 0 with any admissible shape. -/
def empty (G : BusGeom) (X k : ℕ) (hX : Kit.pitch ∣ X) : StdBlock G 0 where
  g      := LGate.void (2 * X + G.σ * k)
  X := X
  k := k
  hinp i := i.elim0
  hout i := i.elim0
  hper := one_dvd _
  hlat := rfl
  hX := hX
  htight b hb := by simp [LGate.void] at hb
  hprocs b hb := by simp [LGate.void] at hb

/-- A width-1 block computing the identity, on each of `w` lanes. -/
def stackSub (D : StdBlock G 1) (hD : ∀ x, D.g.fn x = x) :
    (w : ℕ) → {B : StdBlock G w // B.X = D.X ∧ B.k = D.k ∧ ∀ x, B.g.fn x = x}
  | 0 => ⟨empty G D.X D.k D.hX, rfl, rfl, fun _ => rfl⟩
  | w + 1 =>
    let S := stackSub D hD w
    ⟨S.1.par D S.2.1 S.2.2.1, S.2.1, S.2.2.1, fun x => by
      rw [par_fn]
      simp only [BFun.par, S.2.2.2, hD]
      exact Fin.append_castAdd_natAdd⟩

/-- `j` layers of the identity block `D` on every lane, after `A`. -/
def bumpN (D : StdBlock G 1) (hD : ∀ x, D.g.fn x = x) (A : StdBlock G w) : ℕ → StdBlock G w
  | 0 => A
  | j + 1 => (bumpN D hD A j).seq (stackSub D hD w).1

lemma bumpN_k (D : StdBlock G 1) (hD : ∀ x, D.g.fn x = x) (A : StdBlock G w) (j : ℕ) :
    (bumpN D hD A j).k = A.k + j * D.k := by
  induction j with
  | zero => simp [bumpN]
  | succ j ih => rw [bumpN, seq_k, ih, (stackSub D hD w).2.2.1]; ring

lemma bumpN_fn (D : StdBlock G 1) (hD : ∀ x, D.g.fn x = x) (A : StdBlock G w) (j : ℕ) :
    (bumpN D hD A j).g.fn = A.g.fn := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bumpN, seq_fn, ih]
    funext x
    exact (stackSub D hD w).2.2.2 _

/-- Parallel composition of any two blocks: the one with less skew gets bumps,
    then the shorter one gets straight lanes. -/
def par' (D : StdBlock G 1) (hD : ∀ x, D.g.fn x = x) (hDk : D.k = 1)
    (A : StdBlock G w₁) (B : StdBlock G w₂) : StdBlock G (w₁ + w₂) :=
  let A₁ := bumpN D hD A (B.k - A.k)
  let B₁ := bumpN D hD B (A.k - B.k)
  (A₁.seq (rays G w₁ ((B₁.X - A₁.X) / Kit.pitch))).par (B₁.seq (rays G w₂ ((A₁.X - B₁.X) / Kit.pitch)))
    (by
      show A₁.X + Kit.pitch + 30 * ((B₁.X - A₁.X) / Kit.pitch) = B₁.X + Kit.pitch + 30 * ((A₁.X - B₁.X) / Kit.pitch)
      have := A₁.hX; have := B₁.hX; (simp only [consts] at *; omega))
    (by
      show A₁.k + 0 = B₁.k + 0
      simp only [A₁, B₁, bumpN_k, hDk]; omega)

lemma par'_fn (D : StdBlock G 1) (hD : ∀ x, D.g.fn x = x) (hDk : D.k = 1) (A : StdBlock G w₁)
    (B : StdBlock G w₂) : (par' D hD hDk A B).g.fn = BFun.par A.g.fn B.g.fn := by
  show BFun.par (BFun.seq (bumpN D hD A _).g.fn id) (BFun.seq (bumpN D hD B _).g.fn id) = _
  rw [bumpN_fn, bumpN_fn]; rfl

end StdBlock

/-- Standard blocks for the bus primitives, and an identity block with skew `σ`. -/
structure BusKit (G : BusGeom) where
  prim    : {w : ℕ} → BPrim w → StdBlock G w
  prim_fn : ∀ {w : ℕ} (p : BPrim w) (x : Fin w → Bool), (prim p).g.fn x = (Bus.prim p).eval x
  bump    : StdBlock G 1
  bump_k  : bump.k = 1
  bump_fn : ∀ x, bump.g.fn x = x

variable {G : BusGeom}

/-- A Life block for every bus circuit. -/
def compile (K : BusKit G) : {w : ℕ} → Bus w → StdBlock G w
  | _, .nil      => StdBlock.empty G 0 0 (dvd_zero 30)
  | _, .prim p   => K.prim p
  | _, .seq a b  => (compile K a).seq (compile K b)
  | _, .par a b  => StdBlock.par' K.bump K.bump_fn K.bump_k (compile K a) (compile K b)
  | _, .cast h b => h ▸ compile K b

/-- **The compiled block computes the circuit.** -/
theorem compile_fn (K : BusKit G) :
    ∀ {w : ℕ} (b : Bus w) (x : Fin w → Bool), (compile K b).g.fn x = b.eval x
  | _, .nil, _ => funext fun j => j.elim0
  | _, .prim p, x => K.prim_fn p x
  | _, .seq a b, x => by
    funext j
    show (compile K b).g.fn ((compile K a).g.fn x) j = _
    rw [compile_fn K a, compile_fn K b]
    simp only [Bus.eval, Bus.run_seq]
    refine Bus.run_congr b (fun i hi => ?_) j j.isLt
    simp [hi]
  | _, @Bus.par w₁ w₂ a b, x => by
    funext j
    show (StdBlock.par' _ _ _ (compile K a) (compile K b)).g.fn x j = _
    rw [StdBlock.par'_fn]
    simp only [BFun.par, compile_fn K a, compile_fn K b]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      simp only [Bus.eval, Bus.run_par, Fin.val_castAdd, if_pos i.isLt]
      refine Bus.run_congr a (fun i' hi' => ?_) i i.isLt
      simp [hi', show i' < w₁ + w₂ by omega]
    · rw [Fin.append_right]
      simp only [Bus.eval, Bus.run_par, Fin.val_natAdd]
      rw [if_neg (by omega), show w₁ + (i : ℕ) - w₁ = i by omega]
      refine Bus.run_congr b (fun i' hi' => ?_) i i.isLt
      simp [Bus.shift, hi', show w₁ + i' < w₁ + w₂ by omega]
  | _, .cast rfl b, x => compile_fn K b x

/-- **Every Boolean function is computed by one standard block**, given a
    constant-true input on lane `n`. Outputs are the first `m` lanes. -/
theorem kit_complete (K : BusKit G) {n m : ℕ} (F : BFun n m) :
    ∃ a : ℕ, ∃ B : StdBlock G (n + 1 + a), ∃ hm : m ≤ n + 1 + a,
      ∀ x : Fin (n + 1 + a) → Bool, x ⟨n, by omega⟩ = true →
        ∀ (j : ℕ) (hj : j < m),
          B.g.fn x ⟨j, by omega⟩ = F (fun i => x ⟨i, by omega⟩) ⟨j, hj⟩ := by
  obtain ⟨a, b, hm, hb⟩ := bus_complete F
  refine ⟨a, compile K b, hm, fun x hx j hj => ?_⟩
  rw [compile_fn, Bus.eval, hb _ (by simp [hx, show n < n + 1 + a by omega]) j hj]
  congr 1
  funext i
  simp [show (i : ℕ) < n + 1 + a by omega]

/-- The same, as a statement about Life: after its latency the block holds its
    body again and, on its output lanes, the ships of `F` of the inputs. -/
theorem kit_life (K : BusKit G) {n m : ℕ} (F : BFun n m) :
    ∃ a : ℕ, ∃ B : StdBlock G (n + 1 + a), ∃ hm : m ≤ n + 1 + a,
      ∀ x : Fin (n + 1 + a) → Bool, x ⟨n, by omega⟩ = true →
        step^[B.g.latency] (signals (fun i => G.lane i 0) x ∪ B.g.body)
          = B.g.body ∪ signals (fun i => G.lane i B.X) (B.g.fn x) ∧
        ∀ (j : ℕ) (hj : j < m),
          B.g.fn x ⟨j, by omega⟩ = F (fun i => x ⟨i, by omega⟩) ⟨j, hj⟩ := by
  obtain ⟨a, B, hm, h⟩ := kit_complete K F
  refine ⟨a, B, hm, fun x hx => ⟨?_, h x hx⟩⟩
  have hi : (fun i : Fin (n + 1 + a) => G.lane i 0) = B.g.inp := funext fun i => (B.hinp i).symm
  have ho : (fun i : Fin (n + 1 + a) => G.lane i B.X) = B.g.out := funext fun i => (B.hout i).symm
  rw [hi, ho]
  exact B.g.run x
