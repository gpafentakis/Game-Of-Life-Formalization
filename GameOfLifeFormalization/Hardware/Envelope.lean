import GameOfLifeFormalization.Hardware.BitCert
import GameOfLifeFormalization.Hardware.Combinators
import GameOfLifeFormalization.Hardware.StdBlock

/-!
# Envelopes

A gate's *envelopes* are short box lists holding its bodies (`T`) and work (`P`); conditions checked
on them hold for the gate (`Covered`, `BoxesSep.of_covered`). `EGate` is a gate with envelopes;
`seq` and `par` compose with side conditions on the envelopes, and `place` puts a gate's input where
its predecessor's signal arrives.
-/

namespace LGate

open BoundingBox

variable {n m k : ℕ}

/-- Every box of `bs` lies in a box of `E`. -/
def Covered (bs E : List BoundingBox) : Prop := ∀ b ∈ bs, ∃ e ∈ E, b.Sub e

instance (bs E : List BoundingBox) : Decidable (Covered bs E) :=
  inferInstanceAs (Decidable (∀ b ∈ bs, ∃ e ∈ E, b.Sub e))

lemma Covered.mono {bs E F : List BoundingBox} (h : Covered bs E) (hEF : ∀ e ∈ E, e ∈ F) :
    Covered bs F := fun b hb => by
  obtain ⟨e, he, hbe⟩ := h b hb; exact ⟨e, hEF e he, hbe⟩

lemma BoxSep.of_sub {b c e f : BoundingBox} (hb : b.Sub e) (hc : c.Sub f) (h : BoxSep e f) :
    BoxSep b c := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  obtain ⟨h5, h6, h7, h8⟩ := hc
  unfold BoxSep at *; omega

lemma BoxesSep.of_covered {as bs E F : List BoundingBox} (hA : Covered as E) (hB : Covered bs F)
    (h : BoxesSep E F) : BoxesSep as bs := by
  intro a ha b hb
  obtain ⟨e, he, hae⟩ := hA a ha
  obtain ⟨f, hf, hbf⟩ := hB b hb
  exact BoxSep.of_sub hae hbf (h e he f hf)

lemma Covered.refl (bs : List BoundingBox) : Covered bs bs := fun b hb =>
  ⟨b, hb, by unfold BoundingBox.Sub; omega⟩

lemma Covered.append {as bs E : List BoundingBox} (ha : Covered as E) (hb : Covered bs E) :
    Covered (as ++ bs) E := fun b h => (List.mem_append.mp h).elim (ha b) (hb b)

lemma Covered.left {as E F : List BoundingBox} (h : Covered as E) : Covered as (E ++ F) :=
  h.mono fun _ he => List.mem_append_left _ he

lemma Covered.right {as E F : List BoundingBox} (h : Covered as F) : Covered as (E ++ F) :=
  h.mono fun _ he => List.mem_append_right _ he

lemma Covered.trans {as bs cs : List BoundingBox} (h₁ : Covered as bs) (h₂ : Covered bs cs) :
    Covered as cs := fun a ha => by
  obtain ⟨b, hb, hab⟩ := h₁ a ha
  obtain ⟨c, hc, hbc⟩ := h₂ b hb
  exact ⟨c, hc, by unfold BoundingBox.Sub at *; omega⟩

/-- The bodies of a sequential composition, covered piecewise. -/
lemma seq_tight_covered {k : ℕ} {g₁ : LGate n k} {g₂ : LGate k m} (sp : SeqSpec g₁ g₂)
    {T₁ T₂ : List BoundingBox} (h₁ : Covered g₁.tight T₁) (h₂ : Covered g₂.tight T₂) :
    Covered (g₁.seq g₂ sp).tight (T₁ ++ T₂) :=
  Covered.append h₁.left h₂.right

/-- The work of a sequential composition, covered piecewise. -/
lemma seq_procs_covered {k : ℕ} {g₁ : LGate n k} {g₂ : LGate k m} (sp : SeqSpec g₁ g₂)
    {T₁ P₁ C T₂ P₂ : List BoundingBox} (h₁T : Covered g₁.tight T₁) (h₁P : Covered g₁.procs P₁)
    (h₂T : Covered g₂.tight T₂) (h₂P : Covered g₂.procs P₂)
    (hC : ∀ j, Covered [(g₁.out j).corridor sp.M] C) :
    Covered (g₁.seq g₂ sp).procs (P₁ ++ T₁ ++ C ++ T₂ ++ P₂) := by
  have lift : ∀ {as X : List BoundingBox}, Covered as X → (∀ e ∈ X, e ∈ P₁ ++ T₁ ++ C ++ T₂ ++ P₂) →
      Covered as (P₁ ++ T₁ ++ C ++ T₂ ++ P₂) := fun h hX => h.mono hX
  have cP₁ := lift h₁P fun e he => by simp only [List.mem_append]; tauto
  have cT₁ := lift h₁T fun e he => by simp only [List.mem_append]; tauto
  have cT₂ := lift h₂T fun e he => by simp only [List.mem_append]; tauto
  have cP₂ := lift h₂P fun e he => by simp only [List.mem_append]; tauto
  have cC : Covered (List.ofFn fun j => (g₁.out j).corridor sp.M) (P₁ ++ T₁ ++ C ++ T₂ ++ P₂) := by
    intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨e, he, hs⟩ := hC j _ (List.mem_singleton_self _)
    exact ⟨e, by simp only [List.mem_append]; tauto, hs⟩
  exact Covered.append (Covered.append (Covered.append cP₁ cT₂)
    (Covered.append cT₁ (Covered.append cC cT₂))) (Covered.append cT₁ cP₂)

/-- The bodies of a parallel composition. -/
lemma par_tight_covered {n₁ m₁ n₂ m₂ : ℕ} {g₁ : LGate n₁ m₁} {g₂ : LGate n₂ m₂} (sp : ParSpec g₁ g₂)
    {T₁ T₂ : List BoundingBox} (h₁ : Covered g₁.tight T₁) (h₂ : Covered g₂.tight T₂) :
    Covered (g₁.par g₂ sp).tight (T₁ ++ T₂) :=
  Covered.append h₁.left h₂.right

/-- The work of a parallel composition. -/
lemma par_procs_covered {n₁ m₁ n₂ m₂ : ℕ} {g₁ : LGate n₁ m₁} {g₂ : LGate n₂ m₂} (sp : ParSpec g₁ g₂)
    {P₁ P₂ : List BoundingBox} (h₁ : Covered g₁.procs P₁) (h₂ : Covered g₂.procs P₂) :
    Covered (g₁.par g₂ sp).procs (P₁ ++ P₂) :=
  Covered.append h₁.left h₂.right

lemma Covered.translate {bs E : List BoundingBox} (h : Covered bs E) (d : ℤ × ℤ) :
    Covered (bs.map (·.translate d)) (E.map (·.translate d)) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨e, he, hs⟩ := h a ha
  refine ⟨e.translate d, List.mem_map_of_mem he, ?_⟩
  unfold BoundingBox.Sub BoundingBox.translate at *
  simp only at *
  omega

/-- A free ship from port `p` for `T` generations. Unlike `rayL`, `T` is any
    number, so the output port can have any lag. -/
def rayT (p : Port) (T : ℕ) : LGate 1 1 :=
  free (![p]) (![p.later T]) id T ([p.corridor ((T + 3) / 4)])
    (fun x => by
      rw [signals_one, Finset.union_empty]
      cases x 0
      exacts [StaysIn.empty, (Port.ship_staysIn p ((T + 3) / 4)).mono_time (by omega)])
    (fun x => by
      rw [signals_one, signals_one, Finset.union_empty, Finset.empty_union]
      cases hx : x 0 <;> simp only [id_eq, hx, if_true, if_false, Bool.false_eq_true]
      exacts [dead_stays_dead ∅ _ rfl, (Port.ship_later p T).symm])

lemma signals_perm (ps : Fin m → Port) (y : Fin m → Bool) (e : Equiv.Perm (Fin m)) :
    signals (ps ∘ e) (y ∘ e) = signals ps y := by
  ext p
  simp only [mem_signals, Function.comp]
  exact e.exists_congr_left.trans (by simp)

/-- **Outputs reordered**: output `j` is the old output `e j`. -/
def permOut (g : LGate n m) (e : Equiv.Perm (Fin m)) : LGate n m where
  __         := g
  out        := g.out ∘ e
  fn         := fun x => g.fn x ∘ e
  run x      := by rw [g.run x, signals_perm]

/-- A gate with its envelopes. -/
structure EGate (n m : ℕ) where
  g  : LGate n m
  T  : List BoundingBox
  P  : List BoundingBox
  hT : Covered g.tight T
  hP : Covered g.procs P

namespace EGate

/-- A gate with its own boxes as envelopes. -/
def of (g : LGate n m) : EGate n m := ⟨g, g.tight, g.procs, Covered.refl _, Covered.refl _⟩

def translate (A : EGate n m) (d : ℤ × ℤ) : EGate n m :=
  ⟨A.g.translate d, A.T.map (·.translate d), A.P.map (·.translate d),
    by exact A.hT.translate d, by exact A.hP.translate d⟩

/-- `A` moved so that its input `i` sits at `p`. -/
def place (A : EGate n m) (i : Fin n) (p : ℤ × ℤ) : EGate n m := A.translate (p - (A.g.inp i).phase)

/-- The wires of `M` periods from `A`'s outputs. -/
def wires (A : EGate n k) (M : ℕ) : List BoundingBox := List.ofFn fun j => (A.g.out j).corridor M

/-- `A`'s outputs, `M` periods on, are `B`'s inputs (checked by `rfl`). -/
abbrev Wired (A : EGate n k) (M : ℕ) (B : EGate k m) : Prop :=
  List.ofFn (fun j => (A.g.out j).advance M) = List.ofFn B.g.inp

/-- What else joining `A` to `B` by wires of `M` periods needs, as one decidable
    proposition: the clocks agree, and envelopes and wires are apart. -/
def Joins (A : EGate n k) (M : ℕ) (B : EGate k m) : Prop :=
  1 ≤ M ∧ (B.g.period ∣ A.g.latency ∧ A.g.period ∣ 4 * M ∧ B.g.period ∣ 4 * M ∧
    A.g.period ∣ B.g.latency) ∧
  (BoxesSep A.T B.T ∧ BoxesSep A.P B.T ∧ BoxesSep A.T B.P ∧ BoxesSep A.T (A.wires M) ∧
    BoxesSep (A.wires M) B.T ∧
    ∀ i j, i ≠ j → BoxSep ((A.g.out i).corridor M) ((A.g.out j).corridor M))

/-- **`A`, wires of `M` periods, then `B`.** -/
def seq (A : EGate n k) (B : EGate k m) (M : ℕ) (hw : A.Wired M B := by simp only [ports] <;> decide)
    (h : A.Joins M B := by simp only [envelope, ports] <;> and_intros <;> decide) : EGate n m :=
  have hW : ∀ j, Covered [(A.g.out j).corridor M] (A.wires M) := fun j b hb =>
    ⟨b, by rw [List.mem_singleton.mp hb]; exact List.mem_ofFn.mpr ⟨j, rfl⟩, by
      unfold BoundingBox.Sub; omega⟩
  let hs := h.2.2
  let sp : SeqSpec A.g B.g :=
    { M := M, hM := h.1, wire := congrFun (List.ofFn_inj.mp hw), div₂₁ := h.2.1.1,
      div₁M := h.2.1.2.1, div₂M := h.2.1.2.2.1, div₁₂ := h.2.1.2.2.2,
      sep_bodies := BoxesSep.of_covered A.hT B.hT hs.1,
      sep_proc₁ := BoxesSep.of_covered A.hP B.hT hs.2.1,
      sep_proc₂ := BoxesSep.of_covered A.hT B.hP hs.2.2.1,
      sep_w₁ := fun j => BoxesSep.of_covered A.hT (hW j) hs.2.2.2.1,
      sep_w₂ := fun j => BoxesSep.of_covered (hW j) B.hT hs.2.2.2.2.1,
      sep_ww := hs.2.2.2.2.2 }
  ⟨A.g.seq B.g sp, A.T ++ B.T, A.P ++ A.T ++ A.wires M ++ B.T ++ B.P,
    seq_tight_covered sp A.hT B.hT, seq_procs_covered sp A.hT A.hP B.hT B.hP hW⟩

/-- Where `A`'s output `j` arrives `M` periods on. -/
abbrev at_ (A : EGate n k) (j : Fin k) (M : ℕ) : Port := (A.g.out j).advance M

/-- `A`, then `B` moved to where `A`'s first output arrives `M` periods on. -/
def next (A : EGate n (k + 1)) (M : ℕ) (B : EGate (k + 1) m)
    (hw : A.Wired M (B.place 0 (A.at_ 0 M).phase) := by simp only [ports] <;> decide)
    (h : A.Joins M (B.place 0 (A.at_ 0 M).phase) := by simp only [envelope, ports] <;> and_intros <;> decide) : EGate n m :=
  A.seq _ M hw h

/-- A free ship from `p` for `T` generations. -/
def ray (p : Port) (T : ℕ) : EGate 1 1 := of (rayT p T)

/-- `A`, then a ray of `T` generations from where its output arrives `M` periods on. -/
def ext (A : EGate n 1) (M T : ℕ) (h : A.Joins M (ray (A.at_ 0 M) T) := by simp only [envelope, ports] <;> and_intros <;> decide) : EGate n 1 :=
  A.seq _ M rfl h

/-- `A`, then an east ray from where its output arrives `M` periods on to column `X`. -/
def toCol (A : EGate n 1) (M : ℕ) (X : ℤ)
    (h : A.Joins M (ray (A.at_ 0 M) (2 * (X - (A.at_ 0 M).phase.2)).toNat) := by simp only [envelope, ports] <;> and_intros <;> decide) :
    EGate n 1 :=
  A.seq _ M rfl h

/-- What putting `A` beside `B` needs: equal latencies, envelopes apart. -/
def ParOK {n₁ m₁ n₂ m₂ : ℕ} (A : EGate n₁ m₁) (B : EGate n₂ m₂) : Prop :=
  A.g.latency = B.g.latency ∧ BoxesSep A.T B.T ∧ BoxesSep A.P B.P

/-- **`A` beside `B`.** -/
def par {n₁ m₁ n₂ m₂ : ℕ} (A : EGate n₁ m₁) (B : EGate n₂ m₂) (h : A.ParOK B := by simp only [envelope, ports] <;> and_intros <;> decide) :
    EGate (n₁ + n₂) (m₁ + m₂) :=
  let sp : ParSpec A.g B.g :=
    ⟨h.1, BoxesSep.of_covered A.hT B.hT h.2.1, BoxesSep.of_covered A.hP B.hP h.2.2⟩
  ⟨A.g.par B.g sp, A.T ++ B.T, A.P ++ B.P, par_tight_covered sp A.hT B.hT,
    par_procs_covered sp A.hP B.hP⟩

/-- `A`, then rays of `T` generations on both its outputs. -/
def ext2 (A : EGate n 2) (M T : ℕ) (hp : (ray (A.at_ 0 M) T).ParOK (ray (A.at_ 1 M) T) := by simp only [envelope, ports] <;> and_intros <;> decide)
    (h : A.Joins M ((ray (A.at_ 0 M) T).par (ray (A.at_ 1 M) T) hp) := by simp only [envelope, ports] <;> and_intros <;> decide) : EGate n 2 :=
  A.seq _ M rfl h

/-- `A` with its two outputs listed the other way round. -/
def swapOut (A : EGate n 2) : EGate n 2 := ⟨A.g.permOut (Equiv.swap 0 1), A.T, A.P, A.hT, A.hP⟩

/-! The ports, clocks and envelopes of a composite, unfolded by `simp only [envelope]`, so
that a joint's side conditions become small facts about numerals. -/

section unfold
variable {n₁ m₁ n₂ m₂ : ℕ}

@[ports] lemma of_g (g : LGate n m) : (of g).g = g := rfl
@[envelope] lemma of_T (g : LGate n m) : (of g).T = g.tight := rfl
@[envelope] lemma of_P (g : LGate n m) : (of g).P = g.procs := rfl
@[envelope] lemma translate_T (A : EGate n m) (d) : (A.translate d).T = A.T.map (·.translate d) :=
  rfl
@[envelope] lemma translate_P (A : EGate n m) (d) : (A.translate d).P = A.P.map (·.translate d) :=
  rfl
@[ports] lemma translate_out (A : EGate n m) (d j) :
    (A.translate d).g.out j = (A.g.out j).translate d := rfl
@[ports] lemma translate_inp (A : EGate n m) (d j) :
    (A.translate d).g.inp j = (A.g.inp j).translate d := rfl
@[envelope] lemma seq_T (A : EGate n k) (B : EGate k m) (M hw h) : (A.seq B M hw h).T = A.T ++ B.T :=
  rfl
@[envelope] lemma seq_P (A : EGate n k) (B : EGate k m) (M hw h) :
    (A.seq B M hw h).P = A.P ++ A.T ++ A.wires M ++ B.T ++ B.P := rfl
@[ports] lemma seq_out (A : EGate n k) (B : EGate k m) (M hw h j) :
    (A.seq B M hw h).g.out j = B.g.out j := rfl
@[ports] lemma seq_inp (A : EGate n k) (B : EGate k m) (M hw h j) :
    (A.seq B M hw h).g.inp j = A.g.inp j := rfl
@[envelope] lemma par_T (A : EGate n₁ m₁) (B : EGate n₂ m₂) (h) : (A.par B h).T = A.T ++ B.T := rfl
@[envelope] lemma par_P (A : EGate n₁ m₁) (B : EGate n₂ m₂) (h) : (A.par B h).P = A.P ++ B.P := rfl
@[ports] lemma par_out₀ (A : EGate n₁ 1) (B : EGate n₂ m₂) (h) :
    (A.par B h).g.out 0 = A.g.out 0 := rfl
@[ports] lemma par_out₁ (A : EGate n₁ 1) (B : EGate n₂ 1) (h) :
    (A.par B h).g.out 1 = B.g.out 0 := rfl
@[ports] lemma par_inp₀ (A : EGate 1 m₁) (B : EGate n₂ m₂) (h) :
    (A.par B h).g.inp 0 = A.g.inp 0 := rfl
@[ports] lemma par_inp₁ (A : EGate 1 m₁) (B : EGate 1 m₂) (h) :
    (A.par B h).g.inp 1 = B.g.inp 0 := rfl
@[envelope] lemma swapOut_T (A : EGate n 2) : A.swapOut.T = A.T := rfl
@[envelope] lemma swapOut_P (A : EGate n 2) : A.swapOut.P = A.P := rfl
@[ports] lemma swapOut_out (A : EGate n 2) : A.swapOut.g.out 0 = A.g.out 1 ∧
    A.swapOut.g.out 1 = A.g.out 0 := ⟨rfl, rfl⟩
@[ports] lemma swapOut_inp (A : EGate n 2) (j) : A.swapOut.g.inp j = A.g.inp j := rfl
@[envelope, ports] lemma ray_g (p : Port) (T : ℕ) : (ray p T).g.inp 0 = p ∧ (ray p T).g.out 0 = p.later T ∧
    (ray p T).g.latency = T ∧ (ray p T).g.period = 1 ∧ (ray p T).T = [] ∧
    (ray p T).P = [p.corridor ((T + 3) / 4)] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[envelope, ports] lemma phantom_ports (p : Port) (L : ℕ) :
    (LGate.phantom p L).out 0 = p ∧ (LGate.phantom p L).latency = L ∧ (LGate.phantom p L).period = 1 ∧
    (LGate.phantom p L).tight = [] ∧ (LGate.phantom p L).procs = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

end unfold

attribute [envelope] place next ext ext2 toCol Joins ParOK BoxesSep.append_left
  BoxesSep.append_right List.forall_mem_append

attribute [ports] place next ext ext2 toCol Wired at_ Port.advance Port.translate Port.later
  Direction.delta Prod.mk_add_mk Prod.mk_sub_mk Prod.smul_mk smul_eq_mul List.ofFn_succ
  List.ofFn_zero Fin.succ_zero_eq_one BusGeom.lane Nat.cast_ofNat Nat.cast_zero Nat.cast_one
  Nat.reduceAdd Nat.reduceMul Nat.reduceSub Nat.reduceDiv Nat.reduceMod Int.reduceAdd Int.reduceMul
  Int.reduceSub Int.reduceNeg Int.reduceToNat

end EGate

end LGate

namespace BusGeom

variable (G : BusGeom)

/-- The band conditions hold for a gate when they hold for its envelopes. -/
lemma band_of {w : ℕ} {lo hi : ℤ} {bs E : List BoundingBox} (hc : LGate.Covered bs E)
    (h : ∀ e ∈ E, G.Band w lo hi e) : ∀ b ∈ bs, G.Band w lo hi b := fun b hb => by
  obtain ⟨e, he, h1, h2, h3, h4⟩ := hc b hb
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h e he
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

end BusGeom
