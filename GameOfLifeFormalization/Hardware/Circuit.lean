import GameOfLifeFormalization.Hardware.BoxConfinement
import GameOfLifeFormalization.Logic.BooleanCircuit

/-!
# Composable logic gates

`LGate n m` is a Life pattern with `n` input and `m` output ports computing `BFun n m`: a ship on
each input port `i` with `x i`, and after `latency` generations the body is back with a ship on each
output port `j` with `fn x j`. It is closed under `seq` (wire outputs to inputs, `g₂.fn ∘ g₁.fn`),
`par` (side by side, `BFun.par`) and `translate`, with definitional semantics, so every circuit of a
basis computes the composed function. Gun-free bodies preserve `0`, so completeness uses a
constant-`true` lane. Separations use the `StaysIn` toolkit of `BoxConfinement`.
-/

/-- A port: the place, heading and phase of the LWSS that carries a `true` signal. The ship is the
    canonical `LWSSDir dir` shifted to `phase` and then run `lag` generations. Gate tiles need this
    because their inputs need not arrive at the canonical phase: a fork's copy leaves two generations
    into its period, and a mirror moves the lag by two. -/
structure Port where
  dir   : Direction
  phase : ℤ × ℤ
  lag   : ℕ
  deriving DecidableEq

namespace Port

/-- The ship carrying a `true` signal on this port. -/
def ship (p : Port) : GameState := step^[p.lag] ((LWSSDir p.dir).image (· + p.phase))

/-- The port `M` periods (`4M` generations) further along the ship's heading. -/
def advance (p : Port) (M : ℕ) : Port := ⟨p.dir, p.phase + (M : ℤ) • p.dir.delta, p.lag⟩

/-- The corridor swept by the port's ship during `4M` generations
    (the lag is absorbed by `lag` extra periods). -/
def corridor (p : Port) (M : ℕ) : BoundingBox := ShipBox p.dir p.phase (M + p.lag)

def translate (p : Port) (T : ℤ × ℤ) : Port := ⟨p.dir, p.phase + T, p.lag⟩

lemma ship_travels (p : Port) {M : ℕ} : step^[4*M] p.ship = (p.advance M).ship := by
  unfold ship advance
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    shipDir_travels p.dir p.phase M]

lemma ship_staysIn (p : Port) (M : ℕ) : StaysIn p.ship [p.corridor M] (4*M) :=
  StaysIn.shift (_root_.ship_staysIn p.dir p.phase (M + p.lag) (p.lag + 4*M) (by omega))

lemma ship_translate (p : Port) (T : ℤ × ℤ) : (p.translate T).ship = p.ship.image (· + T) := by
  have h : (LWSSDir p.dir).image (· + (p.phase + T))
      = ((LWSSDir p.dir).image (· + p.phase)).image (· + T) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro q _
    simp only [Function.comp_apply]
    abel
  simp only [ship, translate]
  rw [h, iterate_step_translate]

end Port

/-- The signals present on a family of ports, selected by a Boolean vector. -/
def signals {n : ℕ} (ps : Fin n → Port) (x : Fin n → Bool) : GameState :=
  Finset.univ.biUnion (fun i => if x i then (ps i).ship else ∅)

lemma mem_signals {n : ℕ} {ps : Fin n → Port} {x : Fin n → Bool} {p : ℤ × ℤ} :
    p ∈ signals ps x ↔ ∃ i, x i = true ∧ p ∈ (ps i).ship := by
  simp only [signals, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hx : x i = true
    · exact ⟨i, hx, by simpa [hx] using hi⟩
    · simp [hx] at hi
  · rintro ⟨i, hx, hi⟩
    exact ⟨i, by simpa [hx] using hi⟩

lemma signals_append {n₁ n₂ : ℕ} (ps : Fin n₁ → Port) (qs : Fin n₂ → Port)
    (x : Fin (n₁ + n₂) → Bool) :
    signals (Fin.append ps qs) x
      = signals ps (fun i => x (Fin.castAdd n₂ i)) ∪ signals qs (fun i => x (Fin.natAdd n₁ i)) := by
  ext p
  simp only [Finset.mem_union, mem_signals]
  constructor
  · rintro ⟨i, hx, hp⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, hx, by simpa using hp⟩
    | right j => exact Or.inr ⟨j, hx, by simpa using hp⟩
  · rintro (⟨j, hx, hp⟩ | ⟨j, hx, hp⟩)
    exacts [⟨Fin.castAdd n₂ j, hx, by simpa using hp⟩, ⟨Fin.natAdd n₁ j, hx, by simpa using hp⟩]

lemma signals_append_append {m₁ m₂ : ℕ} (ps : Fin m₁ → Port) (qs : Fin m₂ → Port)
    (y₁ : Fin m₁ → Bool) (y₂ : Fin m₂ → Bool) :
    signals (Fin.append ps qs) (Fin.append y₁ y₂) = signals ps y₁ ∪ signals qs y₂ := by
  rw [signals_append]
  congr 2 <;> funext i <;> simp

/-- A family of patterns, each confined to its own box, with pairwise `BoxSep` boxes: the union
    over any index set evolves component-wise and stays in the boxes. -/
lemma biUnion_confined {ι : Type*} (f : ι → GameState)
    (box : ι → BoundingBox) (N : ℕ)
    (hf : ∀ i, StaysIn (f i) [box i] N)
    (hsep : ∀ i j, i ≠ j → BoxSep (box i) (box j)) (s : Finset ι) :
    (∀ k ≤ N, step^[k] (s.biUnion f) = s.biUnion (fun i => step^[k] (f i))) ∧
    (∀ k ≤ N, ∀ p ∈ step^[k] (s.biUnion f), ∃ i ∈ s, InBox (box i) p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun k _ => ?_, fun k _ p hp => ?_⟩
    · simp [dead_stays_dead (∅ : GameState) k rfl]
    · simp [dead_stays_dead (∅ : GameState) k rfl] at hp
  | @insert a t ha ih =>
    obtain ⟨ihs, ihc⟩ := ih
    have hsplit : ∀ k ≤ N, step^[k] ((insert a t).biUnion f)
        = step^[k] (f a) ∪ step^[k] (t.biUnion f) := by
      intro k hk
      rw [Finset.biUnion_insert]
      refine LifeSet.step_iterate_union fun j hj p hp q hq => ?_
      obtain ⟨b, hb, hpb⟩ := hf a j (by omega) p hp
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, hqi⟩ := ihc j (by omega) q hq
      exact far_of_boxes (hsep a i (fun h => ha (h ▸ hi))) hpb hqi
    refine ⟨fun k hk => ?_, fun k hk p hp => ?_⟩
    · rw [hsplit k hk, ihs k hk, Finset.biUnion_insert]
    · rw [hsplit k hk, Finset.mem_union] at hp
      rcases hp with hp | hp
      · obtain ⟨b, hb, hpb⟩ := hf a k hk p hp
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨a, Finset.mem_insert_self a t, hpb⟩
      · obtain ⟨i, hi, hpi⟩ := ihc k hk p hp
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

lemma StaysIn.coarsen {s : GameState} {bs : List BoundingBox} {N : ℕ} {c : BoundingBox}
    (h : StaysIn s bs N) (hsub : ∀ b ∈ bs, b.Sub c) : StaysIn s [c] N :=
  StaysIn.of_box (h.to_box hsub)

lemma mem_ofFn_iff' {α : Type*} {n : ℕ} {f : Fin n → α} {a : α} :
    a ∈ List.ofFn f ↔ ∃ i, f i = a := by
  simp [List.mem_ofFn]

/-- Two corridors far apart, as a family over `Fin 2`. -/
lemma BoxSep.fin2 {c : Fin 2 → BoundingBox} (h : BoxSep (c 0) (c 1)) :
    ∀ i j, i ≠ j → BoxSep (c i) (c j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm

lemma BoxesSep.ofFn {k : ℕ} {c : Fin k → BoundingBox} {X : List BoundingBox}
    (h : ∀ j, BoxesSep [c j] X) : BoxesSep (List.ofFn c) X := fun a ha b hb => by
  obtain ⟨j, rfl⟩ := mem_ofFn_iff'.mp ha; exact h j _ (List.mem_singleton_self _) b hb

lemma BoxesSep.ofFn_right {k : ℕ} {c : Fin k → BoundingBox} {X : List BoundingBox}
    (h : ∀ j, BoxesSep X [c j]) : BoxesSep X (List.ofFn c) := fun a ha b hb => by
  obtain ⟨j, rfl⟩ := mem_ofFn_iff'.mp hb; exact h j a ha _ (List.mem_singleton_self _)

/-- A logic gate with `n` inputs and `m` outputs, computing `fn`. -/
structure LGate (n m : ℕ) where
  body       : GameState
  inp        : Fin n → Port
  out        : Fin m → Port
  fn         : BFun n m
  latency    : ℕ
  period     : ℕ
  period_pos : 0 < period
  /-- Boxes that hold the idle body. -/
  tight      : List BoundingBox
  /-- Boxes that hold the gate at work. -/
  procs      : List BoundingBox
  /-- The idle body is periodic... -/
  body_periodic : step^[period] body = body
  /-- ...and never leaves its boxes. -/
  body_tight : ∀ k, ∀ p ∈ step^[k] body, ∃ b ∈ tight, InBox b p
  /-- Whatever the inputs, the gate works inside `procs`. -/
  proc : ∀ x, StaysIn (signals inp x ∪ body) procs latency
  /-- The truth table, realised in Life. -/
  run : ∀ x, step^[latency] (signals inp x ∪ body) = body ∪ signals out (fn x)

/-- **A lattice symmetry of Life** that carries ships and boxes along: translations, the quarter
    turn and the mirror are all of this kind, and every gate can be moved by one (`LGate.map`). -/
structure LatticeMap where
  f : ℤ × ℤ → ℤ × ℤ
  comm : ∀ s k, step^[k] (s.image f) = (step^[k] s).image f
  port : Port → Port
  ship : ∀ p, (port p).ship = p.ship.image f
  box : BoundingBox → BoundingBox
  inBox : ∀ {b p}, InBox b p → InBox (box b) (f p)

namespace LatticeMap

variable (σ : LatticeMap)

lemma signals_map {n : ℕ} (ps : Fin n → Port) (x : Fin n → Bool) :
    signals (fun i => σ.port (ps i)) x = (signals ps x).image σ.f := by
  ext p
  simp only [mem_signals, Finset.mem_image, σ.ship]
  constructor
  · rintro ⟨i, hx, q, hq, rfl⟩; exact ⟨q, ⟨i, hx, hq⟩, rfl⟩
  · rintro ⟨q, ⟨i, hx, hq⟩, rfl⟩; exact ⟨i, hx, q, hq, rfl⟩

lemma staysIn {s : GameState} {bs : List BoundingBox} {N : ℕ} (h : StaysIn s bs N) :
    StaysIn (s.image σ.f) (bs.map σ.box) N := by
  intro k hk p hp
  rw [σ.comm, Finset.mem_image] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨b', hb', hqb⟩ := h k hk q hq
  exact ⟨_, List.mem_map_of_mem hb', σ.inBox hqb⟩

end LatticeMap

namespace LGate

variable {n m k n₁ m₁ n₂ m₂ : ℕ}

/-- **A gate without a body**: its ships run in free space, so it has period 1 and no boxes
    when idle. -/
def free (inp : Fin n → Port) (out : Fin m → Port) (fn : BFun n m) (latency : ℕ)
    (procs : List BoundingBox) (proc : ∀ x, StaysIn (signals inp x ∪ ∅) procs latency)
    (run : ∀ x, step^[latency] (signals inp x ∪ ∅) = ∅ ∪ signals out (fn x)) : LGate n m :=
  ⟨∅, inp, out, fn, latency, 1, Nat.one_pos, [], procs, dead_stays_dead ∅ 1 rfl,
    fun k p hp => by rw [dead_stays_dead ∅ k rfl] at hp; simp at hp, proc, run⟩

@[simp, layout] lemma free_tight (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).tight = [] := rfl
@[simp, layout] lemma free_body (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).body = ∅ := rfl
@[simp, layout] lemma free_period (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).period = 1 := rfl
@[simp, layout] lemma free_procs (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).procs = P := rfl
@[simp, layout] lemma free_inp (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).inp = i := rfl
@[simp, layout] lemma free_out (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).out = o := rfl
@[simp, layout] lemma free_fn (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).fn = f := rfl
@[simp, layout] lemma free_latency (i o f L P h₁ h₂) :
    (free (n := n) (m := m) i o f L P h₁ h₂).latency = L := rfl

lemma body_staysIn (g : LGate n m) (N : ℕ) : StaysIn g.body g.tight N :=
  fun k _ p hp => g.body_tight k p hp

lemma idle (g : LGate n m) {N : ℕ} (h : g.period ∣ N) : step^[N] g.body = g.body := by
  obtain ⟨q, rfl⟩ := h
  rw [mul_comm]
  exact periodic_iterate g.body g.period g.body_periodic q

/-- Two bodies in separated boxes form a periodic, confined body. -/
lemma union_body_facts (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂)
    (hsep : BoxesSep g₁.tight g₂.tight) :
    step^[Nat.lcm g₁.period g₂.period] (g₁.body ∪ g₂.body) = g₁.body ∪ g₂.body ∧
    ∀ k, ∀ p ∈ step^[k] (g₁.body ∪ g₂.body), ∃ b ∈ g₁.tight ++ g₂.tight, InBox b p := by
  have hsplit : ∀ N, step^[N] (g₁.body ∪ g₂.body) = step^[N] g₁.body ∪ step^[N] g₂.body :=
    fun N => StaysIn.split (g₁.body_staysIn N) (g₂.body_staysIn N) hsep N le_rfl
  refine ⟨?_, fun k p hp => ?_⟩
  · rw [hsplit, g₁.idle (Nat.dvd_lcm_left _ _), g₂.idle (Nat.dvd_lcm_right _ _)]
  · exact StaysIn.union (g₁.body_staysIn k) (g₂.body_staysIn k) hsep k le_rfl p hp

lemma lcm_pos (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) : 0 < Nat.lcm g₁.period g₂.period :=
  Nat.lcm_pos g₁.period_pos g₂.period_pos

/-- Geometry and timing needed to wire every output of `g₁` into the matching input of `g₂` (both in
    absolute coordinates).

    The wires all take `4M` generations. Corridor `j` is the box swept by the ship from `g₁.out j`
    to `g₂.inp j`. Every pair of components that coexist in time is `BoxSep`-separated: g₁ at work
    / g₂ idle, wires / both idle bodies, wires / each other, g₁ idle / g₂ at work. -/
structure SeqSpec (g₁ : LGate n k) (g₂ : LGate k m) where
  M        : ℕ
  hM       : 1 ≤ M := by (try simp only [consts] at *); omega
  wire     : ∀ j, (g₁.out j).advance M = g₂.inp j
  div₂₁    : g₂.period ∣ g₁.latency
  div₁M    : g₁.period ∣ 4*M := by exact one_dvd _
  div₂M    : g₂.period ∣ 4*M
  div₁₂    : g₁.period ∣ g₂.latency := by exact one_dvd _
  sep_bodies : BoxesSep g₁.tight g₂.tight
  sep_proc₁  : BoxesSep g₁.procs g₂.tight
  sep_proc₂  : BoxesSep g₁.tight g₂.procs
  sep_w₁     : ∀ j, BoxesSep g₁.tight [(g₁.out j).corridor M]
  sep_w₂     : ∀ j, BoxesSep [(g₁.out j).corridor M] g₂.tight
  sep_ww     : ∀ i j, i ≠ j → BoxSep ((g₁.out i).corridor M) ((g₁.out j).corridor M) := by
    exact fun i j h => absurd (Subsingleton.elim i j) h

/-- The wire corridors of a sequential composition. -/
def SeqSpec.corridors {g₁ : LGate n k} {g₂ : LGate k m} (spec : SeqSpec g₁ g₂) : List BoundingBox :=
  List.ofFn fun j => (g₁.out j).corridor spec.M

/-- The boxes of the composite at work: those of its three phases. -/
def SeqSpec.procs {g₁ : LGate n k} {g₂ : LGate k m} (spec : SeqSpec g₁ g₂) : List BoundingBox :=
  (g₁.procs ++ g₂.tight) ++ (g₁.tight ++ (spec.corridors ++ g₂.tight)) ++ (g₁.tight ++ g₂.procs)

/-- The same ship `k` generations later, as a port with lag `< 4`. -/
def _root_.Port.later (p : Port) (k : ℕ) : Port :=
  ⟨p.dir, p.phase + (((p.lag + k) / 4 : ℕ) : ℤ) • p.dir.delta, (p.lag + k) % 4⟩

lemma _root_.Port.ship_later (p : Port) (k : ℕ) : (p.later k).ship = step^[k] p.ship := by
  unfold Port.ship Port.later
  rw [← Function.iterate_add_apply]
  conv_rhs => rw [show k + p.lag = (p.lag + k) % 4 + 4 * ((p.lag + k) / 4) by omega]
  rw [Function.iterate_add_apply, shipDir_travels]

/-- Signals on pairwise far corridors evolve ship by ship. -/
lemma _root_.signals_evolve {n : ℕ} (ps : Fin n → Port) (M : ℕ)
    (hsep : ∀ i j, i ≠ j → BoxSep ((ps i).corridor M) ((ps j).corridor M)) (x : Fin n → Bool) :
    StaysIn (signals ps x) (List.ofFn fun j => (ps j).corridor M) (4*M) ∧
    ∀ t ≤ 4*M, step^[t] (signals ps x) = signals (fun i => (ps i).later t) x := by
  have hf : ∀ j, StaysIn (if x j then (ps j).ship else ∅) [(ps j).corridor M] (4*M) := by
    intro j
    split_ifs
    exacts [(ps j).ship_staysIn M, StaysIn.empty]
  obtain ⟨hs, hc⟩ := biUnion_confined _ _ _ hf hsep Finset.univ
  refine ⟨fun k' hk p hp => ?_, fun t ht => ?_⟩
  · obtain ⟨i, -, hpi⟩ := hc k' hk p hp
    exact ⟨_, mem_ofFn_iff'.mpr ⟨i, rfl⟩, hpi⟩
  · rw [signals, hs t ht, signals]
    apply Finset.biUnion_congr rfl
    intro j _
    split_ifs
    · rw [Port.ship_later]
    · exact dead_stays_dead ∅ _ rfl

/-- The signals on `g₁`'s outputs travel to `g₂`'s inputs, in separate corridors. -/
lemma SeqSpec.wires {g₁ : LGate n k} {g₂ : LGate k m} (spec : SeqSpec g₁ g₂)
    (y : Fin k → Bool) :
    StaysIn (signals g₁.out y) (List.ofFn fun j => (g₁.out j).corridor spec.M) (4*spec.M) ∧
    step^[4*spec.M] (signals g₁.out y) = signals g₂.inp y := by
  obtain ⟨hs, he⟩ := signals_evolve g₁.out spec.M spec.sep_ww y
  refine ⟨hs, ?_⟩
  rw [he _ le_rfl, signals, signals]
  refine Finset.biUnion_congr rfl fun j _ => ?_
  rw [Port.ship_later, Port.ship_travels, spec.wire j]

/-- The composite runs in three phases: g₁ works, the wires carry its outputs,
    g₂ works. Each phase splits into box-separated components. -/
theorem seq_run (g₁ : LGate n k) (g₂ : LGate k m) (spec : SeqSpec g₁ g₂) (x : Fin n → Bool) :
    StaysIn (signals g₁.inp x ∪ (g₁.body ∪ g₂.body)) spec.procs
        (g₁.latency + 4*spec.M + g₂.latency) ∧
    step^[g₁.latency + 4*spec.M + g₂.latency] (signals g₁.inp x ∪ (g₁.body ∪ g₂.body))
      = (g₁.body ∪ g₂.body) ∪ signals g₂.out (g₂.fn (g₁.fn x)) := by
  -- Phase 1: g₁ works, g₂ idles.
  have hP := g₁.proc x
  have hB₂ := g₂.body_staysIn g₁.latency
  have hX : signals g₁.inp x ∪ (g₁.body ∪ g₂.body) = (signals g₁.inp x ∪ g₁.body) ∪ g₂.body := by
    ac_rfl
  have hstep₁ : step^[g₁.latency] (signals g₁.inp x ∪ (g₁.body ∪ g₂.body))
      = g₁.body ∪ (signals g₁.out (g₁.fn x) ∪ g₂.body) := by
    rw [hX, StaysIn.split hP hB₂ spec.sep_proc₁ _ le_rfl, g₁.run x, g₂.idle spec.div₂₁]
    ac_rfl
  have hS₁ : StaysIn (signals g₁.inp x ∪ (g₁.body ∪ g₂.body)) spec.procs g₁.latency := by
    rw [hX]
    exact (StaysIn.union hP hB₂ spec.sep_proc₁).mono fun b => by simp only [SeqSpec.procs, List.mem_append]; tauto
  -- Phase 2: the wires carry g₁'s outputs to g₂'s inputs; both bodies idle.
  obtain ⟨hWs, hWe⟩ := spec.wires (g₁.fn x)
  have hB₂' := g₂.body_staysIn (4*spec.M)
  have hsepW := BoxesSep.ofFn spec.sep_w₂
  have hWB := StaysIn.union hWs hB₂' hsepW
  have hB₁ := g₁.body_staysIn (4*spec.M)
  have hsepA := BoxesSep.append_right.mpr ⟨BoxesSep.ofFn_right spec.sep_w₁, spec.sep_bodies⟩
  have hY := StaysIn.union hB₁ hWB hsepA
  have hstep₂ : step^[4*spec.M] (g₁.body ∪ (signals g₁.out (g₁.fn x) ∪ g₂.body))
      = g₁.body ∪ (signals g₂.inp (g₁.fn x) ∪ g₂.body) := by
    rw [StaysIn.split hB₁ hWB hsepA _ le_rfl, StaysIn.split hWs hB₂' hsepW _ le_rfl, hWe,
      g₁.idle spec.div₁M, g₂.idle spec.div₂M]
  have hS₂ : StaysIn (g₁.body ∪ (signals g₁.out (g₁.fn x) ∪ g₂.body)) spec.procs (4*spec.M) :=
    hY.mono fun b => by simp only [SeqSpec.procs, SeqSpec.corridors, List.mem_append]; tauto
  -- Phase 3: g₂ works, g₁ idles.
  have hB₁' := g₁.body_staysIn g₂.latency
  have hR := g₂.proc (g₁.fn x)
  have hstep₃ : step^[g₂.latency] (g₁.body ∪ (signals g₂.inp (g₁.fn x) ∪ g₂.body))
      = (g₁.body ∪ g₂.body) ∪ signals g₂.out (g₂.fn (g₁.fn x)) := by
    rw [StaysIn.split hB₁' hR spec.sep_proc₂ _ le_rfl, g₂.run (g₁.fn x), g₁.idle spec.div₁₂]
    ac_rfl
  have hS₃ : StaysIn (g₁.body ∪ (signals g₂.inp (g₁.fn x) ∪ g₂.body)) spec.procs g₂.latency :=
    (StaysIn.union hB₁' hR spec.sep_proc₂).mono fun b => by simp only [SeqSpec.procs, List.mem_append]; tauto
  -- Assemble the three phases.
  have hstep₁₂ : step^[g₁.latency + 4*spec.M] (signals g₁.inp x ∪ (g₁.body ∪ g₂.body))
      = g₁.body ∪ (signals g₂.inp (g₁.fn x) ∪ g₂.body) := by
    rw [show g₁.latency + 4*spec.M = 4*spec.M + g₁.latency by ring,
      Function.iterate_add_apply, hstep₁, hstep₂]
  refine ⟨?_, ?_⟩
  · refine (hS₁.append (by rw [hstep₁]; exact hS₂)).append ?_
    rw [hstep₁₂]
    exact hS₃
  · rw [show g₁.latency + 4*spec.M + g₂.latency = g₂.latency + (g₁.latency + 4*spec.M) by ring,
      Function.iterate_add_apply, hstep₁₂, hstep₃]

/-- Wire every output of `g₁` into the matching input of `g₂`. -/
def seq (g₁ : LGate n k) (g₂ : LGate k m) (spec : SeqSpec g₁ g₂) : LGate n m where
  body       := g₁.body ∪ g₂.body
  inp        := g₁.inp
  out        := g₂.out
  fn         := BFun.seq g₁.fn g₂.fn
  latency    := g₁.latency + 4*spec.M + g₂.latency
  period     := Nat.lcm g₁.period g₂.period
  period_pos := lcm_pos g₁ g₂
  tight      := g₁.tight ++ g₂.tight
  procs      := spec.procs
  body_periodic := (union_body_facts g₁ g₂ spec.sep_bodies).1
  body_tight := (union_body_facts g₁ g₂ spec.sep_bodies).2
  proc x     := (seq_run g₁ g₂ spec x).1
  run x      := (seq_run g₁ g₂ spec x).2

@[simp] lemma seq_fn (g₁ : LGate n k) (g₂ : LGate k m) (spec : SeqSpec g₁ g₂) :
    (g₁.seq g₂ spec).fn = g₂.fn ∘ g₁.fn := rfl

/-- Two gates side by side. They must have the same latency (pad with
    wires otherwise) and be far apart while idle and while working. -/
structure ParSpec (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) where
  hlat       : g₁.latency = g₂.latency
  sep_bodies : BoxesSep g₁.tight g₂.tight
  sep_proc   : BoxesSep g₁.procs g₂.procs

theorem par_run (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) (spec : ParSpec g₁ g₂)
    (x : Fin (n₁ + n₂) → Bool) :
    StaysIn (signals (Fin.append g₁.inp g₂.inp) x ∪ (g₁.body ∪ g₂.body)) (g₁.procs ++ g₂.procs)
        g₁.latency ∧
    step^[g₁.latency] (signals (Fin.append g₁.inp g₂.inp) x ∪ (g₁.body ∪ g₂.body))
      = (g₁.body ∪ g₂.body) ∪ signals (Fin.append g₁.out g₂.out) (BFun.par g₁.fn g₂.fn x) := by
  set x₁ : Fin n₁ → Bool := fun i => x (Fin.castAdd n₂ i)
  set x₂ : Fin n₂ → Bool := fun i => x (Fin.natAdd n₁ i)
  have hX : signals (Fin.append g₁.inp g₂.inp) x ∪ (g₁.body ∪ g₂.body)
      = (signals g₁.inp x₁ ∪ g₁.body) ∪ (signals g₂.inp x₂ ∪ g₂.body) := by
    rw [signals_append]
    ac_rfl
  have h₁ := g₁.proc x₁
  have h₂ : StaysIn (signals g₂.inp x₂ ∪ g₂.body) g₂.procs g₁.latency := by
    rw [spec.hlat]; exact g₂.proc x₂
  have hsep : BoxesSep g₁.procs g₂.procs := spec.sep_proc
  rw [hX]
  refine ⟨StaysIn.union h₁ h₂ hsep, ?_⟩
  · rw [StaysIn.split h₁ h₂ hsep _ le_rfl, g₁.run x₁, spec.hlat, g₂.run x₂, BFun.par,
      signals_append_append]
    ac_rfl

/-- Two gates side by side, computing `BFun.par g₁.fn g₂.fn`. -/
def par (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) (spec : ParSpec g₁ g₂) :
    LGate (n₁ + n₂) (m₁ + m₂) where
  body       := g₁.body ∪ g₂.body
  inp        := Fin.append g₁.inp g₂.inp
  out        := Fin.append g₁.out g₂.out
  fn         := BFun.par g₁.fn g₂.fn
  latency    := g₁.latency
  period     := Nat.lcm g₁.period g₂.period
  period_pos := lcm_pos g₁ g₂
  tight      := g₁.tight ++ g₂.tight
  procs      := g₁.procs ++ g₂.procs
  body_periodic := (union_body_facts g₁ g₂ spec.sep_bodies).1
  body_tight := (union_body_facts g₁ g₂ spec.sep_bodies).2
  proc x     := (par_run g₁ g₂ spec x).1
  run x      := (par_run g₁ g₂ spec x).2

@[simp] lemma par_fn (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) (spec : ParSpec g₁ g₂) :
    (g₁.par g₂ spec).fn = BFun.par g₁.fn g₂.fn := rfl

lemma inBox_translate {b : BoundingBox} {p : ℤ × ℤ} (h : InBox b p) (T : ℤ × ℤ) :
    InBox (b.translate T) (p + T) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [InBox, BoundingBox.translate, Prod.fst_add, Prod.snd_add]
  omega

/-- The gate moved by a lattice symmetry: same truth table and latency. -/
def map (σ : LatticeMap) (g : LGate n m) : LGate n m where
  body       := g.body.image σ.f
  inp i      := σ.port (g.inp i)
  out j      := σ.port (g.out j)
  __         := g
  tight      := g.tight.map σ.box
  procs      := g.procs.map σ.box
  body_periodic := by rw [σ.comm, g.body_periodic]
  body_tight k p hp := by
    rw [σ.comm, Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨b, hb, hqb⟩ := g.body_tight k q hq
    exact ⟨_, List.mem_map_of_mem hb, σ.inBox hqb⟩
  proc x := by rw [σ.signals_map, ← Finset.image_union]; exact σ.staysIn (g.proc x)
  run x := by
    rw [σ.signals_map, σ.signals_map, ← Finset.image_union, σ.comm, g.run x, Finset.image_union]

/-- The shift by `T`. -/
def _root_.LatticeMap.shift (T : ℤ × ℤ) : LatticeMap :=
  ⟨(· + T), fun s k => iterate_step_translate s T k, (·.translate T),
    fun p => Port.ship_translate p T, (·.translate T), fun h => inBox_translate h T⟩

lemma _root_.signals_translate {n : ℕ} (ps : Fin n → Port) (x : Fin n → Bool) (T : ℤ × ℤ) :
    signals (fun i => (ps i).translate T) x = (signals ps x).image (· + T) :=
  (LatticeMap.shift T).signals_map ps x

/-- The same gate, shifted by `T`. -/
def translate (g : LGate n m) (T : ℤ × ℤ) : LGate n m := g.map (LatticeMap.shift T)

@[simp] lemma translate_fn (g : LGate n m) (T : ℤ × ℤ) : (g.translate T).fn = g.fn := rfl

end LGate

/-- The quarter turn `(i, j) ↦ (-j, i)` (East ↦ North). -/
def rot90 (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

/-- The heading after a quarter turn. -/
def Direction.ccw : Direction → Direction
  | .east => .north | .north => .west | .west => .south | .south => .east

lemma rot90_add (p q : ℤ × ℤ) : rot90 (p + q) = rot90 p + rot90 q := by
  simp only [rot90, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]

lemma LWSSDir_rot90 (d : Direction) : (LWSSDir d).image rot90 = LWSSDir d.ccw := by
  unfold LWSSDir
  rw [Finset.image_image]
  apply Finset.image_congr
  intro q _
  cases d <;> simp [rot90, Direction.ccw, Direction.rot]

/-- A port after a quarter turn. -/
def Port.rotate (p : Port) : Port := ⟨p.dir.ccw, rot90 p.phase, p.lag⟩

lemma Port.ship_rotate (p : Port) : p.rotate.ship = p.ship.image rot90 := by
  have h : (LWSSDir p.dir.ccw).image (· + rot90 p.phase)
      = ((LWSSDir p.dir).image (· + p.phase)).image rot90 := by
    rw [← LWSSDir_rot90, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro q _
    simp only [Function.comp_apply, rot90_add]
  simp only [Port.ship, Port.rotate]
  rw [h]; exact iterate_step_rotate90 _ _

lemma Port.advance_rotate (p : Port) (M : ℕ) : (p.advance M).rotate = p.rotate.advance M := by
  obtain ⟨d, x, l⟩ := p
  cases d <;> simp [Port.advance, Port.rotate, rot90, Direction.delta, Direction.ccw] <;> ring

lemma inBox_rotate90 {b : BoundingBox} {p : ℤ × ℤ} (h : InBox b p) :
    InBox b.rotate90 (rot90 p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [InBox, BoundingBox.rotate90, rot90]
  omega

/-- The quarter turn as a lattice symmetry. -/
def LatticeMap.rot : LatticeMap :=
  ⟨rot90, iterate_step_rotate90, Port.rotate, Port.ship_rotate, BoundingBox.rotate90, inBox_rotate90⟩

namespace LGate

variable {n m : ℕ}

/-- The same gate, turned a quarter turn counter-clockwise. With `translate`
    this places any gate in any orientation. -/
def rotate (g : LGate n m) : LGate n m := g.map LatticeMap.rot

end LGate

lemma signals_two (p₀ p₁ : Port) (x : Fin 2 → Bool) :
    signals ![p₀, p₁] x = (if x 0 then p₀.ship else ∅) ∪ (if x 1 then p₁.ship else ∅) := by
  rw [signals, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.biUnion_insert,
    Finset.singleton_biUnion]
  rfl

/-- Every two-input vector is one of the four corners. -/
lemma fin2_vec_cases (x : Fin 2 → Bool) :
    x = ![false, false] ∨ x = ![true, false] ∨ x = ![false, true] ∨ x = ![true, true] := by
  have h : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [h]
  cases x 0 <;> cases x 1 <;> simp

lemma signals_zero (ps : Fin 0 → Port) (x : Fin 0 → Bool) : signals ps x = ∅ := by simp [signals]

lemma signals_one (p : Port) (x : Fin 1 → Bool) : signals ![p] x = if x 0 then p.ship else ∅ := by
  rw [signals, show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.singleton_biUnion]
  rfl
