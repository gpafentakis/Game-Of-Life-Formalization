import GameOfLifeFormalization.Hardware.Device

/-!
# The register theorem: a train of gliders against a still life

A sliding-block register is a still life (the *constellation*) and a train of gliders on parallel
lanes, each reaction leaving another still life, maybe shifted along the track: a *slow salvo*, so
only the order of the gliders matters. The physics is a finite `Table`, one certificate per (shape,
lane) at the origin; the rest is proved for every table: translation (`iterate_step_translate`),
diagonal separation (`LifeSet.stepSet_iterate_union_farAt`), and `train_run`: at every time the
configuration is the explicit `Table.at s n gs T` (still life or one reaction, plus gliders in
flight). Frame: a glider moves `(+1,+1)` per 4 generations, lane `L` at stage `σ` is
`glider + (σ, σ + L)`, position `n` is `cells + (3n, 3n)`; `Spaced` is the one spacing hypothesis.
-/

open LifeSet Device

namespace Register

/-- Translate a finite pattern. -/
def tr (s : GameState) (d : ℤ × ℤ) : GameState := s.image (· + d)

/-- The diagonal coordinate: a glider advances it by 2 every 4 generations. -/
def dg (p : ℤ × ℤ) : ℤ := p.1 + p.2

/-- Lane `L`, stage `σ`. -/
def gpos (L σ : ℤ) : ℤ × ℤ := (σ, σ + L)

/-- Track position `n`. -/
def bpos (n : ℤ) : ℤ × ℤ := (3 * n, 3 * n)

lemma tr_zero (s : GameState) : tr s (0, 0) = s := by simp [tr, ← Prod.zero_eq_mk]

lemma tr_tr (s : GameState) (a b : ℤ × ℤ) : tr (tr s a) b = tr s (a + b) := by
  simp only [tr, Finset.image_image]; congr 1; funext p; simp [add_assoc]

lemma tr_union (s t : GameState) (d : ℤ × ℤ) : tr (s ∪ t) d = tr s d ∪ tr t d := by
  simp [tr, Finset.image_union]

lemma iterate_tr (s : GameState) (d : ℤ × ℤ) (k : ℕ) : step^[k] (tr s d) = tr (step^[k] s) d :=
  iterate_step_translate s d k

/-- A still pattern, moved, is still. -/
lemma still_tr {s : GameState} (h : step s = s) (d : ℤ × ℤ) : step (tr s d) = tr s d := by
  simpa only [Function.iterate_one, h] using iterate_tr s d 1

lemma mem_tr {s : GameState} {d p : ℤ × ℤ} : p ∈ tr s d ↔ ∃ q ∈ s, q + d = p := by
  simp only [tr, Finset.mem_image]

lemma gpos_add_bpos (L σ n : ℤ) : gpos L σ + bpos n = gpos L (σ + 3 * n) := by
  ext <;> simp [gpos, bpos]
  ring


/-- Cells whose diagonal coordinates differ by at least 6 are far apart. -/
lemma farSets_of_dg {A B : Set (ℤ × ℤ)} (h : ∀ p ∈ A, ∀ q ∈ B, dg q + 6 ≤ dg p) : FarSets A B := by
  intro p hp q hq; have := h p hp q hq; unfold dg at this; unfold Far; omega

/-- A finite reaction table. These are the only cell-level facts.

    * `glider` in phase 0 at stage 0, lane 0. Its 4 phases have diagonal coordinates in `[0, gW]`.
    * `cells s`: the still life of shape `s` at position 0.
    * `react s L = some (s', k)`: a glider on lane `L` turns shape `s` at position 0 into shape `s'`
      at position `k`. The certificate starts with the glider at stage `start` and takes `4 * q`
      generations. During it, every cell has diagonal coordinate at least `lo`.
    * `Lmax`, `K`, `gap`: bounds on lanes and shifts, and the spacing of the train. The three
      `gap_*` fields are linear inequalities. -/
structure Table where
  Shape : Type
  glider : GameState
  gW : ℕ
  glider_run : step^[4] glider = tr glider (1, 1)
  glider_in : ∀ j < 4, ∀ p ∈ step^[j] glider, 0 ≤ dg p ∧ dg p ≤ gW
  glider_rows : ∀ j < 4, ∀ p ∈ step^[j] glider, 0 ≤ p.1
  glider_lanes : ∀ j < 4, ∀ p ∈ step^[j] glider, -2 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 1
  cells : Shape → GameState
  still : ∀ s, step (cells s) = cells s
  react : Shape → ℤ → Option (Shape × ℤ)
  start : ℤ
  q : ℕ
  q_pos : 0 < q
  lo : ℤ
  rlo : ℤ
  llo : ℤ
  lhi : ℤ
  Lmax : ℕ
  K : ℕ
  gap : ℤ
  cert : ∀ s L s' k, react s L = some (s', k) →
    step^[4 * q] (cells s ∪ tr glider (gpos L start)) = tr (cells s') (bpos k)
  cert_in : ∀ s L s' k, react s L = some (s', k) → ∀ j ≤ 4 * q,
    ∀ p ∈ step^[j] (cells s ∪ tr glider (gpos L start)), lo ≤ dg p
  cert_rows : ∀ s L s' k, react s L = some (s', k) → ∀ j ≤ 4 * q,
    ∀ p ∈ step^[j] (cells s ∪ tr glider (gpos L start)), rlo ≤ p.1
  cert_lanes : ∀ s L s' k, react s L = some (s', k) → ∀ j ≤ 4 * q,
    ∀ p ∈ step^[j] (cells s ∪ tr glider (gpos L start)), llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi
  shift_ge : ∀ s L s' k, react s L = some (s', k) → -(K : ℤ) ≤ k
  cells_lanes : ∀ s, ∀ p ∈ cells s, llo ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ lhi
  start_far : ∀ s, ∀ p ∈ cells s, 2 * start + Lmax + gW + 6 ≤ dg p
  gap_glider : 2 * (Lmax : ℤ) + gW + 6 ≤ 2 * gap
  gap_react : 2 * (start - gap + q) + Lmax + gW + 6 ≤ lo
  gap_shift : (q : ℤ) + 3 * K ≤ gap

namespace Table

variable (Tb : Table)

/-- The abstract register: run the reactions of a list of lanes. -/
def run : Tb.Shape → ℤ → List ℤ → Option (Tb.Shape × ℤ)
  | s, n, [] => some (s, n)
  | s, n, L :: Ls => match Tb.react s L with
    | none => none
    | some (s', k) => run s' (n + k) Ls

/-- Every glider of the train meets a shape it has an entry for. -/
def Defined : Tb.Shape → ℤ → List (ℤ × ℤ) → Prop
  | _, _, [] => True
  | s, n, (L, _) :: rest => ∃ s' k, Tb.react s L = some (s', k) ∧ Defined s' (n + k) rest

/-- The train is spaced: lanes are bounded, and each glider is at least `gap`
    stages behind every glider ahead of it. Stages are taken at time 0. -/
def Spaced (gs : List (ℤ × ℤ)) : Prop :=
  (∀ x ∈ gs, |x.1| ≤ Tb.Lmax) ∧ gs.Pairwise fun a b => b.2 + Tb.gap ≤ a.2

/-- The glider of lane `L`, stage `σ` at time 0, after `t` generations. -/
def gl (L σ : ℤ) (t : ℕ) : GameState := tr (step^[t % 4] Tb.glider) (gpos L (σ + (t / 4 : ℕ)))

/-- Gliders in free flight, `t` generations after time 0. -/
def flight : List (ℤ × ℤ) → ℕ → Set (ℤ × ℤ)
  | [], _ => ∅
  | (L, σ) :: rest, t => (Tb.gl L σ t : Set (ℤ × ℤ)) ∪ flight rest t

/-- The time at which a glider of stage `σ` (at time 0) reaches the start of
    its certificate against position `n`. -/
def arrive (n σ : ℤ) : ℕ := 4 * (3 * n + Tb.start - σ).toNat

/-- The reaction of shape `s` at position `n` with a glider on lane `L`, at
    the start of its certificate. -/
def rx (s : Tb.Shape) (n L : ℤ) : GameState :=
  tr (Tb.cells s ∪ tr Tb.glider (gpos L Tb.start)) (bpos n)

/-- **The configuration at time `T`.** Gliders are given by their stage at
    time 0, so the recursion is structural. -/
def cfgAt : Tb.Shape → ℤ → List (ℤ × ℤ) → ℕ → Set (ℤ × ℤ)
  | s, n, [], _ => tr (Tb.cells s) (bpos n)
  | s, n, (L, σ) :: rest, T =>
    if T < Tb.arrive n σ then (tr (Tb.cells s) (bpos n) : Set (ℤ × ℤ)) ∪ Tb.flight ((L, σ) :: rest) T
    else if T < Tb.arrive n σ + 4 * Tb.q then
      (step^[T - Tb.arrive n σ] (Tb.rx s n L) : Set (ℤ × ℤ)) ∪ Tb.flight rest T
    else match Tb.react s L with
      | none => ∅
      | some (s', k) => cfgAt s' (n + k) rest T

lemma glider_iter (a b : ℕ) : step^[4 * a + b] Tb.glider = tr (step^[b] Tb.glider) (a, a) := by
  induction a with
  | zero => simp [tr_zero]
  | succ a ih =>
    rw [show 4 * (a + 1) + b = (4 * a + b) + 4 by ring, Function.iterate_add_apply,
      Tb.glider_run, iterate_tr, ih, tr_tr]
    congr 1

lemma gl_run (L σ : ℤ) (t i : ℕ) : step^[i] (Tb.gl L σ t) = Tb.gl L σ (t + i) := by
  unfold gl
  rw [iterate_tr, ← Function.iterate_add_apply,
    show i + t % 4 = 4 * ((t % 4 + i) / 4) + (t + i) % 4 by omega, glider_iter, tr_tr]
  congr 1
  simp only [gpos, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> push_cast <;> omega

lemma dg_gl {L σ : ℤ} {t : ℕ} {p : ℤ × ℤ} (hp : p ∈ Tb.gl L σ t) :
    2 * (σ + (t / 4 : ℕ)) + L ≤ dg p ∧ dg p ≤ 2 * (σ + (t / 4 : ℕ)) + L + Tb.gW := by
  obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
  have := Tb.glider_in (t % 4) (Nat.mod_lt _ (by norm_num)) r hr
  simp only [dg, gpos, Prod.fst_add, Prod.snd_add] at this ⊢
  omega

lemma mem_flight {gs : List (ℤ × ℤ)} {t : ℕ} {p : ℤ × ℤ} :
    p ∈ Tb.flight gs t ↔ ∃ x ∈ gs, p ∈ Tb.gl x.1 x.2 t := by
  induction gs with
  | nil => simp [flight]
  | cons x gs ih =>
    obtain ⟨L, σ⟩ := x
    simp only [flight, Set.mem_union, Finset.mem_coe, ih, List.mem_cons, exists_eq_or_imp]

/-- The flight is behind its leading stage. -/
lemma dg_flight_le {gs : List (ℤ × ℤ)} {t : ℕ} {σ₀ : ℤ} (hl : ∀ x ∈ gs, |x.1| ≤ Tb.Lmax)
    (hs : ∀ x ∈ gs, x.2 ≤ σ₀) {p : ℤ × ℤ} (hp : p ∈ Tb.flight gs t) :
    dg p ≤ 2 * (σ₀ + (t / 4 : ℕ)) + Tb.Lmax + Tb.gW := by
  obtain ⟨x, hx, hpx⟩ := (Tb.mem_flight).mp hp
  have h₁ := (Tb.dg_gl hpx).2
  have h₂ := hs x hx
  have h₃ := (abs_le.mp (hl x hx)).2
  omega

/-- **Free flight.** A spaced train of gliders flies undisturbed. -/
theorem flight_run {gs : List (ℤ × ℤ)} (hs : Tb.Spaced gs) (t τ : ℕ) :
    stepSet^[τ] (Tb.flight gs t) = Tb.flight gs (t + τ) := by
  induction gs generalizing τ with
  | nil => simp only [flight]; exact Function.iterate_fixed stepSet_empty τ
  | cons x gs ih =>
    obtain ⟨L, σ⟩ := x
    obtain ⟨hl, hp⟩ := hs
    rw [List.pairwise_cons] at hp
    have hl' : ∀ y ∈ gs, |y.1| ≤ Tb.Lmax := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [flight]
    have hrest : ∀ k, stepSet^[k] (Tb.flight gs t) = Tb.flight gs (t + k) := fun k => ih ⟨hl', hp.2⟩ k
    rw [stepSet_iterate_union_farAt τ (fun k _ => ?_), stepSet_iterate_coe, gl_run, hrest]
    rw [stepSet_iterate_coe, gl_run, hrest]
    refine farSets_of_dg fun a ha b hb => ?_
    have h₁ := (Tb.dg_gl ha).1
    have h₂ := Tb.dg_flight_le (σ₀ := σ - Tb.gap) hl' (fun y hy => by have := hp.1 y hy; omega) hb
    have h₃ := (abs_le.mp (hl (L, σ) List.mem_cons_self)).1
    have := Tb.gap_glider
    omega

/-- The constellation at position `n`. -/
abbrev con (s : Tb.Shape) (n : ℤ) : Set (ℤ × ℤ) := (tr (Tb.cells s) (bpos n) : Set (ℤ × ℤ))

lemma con_run (s : Tb.Shape) (n : ℤ) (k : ℕ) : stepSet^[k] (Tb.con s n) = Tb.con s n := by
  rw [stepSet_iterate_coe, iterate_tr, Function.iterate_fixed (Tb.still s)]

lemma dg_con {s : Tb.Shape} {n : ℤ} {p : ℤ × ℤ} (hp : p ∈ Tb.con s n) :
    2 * Tb.start + Tb.Lmax + Tb.gW + 6 + 6 * n ≤ dg p := by
  obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
  have := Tb.start_far s r hr
  simp only [dg, bpos, Prod.fst_add, Prod.snd_add] at this ⊢
  omega

lemma arrive_cast {n σ : ℤ} (h : σ ≤ 3 * n + Tb.start) :
    ((Tb.arrive n σ / 4 : ℕ) : ℤ) = 3 * n + Tb.start - σ := by
  unfold arrive; omega

/-- **Approach.** The constellation sits still while the train flies toward
    it, as long as the leading glider has not reached its certificate. -/
theorem approach_run {s : Tb.Shape} {n L σ : ℤ} {rest : List (ℤ × ℤ)}
    (hs : Tb.Spaced ((L, σ) :: rest)) (t τ : ℕ) (h : t + τ ≤ Tb.arrive n σ) :
    stepSet^[τ] (Tb.con s n ∪ Tb.flight ((L, σ) :: rest) t) =
      Tb.con s n ∪ Tb.flight ((L, σ) :: rest) (t + τ) := by
  rw [stepSet_iterate_union_farAt τ (fun k _ => ?_), con_run, Tb.flight_run hs]
  rw [con_run, Tb.flight_run hs]
  refine farSets_of_dg fun a ha b hb => ?_
  have h₁ := Tb.dg_con ha
  have hp := hs.2
  rw [List.pairwise_cons] at hp
  have h₂ := Tb.dg_flight_le (σ₀ := σ) hs.1 (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · have := hp.1 y hy; have := Tb.gap_glider; omega) hb
  unfold arrive at h
  omega

/-- The reaction of shape `s` at `n` with lane `L`, as a set of cells. -/
lemma rx_iter (s : Tb.Shape) (n L : ℤ) (k : ℕ) :
    step^[k] (Tb.rx s n L) = tr (step^[k] (Tb.cells s ∪ tr Tb.glider (gpos L Tb.start))) (bpos n) :=
  iterate_tr _ _ _

lemma rx_end {s s' : Tb.Shape} {n L k : ℤ} (hr : Tb.react s L = some (s', k)) :
    step^[4 * Tb.q] (Tb.rx s n L) = tr (Tb.cells s') (bpos (n + k)) := by
  rw [rx_iter, Tb.cert s L s' k hr, tr_tr]
  congr 1; ext <;> simp [bpos] <;> ring

lemma gl_arrive {n L σ : ℤ} (h : σ ≤ 3 * n + Tb.start) :
    Tb.gl L σ (Tb.arrive n σ) = tr (tr Tb.glider (gpos L Tb.start)) (bpos n) := by
  have h₀ : Tb.arrive n σ % 4 = 0 := by unfold arrive; omega
  have h₁ := Tb.arrive_cast h
  rw [gl, h₀, tr_tr, gpos_add_bpos, Function.iterate_zero_apply]
  congr 2; omega

/-- At arrival, the constellation and the leading glider are the reaction. -/
lemma con_arrive {s : Tb.Shape} {n L σ : ℤ} {rest : List (ℤ × ℤ)} (h : σ ≤ 3 * n + Tb.start) :
    Tb.con s n ∪ Tb.flight ((L, σ) :: rest) (Tb.arrive n σ) =
      (Tb.rx s n L : Set (ℤ × ℤ)) ∪ Tb.flight rest (Tb.arrive n σ) := by
  simp only [flight, rx, tr_union, Finset.coe_union, Tb.gl_arrive h, con, Set.union_assoc]

/-- **Reaction.** One glider reacts with the constellation while the rest of
    the train, `gap` stages behind, flies on. -/
theorem react_run {s s' : Tb.Shape} {n L σ k : ℤ} {rest : List (ℤ × ℤ)}
    (hs : Tb.Spaced ((L, σ) :: rest)) (hσ : σ ≤ 3 * n + Tb.start)
    (hr : Tb.react s L = some (s', k)) (τ : ℕ) (hτ : τ ≤ 4 * Tb.q) :
    stepSet^[τ] ((Tb.rx s n L : Set (ℤ × ℤ)) ∪ Tb.flight rest (Tb.arrive n σ)) =
      (step^[τ] (Tb.rx s n L) : Set (ℤ × ℤ)) ∪ Tb.flight rest (Tb.arrive n σ + τ) := by
  have hp := hs.2
  rw [List.pairwise_cons] at hp
  have hl' : ∀ y ∈ rest, |y.1| ≤ Tb.Lmax := fun y hy => hs.1 y (List.mem_cons_of_mem _ hy)
  have hrs : Tb.Spaced rest := ⟨hl', hp.2⟩
  rw [stepSet_iterate_union_farAt τ (fun j _ => ?_), stepSet_iterate_coe, Tb.flight_run hrs]
  rw [stepSet_iterate_coe, Tb.flight_run hrs]
  refine farSets_of_dg fun a ha b hb => ?_
  rw [Finset.mem_coe, rx_iter] at ha
  obtain ⟨r, hr', rfl⟩ := mem_tr.mp ha
  have h₁ := Tb.cert_in s L s' k hr j (by omega) r hr'
  have h₂ := Tb.dg_flight_le (σ₀ := σ - Tb.gap) hl' (fun y hy => by have := hp.1 y hy; omega) hb
  have h₃ := Tb.arrive_cast hσ
  have := Tb.gap_react
  simp only [dg, bpos, Prod.fst_add, Prod.snd_add] at h₁ h₂ ⊢
  have : ((Tb.arrive n σ + j) / 4 : ℕ) = Tb.arrive n σ / 4 + j / 4 := by unfold arrive; omega
  have : j / 4 < Tb.q := by omega
  push_cast at *
  omega

lemma cfgAt_pre {s : Tb.Shape} {n L σ : ℤ} {rest : List (ℤ × ℤ)} {T : ℕ} (h : T < Tb.arrive n σ) :
    Tb.cfgAt s n ((L, σ) :: rest) T = Tb.con s n ∪ Tb.flight ((L, σ) :: rest) T := by
  simp [cfgAt, h]

lemma cfgAt_mid {s : Tb.Shape} {n L σ : ℤ} {rest : List (ℤ × ℤ)} {T : ℕ}
    (h₁ : Tb.arrive n σ ≤ T) (h₂ : T < Tb.arrive n σ + 4 * Tb.q) :
    Tb.cfgAt s n ((L, σ) :: rest) T =
      (step^[T - Tb.arrive n σ] (Tb.rx s n L) : Set (ℤ × ℤ)) ∪ Tb.flight rest T := by
  simp [cfgAt, h₂, not_lt.mpr h₁]

lemma cfgAt_post {s s' : Tb.Shape} {n L σ k : ℤ} {rest : List (ℤ × ℤ)} {T : ℕ}
    (hr : Tb.react s L = some (s', k)) (h : Tb.arrive n σ + 4 * Tb.q ≤ T) :
    Tb.cfgAt s n ((L, σ) :: rest) T = Tb.cfgAt s' (n + k) rest T := by
  have h' : ¬T < Tb.arrive n σ := by omega
  simp [cfgAt, h', not_lt.mpr h, hr]

/-- Before the leading glider reaches its certificate, the configuration is
    the constellation plus the train in free flight. -/
lemma cfgAt_world {s : Tb.Shape} {n : ℤ} {gs : List (ℤ × ℤ)} {T : ℕ} (hT : 4 ∣ T)
    (hh : ∀ x ∈ gs, x.2 + (T / 4 : ℕ) ≤ 3 * n + Tb.start) :
    Tb.cfgAt s n gs T = Tb.con s n ∪ Tb.flight gs T := by
  match gs with
  | [] => simp [cfgAt, flight]
  | (L, σ) :: rest =>
    have hσ := hh (L, σ) List.mem_cons_self
    by_cases hlt : T < Tb.arrive n σ
    · exact cfgAt_pre Tb hlt
    · have hT' : T = Tb.arrive n σ := by unfold arrive at hlt ⊢; omega
      have := Tb.q_pos
      rw [cfgAt_mid Tb (by omega) (by omega), hT', Nat.sub_self, Function.iterate_zero_apply,
        con_arrive Tb (by simp at hσ; omega)]

/-- After the head glider's reaction, the rest of the train is still spaced and still behind the
    new head. -/
lemma tail_ok {L σ n k : ℤ} {rest : List (ℤ × ℤ)} {s s' : Tb.Shape} (hs : Tb.Spaced ((L, σ) :: rest))
    (hr : Tb.react s L = some (s', k)) (hσ : σ ≤ 3 * n + Tb.start) : Tb.Spaced rest ∧
    ∀ y ∈ rest, y.2 + ((Tb.arrive n σ + 4 * Tb.q) / 4 : ℕ) ≤ 3 * (n + k) + Tb.start := by
  have hA := Tb.arrive_cast hσ
  have hp := List.pairwise_cons.mp hs.2
  refine ⟨⟨fun y hy => hs.1 y (List.mem_cons_of_mem _ hy), hp.2⟩, fun y hy => ?_⟩
  have := hp.1 y hy; have := Tb.shift_ge s L s' k hr; have := Tb.gap_shift
  have : ((Tb.arrive n σ + 4 * Tb.q) / 4 : ℕ) = Tb.arrive n σ / 4 + Tb.q := by omega
  push_cast [this]; omega

/-- **The register theorem.** A spaced train whose reactions are all in the
    table runs exactly as `cfgAt` says, from any time `T₀` (a multiple of 4)
    at which no glider has yet reached its certificate. -/
theorem train_run : ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (T₀ : ℕ),
    Tb.Spaced gs → Tb.Defined s n gs → 4 ∣ T₀ →
    (∀ x ∈ gs, x.2 + (T₀ / 4 : ℕ) ≤ 3 * n + Tb.start) →
    ∀ τ, stepSet^[τ] (Tb.cfgAt s n gs T₀) = Tb.cfgAt s n gs (T₀ + τ)
  | [], s, n, T₀, _, _, _, _, τ => by simp only [cfgAt]; exact Tb.con_run s n τ
  | (L, σ) :: rest, s, n, T₀, hs, hd, h4, hh, τ => by
    obtain ⟨s', k, hr, hd'⟩ := hd
    have hσ := hh (L, σ) List.mem_cons_self
    simp only at hσ
    have hσ' : σ ≤ 3 * n + Tb.start := by omega
    have hA := Tb.arrive_cast hσ'
    have hA4 : 4 ∣ Tb.arrive n σ := by unfold arrive; omega
    have hT₀ : T₀ ≤ Tb.arrive n σ := by omega
    have hq := Tb.q_pos
    obtain ⟨hrs, hh'⟩ := Tb.tail_ok hs hr hσ'
    -- the three windows, as statements about `cfgAt` at absolute times
    have w₁ : ∀ T, T₀ ≤ T → T ≤ Tb.arrive n σ →
        Tb.cfgAt s n ((L, σ) :: rest) T = Tb.con s n ∪ Tb.flight ((L, σ) :: rest) T := by
      intro T h₁ h₂
      rcases Nat.lt_or_ge T (Tb.arrive n σ) with h | h
      · exact cfgAt_pre Tb h
      · rw [cfgAt_mid Tb h (by omega), show T = Tb.arrive n σ by omega, Nat.sub_self,
          Function.iterate_zero_apply, con_arrive Tb hσ']
    -- phase 1: approach
    rcases Nat.lt_or_ge (T₀ + τ) (Tb.arrive n σ + 1) with h₁ | h₁
    · rw [w₁ T₀ le_rfl hT₀, approach_run Tb hs T₀ τ (by omega), w₁ _ (by omega) (by omega)]
    obtain ⟨τ₁, rfl⟩ : ∃ τ₁, τ = (Tb.arrive n σ - T₀) + τ₁ := ⟨τ - (Tb.arrive n σ - T₀), by omega⟩
    rw [add_comm, Function.iterate_add_apply, w₁ T₀ le_rfl hT₀,
      approach_run Tb hs T₀ _ (by omega), show T₀ + (Tb.arrive n σ - T₀) = Tb.arrive n σ by omega,
      con_arrive Tb hσ']
    -- phase 2: reaction
    rcases Nat.lt_or_ge τ₁ (4 * Tb.q) with h₂ | h₂
    · have e := cfgAt_mid Tb (s := s) (n := n) (σ := σ) (L := L) (rest := rest) (T := Tb.arrive n σ + τ₁)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at e; rw [react_run Tb hs hσ' hr τ₁ h₂.le, ← e]
      congr 1; omega
    obtain ⟨τ₂, rfl⟩ : ∃ τ₂, τ₁ = 4 * Tb.q + τ₂ := ⟨τ₁ - 4 * Tb.q, by omega⟩
    rw [add_comm (4 * Tb.q) τ₂, Function.iterate_add_apply, react_run Tb hs hσ' hr _ le_rfl,
      rx_end Tb hr]
    -- phase 3: the rest of the train, from the new constellation
    have e := train_run rest s' (n + k) (Tb.arrive n σ + 4 * Tb.q) hrs hd' (by omega) hh' τ₂
    rw [cfgAt_world Tb (by omega) hh'] at e
    rw [e, cfgAt_post Tb (σ := σ) (rest := rest) (T := T₀ + (τ₂ + 4 * Tb.q +
      (Tb.arrive n σ - T₀))) hr (by omega)]
    congr 1; omega

/-- When the last reaction of the train is over. -/
def endTime : Tb.Shape → ℤ → List (ℤ × ℤ) → ℕ
  | _, _, [] => 0
  | s, n, (L, σ) :: rest => match Tb.react s L with
    | none => 0
    | some (s', k) => max (Tb.arrive n σ + 4 * Tb.q) (endTime s' (n + k) rest)

/-- **The train settles.** After `endTime`, the register is the constellation
    that the abstract `run` predicts. -/
theorem cfgAt_done : ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (s' : Tb.Shape) (n' : ℤ),
    Tb.run s n (gs.map Prod.fst) = some (s', n') →
    ∀ T, Tb.endTime s n gs ≤ T → Tb.cfgAt s n gs T = Tb.con s' n'
  | [], s, n, s', n', h, T, _ => by
    simp only [run, List.map_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | (L, σ) :: rest, s, n, s', n', h, T, hT => by
    simp only [run, List.map_cons] at h
    rcases hr : Tb.react s L with _ | ⟨s₁, k⟩
    · simp [hr] at h
    · simp only [hr] at h
      simp only [endTime, hr, max_le_iff] at hT
      rw [cfgAt_post Tb hr hT.1]
      exact cfgAt_done rest s₁ (n + k) s' n' h T hT.2

lemma defined_of_run : ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (s' : Tb.Shape) (n' : ℤ),
    Tb.run s n (gs.map Prod.fst) = some (s', n') → Tb.Defined s n gs
  | [], _, _, _, _, _ => trivial
  | (L, σ) :: rest, s, n, s', n', h => by
    simp only [run, List.map_cons] at h
    rcases hr : Tb.react s L with _ | ⟨s₁, k⟩
    · simp [hr] at h
    · simp only [hr] at h
      exact ⟨s₁, k, hr, defined_of_run rest s₁ (n + k) s' n' h⟩

lemma flight_append (xs ys : List (ℤ × ℤ)) (t : ℕ) :
    Tb.flight (xs ++ ys) t = Tb.flight xs t ∪ Tb.flight ys t := by
  induction xs with
  | nil => simp [flight]
  | cons x xs ih => obtain ⟨L, σ⟩ := x; simp only [List.cons_append, flight, ih, Set.union_assoc]

/-- **A glider emitted later.** Appending a glider to the train only adds the glider, as long as at
    time `T` it is still short of its certificate against the final position. So a factory that
    emits a glider at time `T` turns `cfgAt … gs T ∪ glider` into `cfgAt … (gs ++ [glider]) T`. -/
theorem cfgAt_append : ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (s' : Tb.Shape) (n' L σ : ℤ)
    (T : ℕ), Tb.run s n (gs.map Prod.fst) = some (s', n') →
    σ + (T / 4 : ℕ) < 3 * n' + Tb.start →
    Tb.cfgAt s n (gs ++ [(L, σ)]) T = Tb.cfgAt s n gs T ∪ (Tb.gl L σ T : Set (ℤ × ℤ))
  | [], s, n, s', n', L, σ, T, h, hT => by
    simp only [run, List.map_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt : T < Tb.arrive n σ := by unfold arrive; omega
    rw [List.nil_append, cfgAt_pre Tb hlt]
    simp [cfgAt, flight]
  | (L₁, σ₁) :: rest, s, n, s', n', L, σ, T, h, hT => by
    simp only [run, List.map_cons] at h
    rcases hr : Tb.react s L₁ with _ | ⟨s₁, k⟩
    · simp [hr] at h
    simp only [hr] at h
    rw [List.cons_append]
    by_cases h₁ : T < Tb.arrive n σ₁
    · rw [cfgAt_pre Tb h₁, cfgAt_pre Tb h₁, ← List.cons_append, flight_append, Set.union_assoc]
      simp [flight]
    by_cases h₂ : T < Tb.arrive n σ₁ + 4 * Tb.q
    · rw [cfgAt_mid Tb (not_lt.mp h₁) h₂, cfgAt_mid Tb (not_lt.mp h₁) h₂, flight_append,
        Set.union_assoc]
      simp [flight]
    · rw [cfgAt_post Tb hr (not_lt.mp h₂), cfgAt_post Tb hr (not_lt.mp h₂)]
      exact cfgAt_append rest s₁ (n + k) s' n' L σ T h hT

/-- **Split at the first unfinished glider.** At time `T` the configuration is that of the
    unfinished suffix of the train, against the constellation the finished prefix produced. Either
    nothing is left, or the first remaining glider has not yet finished its certificate. -/
theorem cfgAt_split : ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ), Tb.Defined s n gs → ∀ T,
    ∃ k ≤ gs.length, ∃ s' n', Tb.run s n ((gs.take k).map Prod.fst) = some (s', n') ∧
      Tb.cfgAt s n gs T = Tb.cfgAt s' n' (gs.drop k) T ∧
      ∀ L σ rest, gs.drop k = (L, σ) :: rest → T < Tb.arrive n' σ + 4 * Tb.q
  | [], s, n, _, T => ⟨0, le_rfl, s, n, rfl, rfl, by simp⟩
  | (L, σ) :: rest, s, n, hd, T => by
    obtain ⟨s₁, k, hr, hd'⟩ := hd
    by_cases h : T < Tb.arrive n σ + 4 * Tb.q
    · exact ⟨0, Nat.zero_le _, s, n, rfl, rfl, by
        intro L' σ' rest' he; simp only [List.drop_zero, List.cons.injEq, Prod.mk.injEq] at he
        obtain ⟨⟨-, rfl⟩, -⟩ := he; exact h⟩
    · obtain ⟨m, hm, s', n', hr', he, hnext⟩ := cfgAt_split rest s₁ (n + k) hd' T
      refine ⟨m + 1, by simp; omega, s', n', ?_, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, run, hr]; exact hr'
      · rw [cfgAt_post Tb hr (not_lt.mp h), he]; rfl
      · simpa using hnext

/-- The register position after a train, against the number of decrements. -/
lemma run_pos_ge : ∀ (Ls : List ℤ) (s : Tb.Shape) (n : ℤ) (s' : Tb.Shape) (n' : ℤ),
    Tb.run s n Ls = some (s', n') → n - (Ls.length : ℤ) * Tb.K ≤ n'
  | [], s, n, s', n', h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | L :: Ls, s, n, s', n', h => by
    simp only [run] at h
    rcases hr : Tb.react s L with _ | ⟨s₁, k⟩
    · simp [hr] at h
    · simp only [hr] at h
      have := run_pos_ge Ls s₁ (n + k) s' n' h
      have := Tb.shift_ge s L s₁ k hr
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

lemma run_append : ∀ (xs ys : List ℤ) (s : Tb.Shape) (n : ℤ),
    Tb.run s n (xs ++ ys) = (Tb.run s n xs).bind fun p => Tb.run p.1 p.2 ys
  | [], ys, s, n => rfl
  | L :: xs, ys, s, n => by
    simp only [List.cons_append, run]
    rcases Tb.react s L with _ | ⟨s₁, k⟩
    · rfl
    · exact run_append xs ys s₁ (n + k)

/-- A train spaced by `G` above `σ_lo` has at most `(σ - σ_lo)/G` gliders after one at stage `σ`. -/
lemma length_le_of_gap {G : ℕ} {σ_lo : ℤ} : ∀ (σ : ℤ) (rest : List (ℤ × ℤ)), σ_lo ≤ σ →
    (∀ x ∈ rest, x.2 + (G : ℤ) ≤ σ) → rest.Pairwise (fun a b => b.2 + (G : ℤ) ≤ a.2) →
    (∀ x ∈ rest, σ_lo ≤ x.2) → (G : ℤ) * rest.length ≤ σ - σ_lo
  | σ, [], h₀, _, _, _ => by simp; omega
  | σ, x :: rest, h₀, hσ, hp, hl => by
    rw [List.pairwise_cons] at hp
    have h₁ := length_le_of_gap x.2 rest (hl x List.mem_cons_self) hp.1 hp.2
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have h₂ := hσ x List.mem_cons_self
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- In a spaced train that starts upstream, every unfinished glider is still
    short of its certificate against the position reached so far. -/
theorem head_ok : ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (T₀ : ℕ), Tb.Spaced gs → 4 ∣ T₀ →
    (∀ x ∈ gs, x.2 + (T₀ / 4 : ℕ) ≤ 3 * n + Tb.start) →
    ∀ k (s' : Tb.Shape) (n' : ℤ), Tb.run s n ((gs.take k).map Prod.fst) = some (s', n') →
    ∀ L σ rest, gs.drop k = (L, σ) :: rest → σ ≤ 3 * n' + Tb.start
  | [], _, _, _, _, _, _, k, _, _, _, L, σ, rest, hd => by simp at hd
  | (L₁, σ₁) :: rest₁, s, n, T₀, hs, h4, hh, 0, s', n', hr, L, σ, rest, hd => by
    simp only [List.take_zero, List.map_nil, run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [List.drop_zero, List.cons.injEq, Prod.mk.injEq] at hd
    obtain ⟨⟨-, rfl⟩, -⟩ := hd
    have := hh _ List.mem_cons_self; simp only at this; omega
  | (L₁, σ₁) :: rest₁, s, n, T₀, hs, h4, hh, k + 1, s', n', hr, L, σ, rest, hd => by
    simp only [List.take_succ_cons, List.map_cons, run] at hr
    rcases hr₁ : Tb.react s L₁ with _ | ⟨s₁, k₁⟩
    · simp [hr₁] at hr
    simp only [hr₁] at hr
    have hσ := hh (L₁, σ₁) List.mem_cons_self
    simp only at hσ
    have hσ' : σ₁ ≤ 3 * n + Tb.start := by omega
    obtain ⟨hrs, hh'⟩ := Tb.tail_ok hs hr₁ hσ'
    exact head_ok rest₁ s₁ (n + k₁) _ hrs (by unfold arrive; omega) hh' k s' n' hr L σ rest
      (by simpa using hd)

/-- **Value 0 means settled (zero-test timing, G6).** The train is spaced by `G ≥ 3K` stages, with
    every stage at least `σ_lo`. Suppose that at time `T` the margin `T/4 + σ_lo - start - q` is at
    least `3K`. Then the register has settled to its final constellation, or its final position is
    positive. So when the final value is `≤ 0`, the configuration is exactly the final
    constellation. -/
theorem settled_of_final_le (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (s_f : Tb.Shape) (n_f : ℤ)
    (hrun : Tb.run s n (gs.map Prod.fst) = some (s_f, n_f)) (G : ℕ) (hG : 3 * Tb.K ≤ G)
    (hsp : gs.Pairwise fun a b => b.2 + (G : ℤ) ≤ a.2) (σ_lo : ℤ) (hlo : ∀ x ∈ gs, σ_lo ≤ x.2)
    (hs : Tb.Spaced gs) (hh : ∀ x ∈ gs, x.2 ≤ 3 * n + Tb.start)
    (T : ℕ) (hT : 3 * (Tb.K : ℤ) ≤ (T / 4 : ℕ) + σ_lo - Tb.start - Tb.q) (hf : n_f ≤ 0) :
    Tb.cfgAt s n gs T = Tb.con s_f n_f := by
  obtain ⟨k, -, s', n', hr', he, hnext⟩ :=
    Tb.cfgAt_split gs s n (Tb.defined_of_run gs s n s_f n_f hrun) T
  rw [he]
  have hfull := hrun
  rw [← List.take_append_drop k gs, List.map_append, run_append, hr'] at hfull
  simp only [Option.bind_some] at hfull
  rcases hd : gs.drop k with _ | ⟨⟨L, σ⟩, rest⟩
  · rw [hd] at hfull
    simp only [List.map_nil, run, Option.some.injEq, Prod.mk.injEq] at hfull
    obtain ⟨rfl, rfl⟩ := hfull
    rfl
  · exfalso
    have hlt := hnext L σ rest hd
    have hmem : ∀ x ∈ (L, σ) :: rest, x ∈ gs := fun x hx => by
      rw [← List.take_append_drop k gs, hd]; exact List.mem_append_right _ hx
    have hp : ((L, σ) :: rest).Pairwise fun a b => b.2 + (G : ℤ) ≤ a.2 := by
      have := List.Pairwise.sublist (List.drop_sublist k gs) hsp; rwa [hd] at this
    rw [List.pairwise_cons] at hp
    have hσlo := hlo _ (hmem _ List.mem_cons_self)
    have hlen := length_le_of_gap σ rest hσlo hp.1 hp.2 (fun y hy => hlo y (hmem y (List.mem_cons_of_mem _ hy)))
    rw [hd] at hfull
    have hpos := Tb.run_pos_ge _ s' n' s_f n_f hfull
    simp only [List.map_cons, List.length_cons, List.length_map] at hpos
    -- the first unfinished glider has not finished, so the block is far out
    have hσn := Tb.head_ok gs s n 0 hs (dvd_zero 4) (by simpa using hh) k s' n' hr' L σ rest hd
    have harr : (T / 4 : ℕ) < (3 * n' + Tb.start - σ) + Tb.q := by unfold arrive at hlt; omega
    have hK : (0 : ℤ) ≤ Tb.K := by positivity
    have hGK : 3 * (Tb.K : ℤ) ≤ G := by exact_mod_cast hG
    have hr0 : (0 : ℤ) ≤ rest.length := by positivity
    have h₁ : 3 * (Tb.K : ℤ) * rest.length ≤ G * rest.length := mul_le_mul_of_nonneg_right hGK hr0
    have h₂ : n' - ((rest.length : ℤ) * Tb.K + Tb.K) ≤ n_f := by push_cast at hpos; linarith
    simp only at hσlo
    linarith

lemma row_flight {gs : List (ℤ × ℤ)} {t : ℕ} {σ_lo : ℤ} (hlo : ∀ x ∈ gs, σ_lo ≤ x.2)
    {p : ℤ × ℤ} (hp : p ∈ Tb.flight gs t) : σ_lo + (t / 4 : ℕ) ≤ p.1 := by
  obtain ⟨x, hx, hpx⟩ := (Tb.mem_flight).mp hp
  obtain ⟨r, hr, rfl⟩ := mem_tr.mp hpx
  have := Tb.glider_rows (t % 4) (Nat.mod_lt _ (by norm_num)) r hr
  have := hlo x hx; simp only [gpos, Prod.fst_add]; omega

/-- **The probe's rows are clear (G6).** Under a margin of `3K + 3m`, the
    register has settled to its final constellation, or every cell is at
    row `≥ min (3(m+1) + rlo) (σ_lo + T/4)`: the pending reactions are past
    position `m` and the gliders in flight are past stage `σ_lo + T/4`. -/
theorem probe_clear (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (s_f : Tb.Shape) (n_f : ℤ)
    (hrun : Tb.run s n (gs.map Prod.fst) = some (s_f, n_f)) (σ_lo : ℤ) (hlo : ∀ x ∈ gs, σ_lo ≤ x.2)
    (hs : Tb.Spaced gs) (hh : ∀ x ∈ gs, x.2 ≤ 3 * n + Tb.start) (m : ℤ)
    (T : ℕ) (hT : 3 * (Tb.K : ℤ) + 3 * m ≤ (T / 4 : ℕ) + σ_lo - Tb.start - Tb.q) :
    Tb.cfgAt s n gs T = Tb.con s_f n_f ∨
      ∀ p ∈ Tb.cfgAt s n gs T, min (3 * (m + 1) + Tb.rlo) (σ_lo + (T / 4 : ℕ)) ≤ p.1 := by
  obtain ⟨k, -, s', n', hr', he, hnext⟩ :=
    Tb.cfgAt_split gs s n (Tb.defined_of_run gs s n s_f n_f hrun) T
  have hfull := hrun
  rw [← List.take_append_drop k gs, List.map_append, run_append, hr'] at hfull
  simp only [Option.bind_some] at hfull
  rcases hd : gs.drop k with _ | ⟨⟨L, σ⟩, rest⟩
  · left; rw [he, hd]; rw [hd] at hfull
    simp only [List.map_nil, run, Option.some.injEq, Prod.mk.injEq] at hfull
    obtain ⟨rfl, rfl⟩ := hfull; rfl
  · right
    have hlt := hnext L σ rest hd
    have hmem : ∀ x ∈ (L, σ) :: rest, x ∈ gs := fun x hx => by
      rw [← List.take_append_drop k gs, hd]; exact List.mem_append_right _ hx
    have hσlo := hlo _ (hmem _ List.mem_cons_self)
    have hσn := Tb.head_ok gs s n 0 hs (dvd_zero 4) (by simpa using hh) k s' n' hr' L σ rest hd
    have harr : (T / 4 : ℕ) < (3 * n' + Tb.start - σ) + Tb.q := by unfold arrive at hlt; omega
    simp only at hσlo
    have hK : (0 : ℤ) ≤ Tb.K := by positivity
    have hn' : m + 1 ≤ n' := by omega
    rw [hd] at hfull
    simp only [List.map_cons, run] at hfull
    rcases hr₁ : Tb.react s' L with _ | ⟨s₁, k₁⟩
    · simp [hr₁] at hfull
    have hlo' : ∀ x ∈ rest, σ_lo ≤ x.2 := fun x hx => hlo x (hmem x (List.mem_cons_of_mem _ hx))
    intro p hp
    rw [he, hd] at hp
    by_cases h₁ : T < Tb.arrive n' σ
    · rw [cfgAt_pre Tb h₁] at hp
      rcases hp with hp | hp
      · obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
        have := Tb.cert_rows s' L s₁ k₁ hr₁ 0 (Nat.zero_le _) r (by simp [hr])
        simp only [bpos, Prod.fst_add]; omega
      · have := Tb.row_flight (fun x hx => hlo x (hmem x hx)) hp; omega
    · rw [cfgAt_mid Tb (not_lt.mp h₁) hlt] at hp
      rcases hp with hp | hp
      · rw [Finset.mem_coe, rx_iter] at hp
        obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
        have := Tb.cert_rows s' L s₁ k₁ hr₁ _ (by omega) r hr
        simp only [bpos, Prod.fst_add]; omega
      · have := Tb.row_flight hlo' hp; omega

end Table

end Register
