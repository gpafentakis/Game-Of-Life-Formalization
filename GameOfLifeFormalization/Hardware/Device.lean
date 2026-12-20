import GameOfLifeFormalization.Hardware.Circuit

/-!
# Stateful gates and loops

A *stateful gate* (`SGate`) has a body depending on a state, with one run lemma per
tick, `stepSet^[T] (signals inp x ∪ body s) = body (δ s x) ∪ signals out (o s x)`, and `idle`
without inputs. Bodies are cell sets (a register's region is unbounded). Ticks are multiples of 60.

* `stepSet_iterate_union_far`: far-apart sets evolve separately, the one separation fact used.
* `SGate.seq`: one gate then the other, with three separations (each working region against the
  other's idle region, and the two idle regions).
* `SGate.loop`: outputs equal to inputs run tick after tick.
* `SGate.ofLGate`: every `LGate` of period dividing 60 is a one-state `SGate`.
-/

open LifeSet

namespace LGate

variable {n m k : ℕ}

/-- The input of `g` when only the inputs `ι` are fed. -/
def extIn (ι : Fin k → Fin n) (y : Fin k → Bool) : Fin n → Bool :=
  fun i => decide (∃ j, ι j = i ∧ y j = true)

lemma signals_extIn (ps : Fin n → Port) (ι : Fin k → Fin n) (y : Fin k → Bool) :
    signals ps (extIn ι y) = signals (ps ∘ ι) y := by
  ext p
  simp only [mem_signals, extIn, decide_eq_true_eq, Function.comp]
  all_goals grind

/-- **Only the inputs `ι` fed.** -/
def fixIn (g : LGate n m) (ι : Fin k → Fin n) : LGate k m where
  __         := g
  inp        := g.inp ∘ ι
  fn y       := g.fn (extIn ι y)
  proc y     := by rw [← signals_extIn]; exact g.proc _
  run y      := by rw [← signals_extIn]; exact g.run _

@[simp] lemma fixIn_latency (g : LGate n m) (ι : Fin k → Fin n) :
    (g.fixIn ι).latency = g.latency := rfl
lemma fixIn_fn (g : LGate n m) (ι : Fin k → Fin n) (y : Fin k → Bool) :
    (g.fixIn ι).fn y = g.fn (extIn ι y) := rfl

lemma extIn_apply (ι : Fin k → Fin n) (hι : Function.Injective ι) (y : Fin k → Bool) (j : Fin k) :
    extIn ι y (ι j) = y j := by
  simp only [extIn]
  cases h : y j
  all_goals grind

end LGate

namespace Device

/-- Every cell of `A` is far from every cell of `B`. -/
def FarSets (A B : Set (ℤ × ℤ)) : Prop := ∀ p ∈ A, ∀ q ∈ B, Far p q

lemma FarSets.symm {A B : Set (ℤ × ℤ)} (h : FarSets A B) : FarSets B A := by
  intro p hp q hq; have := h q hq p hp; unfold Far at *; omega

lemma FarSets.mono {A B A' B' : Set (ℤ × ℤ)} (h : FarSets A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    FarSets A' B' := fun p hp q hq => h p (hA hp) q (hB hq)

lemma FarSets.union_left {A A' B : Set (ℤ × ℤ)} (h : FarSets A B) (h' : FarSets A' B) :
    FarSets (A ∪ A') B := by
  rintro p (hp | hp) q hq
  exacts [h p hp q hq, h' p hp q hq]

lemma FarSets.union_right {A B B' : Set (ℤ × ℤ)} (h : FarSets A B) (h' : FarSets A B') :
    FarSets A (B ∪ B') := (h.symm.union_left h'.symm).symm

/-- Two sets that stay in far-apart regions for `N` generations evolve
    separately for those generations. -/
theorem stepSet_iterate_union_far {A B RA RB : Set (ℤ × ℤ)} (N : ℕ)
    (hA : ∀ k < N, stepSet^[k] A ⊆ RA) (hB : ∀ k < N, stepSet^[k] B ⊆ RB) (hR : FarSets RA RB) :
    stepSet^[N] (A ∪ B) = stepSet^[N] A ∪ stepSet^[N] B :=
  stepSet_iterate_union_farAt N fun k hk => hR.mono (hA k hk) (hB k hk)

/-- Many sets that stay in pairwise far-apart regions evolve separately. -/
theorem stepSet_iterate_iUnion_far {ι : Type*} {A R : ι → Set (ℤ × ℤ)} (N : ℕ)
    (hA : ∀ i, ∀ k < N, stepSet^[k] (A i) ⊆ R i) (hR : ∀ i j, i ≠ j → FarSets (R i) (R j)) :
    stepSet^[N] (⋃ i, A i) = ⋃ i, stepSet^[N] (A i) :=
  stepSet_iterate_iUnion_set A N fun k hk i j hij => (hR i j hij).mono (hA i k hk) (hA j k hk)

/-- The signal ships as a set of cells. -/
abbrev sig {n : ℕ} (ps : Fin n → Port) (x : Fin n → Bool) : Set (ℤ × ℤ) := (signals ps x : _)

/-- A placed Life pattern with a state, run one tick at a time. -/
structure SGate (n m : ℕ) where
  /-- The states. -/
  S : Type
  /-- The cells in state `s`, between ticks. -/
  body : S → Set (ℤ × ℤ)
  inp : Fin n → Port
  out : Fin m → Port
  /-- The tick length. -/
  T : ℕ
  hT : Kit.period ∣ T
  /-- The next state. -/
  δ : S → (Fin n → Bool) → S
  /-- The outputs. -/
  o : S → (Fin n → Bool) → Fin m → Bool
  /-- Evolution without inputs. -/
  idle : S → ℕ → S
  /-- Where the body is, at every generation, without inputs. -/
  tight : Set (ℤ × ℤ)
  /-- Where the gate works during a tick. -/
  procs : Set (ℤ × ℤ)
  /-- The inputs the gate is specified for, in each state (a register takes only valid commands). -/
  ok : S → (Fin n → Bool) → Prop
  idle_run : ∀ s k, Kit.period ∣ k → stepSet^[k] (body s) = body (idle s k)
  idle_in : ∀ s k, stepSet^[k] (body s) ⊆ tight
  run : ∀ s x, ok s x → stepSet^[T] (sig inp x ∪ body s) = body (δ s x) ∪ sig out (o s x)
  run_in : ∀ s x, ok s x → ∀ k, k ≤ T → stepSet^[k] (sig inp x ∪ body s) ⊆ procs

/-- Outputs outside `κ` are silent: they carry no glider. -/
lemma signals_keep {m k : ℕ} (ps : Fin m → Port) (κ : Fin k → Fin m) (y : Fin m → Bool)
    (h : ∀ j, y j = true → ∃ i, κ i = j) : signals ps y = signals (ps ∘ κ) (y ∘ κ) := by
  ext p
  simp only [mem_signals, Function.comp]
  all_goals grind

namespace SGate

variable {n m k : ℕ}

/-- First phase of a sequential composition: `A` works on the input while `B`
    idles. Afterwards `A`'s outputs are `B`'s inputs. -/
lemma seq_phase (A : SGate n m) (B : SGate m k) (hio : A.out = B.inp)
    (h₁ : FarSets A.procs B.tight) (a : A.S) (b : B.S) (x : Fin n → Bool) (ha : A.ok a x) :
    stepSet^[A.T] (sig A.inp x ∪ (A.body a ∪ B.body b)) =
      (sig B.inp (A.o a x) ∪ B.body (B.idle b A.T)) ∪ A.body (A.δ a x) := by
  rw [← Set.union_assoc, stepSet_iterate_union_far A.T (fun i hi => A.run_in a x ha i (by omega))
    (fun i _ => B.idle_in b i) h₁, A.run a x ha, B.idle_run b A.T A.hT, hio]
  ext p; simp only [Set.mem_union]; tauto

/-- **Sequential composition.** `A` works while `B` idles, then `B` works on
    `A`'s outputs while `A` idles. -/
def seq (A : SGate n m) (B : SGate m k) (hio : A.out = B.inp)
    (h₁ : FarSets A.procs B.tight) (h₂ : FarSets A.tight B.procs)
    (h₃ : FarSets A.tight B.tight) : SGate n k where
  S := A.S × B.S
  body s := A.body s.1 ∪ B.body s.2
  inp := A.inp
  out := B.out
  T := A.T + B.T
  hT := dvd_add A.hT B.hT
  δ s x := (A.idle (A.δ s.1 x) B.T, B.δ (B.idle s.2 A.T) (A.o s.1 x))
  o s x := B.o (B.idle s.2 A.T) (A.o s.1 x)
  idle s j := (A.idle s.1 j, B.idle s.2 j)
  tight := A.tight ∪ B.tight
  procs := A.procs ∪ B.tight ∪ (A.tight ∪ B.procs)
  ok s x := A.ok s.1 x ∧ B.ok (B.idle s.2 A.T) (A.o s.1 x)
  idle_run s j hj := by
    rw [stepSet_iterate_union_far j (fun i _ => A.idle_in s.1 i) (fun i _ => B.idle_in s.2 i) h₃,
      A.idle_run s.1 j hj, B.idle_run s.2 j hj]
  idle_in s j := by
    rw [stepSet_iterate_union_far j (fun i _ => A.idle_in s.1 i) (fun i _ => B.idle_in s.2 i) h₃]
    exact Set.union_subset_union (A.idle_in s.1 j) (B.idle_in s.2 j)
  run s x h := by
    rw [add_comm A.T B.T, Function.iterate_add_apply, seq_phase A B hio h₁ _ _ _ h.1,
      stepSet_iterate_union_far B.T (fun i hi => B.run_in _ _ h.2 i (by omega))
        (fun i _ => A.idle_in _ i) h₂.symm, B.run _ _ h.2, A.idle_run _ B.T B.hT]
    ext p; simp only [Set.mem_union]; tauto
  run_in s x h j hj := by
    by_cases hj' : j ≤ A.T
    · rw [← Set.union_assoc, stepSet_iterate_union_far j
        (fun i hi => A.run_in s.1 x h.1 i (by omega)) (fun i _ => B.idle_in s.2 i) h₁]
      intro p hp
      rcases hp with hp | hp
      exacts [Or.inl (Or.inl (A.run_in s.1 x h.1 j hj' hp)), Or.inl (Or.inr (B.idle_in s.2 j hp))]
    · obtain ⟨i, rfl⟩ : ∃ i, j = A.T + i := ⟨j - A.T, by omega⟩
      rw [add_comm A.T i, Function.iterate_add_apply, seq_phase A B hio h₁ _ _ _ h.1,
        stepSet_iterate_union_far i (fun l hl => B.run_in _ _ h.2 l (by omega))
          (fun l _ => A.idle_in _ l) h₂.symm]
      intro p hp
      rcases hp with hp | hp
      · exact Or.inr (Or.inr (B.run_in _ _ h.2 i (by omega) hp))
      · exact Or.inr (Or.inl (A.idle_in _ i hp))

lemma sig_append {n₁ n₂ : ℕ} (ps : Fin n₁ → Port) (qs : Fin n₂ → Port) (x : Fin (n₁ + n₂) → Bool) :
    sig (Fin.append ps qs) x =
      sig ps (fun i => x (Fin.castAdd n₂ i)) ∪ sig qs (fun i => x (Fin.natAdd n₁ i)) := by
  rw [sig, signals_append, Finset.coe_union]

lemma sig_append_append {m₁ m₂ : ℕ} (ps : Fin m₁ → Port) (qs : Fin m₂ → Port) (y₁ : Fin m₁ → Bool)
    (y₂ : Fin m₂ → Bool) : sig (Fin.append ps qs) (Fin.append y₁ y₂) = sig ps y₁ ∪ sig qs y₂ := by
  rw [sig, signals_append_append, Finset.coe_union]

/-- **Parallel composition.** Two gates with the same tick, working in far-apart regions. -/
def par {n₁ m₁ n₂ m₂ : ℕ} (A : SGate n₁ m₁) (B : SGate n₂ m₂) (hT : A.T = B.T)
    (h : FarSets A.procs B.procs) (hA : A.tight ⊆ A.procs) (hB : B.tight ⊆ B.procs) :
    SGate (n₁ + n₂) (m₁ + m₂) where
  S := A.S × B.S
  body s := A.body s.1 ∪ B.body s.2
  inp := Fin.append A.inp B.inp
  out := Fin.append A.out B.out
  T := A.T
  hT := A.hT
  δ s x := (A.δ s.1 (fun i => x (Fin.castAdd n₂ i)), B.δ s.2 (fun i => x (Fin.natAdd n₁ i)))
  o s x := Fin.append (A.o s.1 (fun i => x (Fin.castAdd n₂ i))) (B.o s.2 (fun i => x (Fin.natAdd n₁ i)))
  idle s j := (A.idle s.1 j, B.idle s.2 j)
  tight := A.tight ∪ B.tight
  procs := A.procs ∪ B.procs
  ok s x := A.ok s.1 (fun i => x (Fin.castAdd n₂ i)) ∧ B.ok s.2 (fun i => x (Fin.natAdd n₁ i))
  idle_run s j hj := by
    rw [stepSet_iterate_union_far j (fun i _ => A.idle_in s.1 i) (fun i _ => B.idle_in s.2 i)
      (h.mono hA hB), A.idle_run s.1 j hj, B.idle_run s.2 j hj]
  idle_in s j := by
    rw [stepSet_iterate_union_far j (fun i _ => A.idle_in s.1 i) (fun i _ => B.idle_in s.2 i)
      (h.mono hA hB)]
    exact Set.union_subset_union (A.idle_in s.1 j) (B.idle_in s.2 j)
  run s x hx := by
    rw [sig_append, Set.union_union_union_comm, stepSet_iterate_union_far A.T
      (fun i hi => A.run_in _ _ hx.1 i (by omega)) (fun i hi => B.run_in _ _ hx.2 i (by omega)) h,
      A.run _ _ hx.1, hT, B.run _ _ hx.2, sig_append_append, Set.union_union_union_comm]
  run_in s x hx j hj := by
    rw [sig_append, Set.union_union_union_comm, stepSet_iterate_union_far j (fun i hi => A.run_in _ _ hx.1 i (by omega))
      (fun i hi => B.run_in _ _ hx.2 i (by omega)) h]
    exact Set.union_subset_union (A.run_in _ _ hx.1 j hj) (B.run_in _ _ hx.2 j (by omega))

/-- The run of a loop: state and signals after each tick. -/
def trace (g : SGate n n) (s : g.S) (x : Fin n → Bool) : ℕ → g.S × (Fin n → Bool)
  | 0 => (s, x)
  | j + 1 => let p := trace g s x j; (g.δ p.1 p.2, g.o p.1 p.2)

/-- **A gate whose outputs are its inputs runs tick after tick**, as long as
    every tick's input is one the gate is specified for. -/
theorem loop (g : SGate n n) (hloop : g.out = g.inp) (s : g.S) (x : Fin n → Bool)
    (hok : ∀ j, g.ok (trace g s x j).1 (trace g s x j).2) (j : ℕ) :
    stepSet^[j * g.T] (sig g.inp x ∪ g.body s) =
      sig g.inp (trace g s x j).2 ∪ g.body (trace g s x j).1 := by
  induction j with
  | zero => rw [zero_mul]; rfl
  | succ j ih =>
    rw [add_mul, one_mul, add_comm (j * g.T) g.T, Function.iterate_add_apply, ih,
      g.run _ _ (hok j), hloop]
    exact Set.union_comm _ _

/-- The cells of a list of boxes. -/
def boxSet (bs : List BoundingBox) : Set (ℤ × ℤ) := {p | ∃ b ∈ bs, InBox b p}

/-- **A gate used on the inputs `P`, keeping the outputs `κ`**: the others are
    `false` on those inputs. -/
noncomputable def ofLGateOn {k : ℕ} (g : LGate n m) (hp : g.period ∣ Kit.period) (hL : Kit.period ∣ g.latency)
    (P : (Fin n → Bool) → Prop) (κ : Fin k → Fin m)
    (hκ : ∀ x, P x → ∀ j, g.fn x j = true → ∃ i, κ i = j) : SGate n k where
  S := Unit
  body _ := (g.body : Set (ℤ × ℤ))
  inp := g.inp
  out := g.out ∘ κ
  T := g.latency
  hT := hL
  δ _ _ := ()
  o _ x := g.fn x ∘ κ
  idle _ _ := ()
  tight := boxSet g.tight
  procs := boxSet g.procs
  ok _ x := P x
  idle_run _ j hj := by rw [stepSet_iterate_coe, g.idle (hp.trans hj)]
  idle_in _ j := by rw [stepSet_iterate_coe]; intro p hp; exact g.body_tight j p hp
  run _ x hx := by
    rw [sig, ← Finset.coe_union, stepSet_iterate_coe, g.run x, Finset.coe_union,
      signals_keep g.out κ _ (hκ x hx)]
  run_in _ x _ j hj := by
    rw [sig, ← Finset.coe_union, stepSet_iterate_coe]
    intro p hp; exact g.proc x j hj p hp

/-- An `LGate` with period dividing `60` and latency a multiple of `60`, as a stateful gate
    with one state: `ofLGateOn` on every input, keeping every output. -/
noncomputable def ofLGate (g : LGate n m) (hp : g.period ∣ Kit.period) (hL : Kit.period ∣ g.latency) :
    SGate n m :=
  ofLGateOn g hp hL (fun _ => True) (fun j => j) fun _ _ j _ => ⟨j, rfl⟩

section Fields

variable {n m k : ℕ} (A : SGate n m) (B : SGate m k) (hio : A.out = B.inp)
  (h₁ : FarSets A.procs B.tight) (h₂ : FarSets A.tight B.procs) (h₃ : FarSets A.tight B.tight)

lemma seq_T : (A.seq B hio h₁ h₂ h₃).T = A.T + B.T := rfl
lemma seq_ok (s : A.S × B.S) (x : Fin n → Bool) :
    (A.seq B hio h₁ h₂ h₃).ok s x = (A.ok s.1 x ∧ B.ok (B.idle s.2 A.T) (A.o s.1 x)) := rfl
lemma seq_δ (s : A.S × B.S) (x : Fin n → Bool) :
    (A.seq B hio h₁ h₂ h₃).δ s x = (A.idle (A.δ s.1 x) B.T, B.δ (B.idle s.2 A.T) (A.o s.1 x)) :=
  rfl
lemma seq_o (s : A.S × B.S) (x : Fin n → Bool) :
    (A.seq B hio h₁ h₂ h₃).o s x = B.o (B.idle s.2 A.T) (A.o s.1 x) := rfl

lemma par_o {n₁ n₂ m₁ m₂ : ℕ} (A : SGate n₁ m₁) (B : SGate n₂ m₂) (hT h hA hB) (s : A.S × B.S)
    (x : Fin (n₁ + n₂) → Bool) : (SGate.par A B hT h hA hB).o s x =
      Fin.append (A.o s.1 (fun i => x (Fin.castAdd n₂ i))) (B.o s.2 (fun i => x (Fin.natAdd n₁ i))) :=
  rfl

variable (g : LGate n m) (hp : g.period ∣ Kit.period) (hL : Kit.period ∣ g.latency)

lemma ofLGate_T : (ofLGate g hp hL).T = g.latency := rfl
lemma ofLGate_o (s : Unit) (x : Fin n → Bool) : (ofLGate g hp hL).o s x = g.fn x := rfl

end Fields

end SGate

end Device
