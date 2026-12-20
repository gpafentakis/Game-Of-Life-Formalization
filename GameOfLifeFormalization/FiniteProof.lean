import GameOfLifeFormalization.FiniteStatement
import GameOfLifeFormalization.Hardware.ZoneCore
import Mathlib.Tactic.DeriveFintype

/-!
# From a Life loop to the classical statement

`LifeLoop δ disp` is what a finite Life pattern running the counter machine `δ` (registers `L`, `R`,
`S`) provides: one gate `g` whose outputs are its inputs (`Device.SGate.loop`), with state three
register zones (`ZoneCore.St`) and signals coding the controller (`sx`), one tick of `g` per tick of
`TickMachine`; a start pattern (a fixed part, a piece for the start state, a block at position `v`
of a ray for `R = v`); and read-out windows for halting, for `disp s`, and the ray holding `R`'s
block once it has settled.

`finite_turing_complete_of_loops`: if every finite-control counter machine has a Life loop, Life is
Turing complete (`FiniteStatement.FiniteTuringComplete`). The physics never sees a Turing machine.
-/

open Turing LifeSet Device TickMachine CounterMachine ZoneCore

namespace FiniteProof

/-- **A Life loop running the counter machine `δ`**, with display `disp`. -/
structure LifeLoop {S V : Type} (δ : S → Act Reg S) (disp : S → V) where
  G : Geo
  n : ℕ
  g : SGate n n
  hloop : g.out = g.inp
  /-- Junk: what the controller's ancilla lanes carry. They are looped, so the junk of
      one tick is the ancillas' output of the last; nothing reads it. -/
  J : Type
  /-- The signals of a controller state, last tick's answers and the junk. -/
  sx : Ctl Reg S → (Reg → Bool) → J → Fin n → Bool
  /-- The next junk. -/
  jn : Ctl Reg S → (Reg → Bool) → J → J
  /-- The loop's state for three register states. -/
  sst : (Reg → St) → g.S
  /-- A register's tick inside the loop: `next` between idling stretches. -/
  nxt : St → Cmd → St
  nxt_spec : ∀ st c, Valid G st → Legal st.reg c → Valid G (nxt st c) ∧ (nxt st c).reg = st.reg.act c
  /-- **One tick.** -/
  tick : ∀ (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (j : J),
    (∀ r, Valid G (zs r)) → (∀ r, Legal (zs r).reg ((TickMachine.control δ c a).2 r)) →
    g.ok (sst zs) (sx c a j) ∧
    g.δ (sst zs) (sx c a j) = sst (fun r => nxt (zs r) ((TickMachine.control δ c a).2 r)) ∧
    g.o (sst zs) (sx c a j) =
      sx (TickMachine.control δ c a).1 (fun r => AReg.answer ((TickMachine.control δ c a).2 r) (zs r).reg)
        (jn c a j)
  /-- A register holding `v`, nothing in flight. -/
  fresh : ℕ → St
  fresh_valid : ∀ v, Valid G (fresh v)
  fresh_reg : ∀ v, (fresh v).reg = ⟨v, false⟩
  core : GameState
  hd : S → GameState
  blk : GameState
  origin : ℤ × ℤ
  dir : ℤ × ℤ
  /-- The junk at the start. -/
  j₀ : J
  /-- **The start pattern.** -/
  init : ∀ (s : S) (v : ℕ),
    sig g.inp (sx (.run s) (fun _ => false) j₀) ∪ g.body (sst fun r => fresh (if r = .R then v else 0))
      = ((core ∪ hd s ∪ blk.image (· + (origin + (v : ℤ) • dir)) : GameState) : Set (ℤ × ℤ))
  haltW : Finset (ℤ × ℤ)
  haltP : Finset (ℤ × ℤ)
  viewW : Finset (ℤ × ℤ)
  view : Finset (ℤ × ℤ) → V
  /-- Registers that have settled: nothing left in flight. -/
  Settled : St → Prop
  /-- **The halting window.** -/
  halt : ∀ (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (j : J), (∀ r, Valid G (zs r)) →
    ((∀ p ∈ haltW, p ∈ sig g.inp (sx c a j) ∪ g.body (sst zs) ↔ p ∈ haltP) ↔
      ∃ s, c = .run s ∧ δ s = .halt)
  /-- **The display window.** -/
  shows : ∀ (s : S) (a : Reg → Bool) (zs : Reg → St) (j : J), (∀ r, Valid G (zs r)) →
    ∀ w : Finset (ℤ × ℤ), (∀ p, p ∈ w ↔ p ∈ viewW ∧ p ∈ sig g.inp (sx (.run s) a j) ∪ g.body (sst zs)) →
      view w = disp s
  /-- **The ray** holds the block of a settled `R`. -/
  ray : ∀ (c : Ctl Reg S) (a : Reg → Bool) (zs : Reg → St) (jk : J), (∀ r, Valid G (zs r)) →
    Settled (zs .R) → (zs .R).reg.broken = false → ∀ j : ℕ,
      origin + (j : ℤ) • dir ∈ sig g.inp (sx c a jk) ∪ g.body (sst zs) ↔ j = (zs .R).reg.val
  /-- **An idle register settles.** -/
  settle : ∀ st, Valid G st → st.reg.broken = false →
    ∃ N, ∀ j ≥ N, Settled ((fun st => nxt st .idle)^[j] st)

section Legal

variable {K S : Type*} [DecidableEq K] (δ : S → Act K S)

/-- On every reachable tick configuration the commands are legal. -/
lemma legal_reachable (y₀ : Cfg K S) (k : ℕ) (r : K) :
    let x := (tstep δ)^[k] (TickMachine.enc y₀)
    Legal (x.regs r) ((TickMachine.control δ x.ctl x.ans).2 r) := by
  intro x
  obtain ⟨y, -, hk | ⟨r', z, p, y', hδ, -, hk⟩⟩ := ticks_reachable δ y₀ k
  · simp only [x, hk, TickMachine.enc, TickMachine.control]
    rcases hδ : δ y.s with _ | _ | ⟨r', _⟩ | ⟨r', _, _⟩ <;> simp only <;> (try split_ifs) <;>
      simp [Legal]
  · simp only [x, hk, mid, TickMachine.control]
    by_cases hc : y.c r' = 0 <;> by_cases h : r = r' <;> simp [h, hc, Legal]

end Legal

section Run

variable {S V : Type} {δ : S → Act Reg S} {disp : S → V} (L : LifeLoop δ disp)

/-- The tick configurations from `y₀`. -/
def xs (y₀ : Cfg Reg S) (k : ℕ) : TCfg Reg S := (tstep δ)^[k] (TickMachine.enc y₀)

/-- The commands of tick `k`. -/
def cmds (y₀ : Cfg Reg S) (k : ℕ) : Reg → Cmd :=
  (TickMachine.control δ (xs (δ := δ) y₀ k).ctl (xs (δ := δ) y₀ k).ans).2

/-- The junk of tick `k`. -/
def js (y₀ : Cfg Reg S) : ℕ → L.J
  | 0 => L.j₀
  | k + 1 => L.jn (xs (δ := δ) y₀ k).ctl (xs (δ := δ) y₀ k).ans (js y₀ k)

/-- The register states of tick `k`. -/
def zs (y₀ : Cfg Reg S) : ℕ → Reg → St
  | 0 => fun r => L.fresh (y₀.c r)
  | k + 1 => fun r => L.nxt (zs y₀ k r) (cmds (δ := δ) y₀ k r)

lemma xs_succ (y₀ : Cfg Reg S) (k : ℕ) :
    xs (δ := δ) y₀ (k + 1) = tstep δ (xs (δ := δ) y₀ k) := by
  simp only [xs, Function.iterate_succ_apply']

lemma zs_inv (y₀ : Cfg Reg S) (k : ℕ) :
    (∀ r, Valid L.G (zs L y₀ k r)) ∧ ∀ r, (zs L y₀ k r).reg = (xs (δ := δ) y₀ k).regs r := by
  induction k with
  | zero =>
    exact ⟨fun r => L.fresh_valid _, fun r => by
      rw [zs, L.fresh_reg]; rfl⟩
  | succ k ih =>
    have hl : ∀ r, Legal (zs L y₀ k r).reg (cmds (δ := δ) y₀ k r) := fun r => by
      rw [ih.2 r]; exact legal_reachable δ y₀ k r
    refine ⟨fun r => (L.nxt_spec _ _ (ih.1 r) (hl r)).1, fun r => ?_⟩
    rw [zs, (L.nxt_spec _ _ (ih.1 r) (hl r)).2, ih.2 r, xs_succ]
    rfl

lemma legal_zs (y₀ : Cfg Reg S) (k : ℕ) (r : Reg) :
    Legal (zs L y₀ k r).reg (cmds (δ := δ) y₀ k r) := by
  rw [(zs_inv L y₀ k).2 r]; exact legal_reachable δ y₀ k r

/-- The loop's trace is the tick machine's run. -/
lemma trace_eq (y₀ : Cfg Reg S) (k : ℕ) :
    SGate.trace L.g (L.sst (zs L y₀ 0))
        (L.sx (xs (δ := δ) y₀ 0).ctl (xs (δ := δ) y₀ 0).ans (js L y₀ 0)) k =
      (L.sst (zs L y₀ k), L.sx (xs (δ := δ) y₀ k).ctl (xs (δ := δ) y₀ k).ans (js L y₀ k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have inv := zs_inv L y₀ k
    obtain ⟨-, hδ, ho⟩ := L.tick _ _ _ (js L y₀ k) inv.1 (legal_zs L y₀ k)
    rw [SGate.trace, ih]
    simp only
    rw [hδ, ho, xs_succ]
    congr 2
    funext r
    rw [inv.2 r]
    rfl

lemma ok_trace (y₀ : Cfg Reg S) (k : ℕ) :
    L.g.ok (SGate.trace L.g (L.sst (zs L y₀ 0))
        (L.sx (xs (δ := δ) y₀ 0).ctl (xs (δ := δ) y₀ 0).ans (js L y₀ 0)) k).1
      (SGate.trace L.g (L.sst (zs L y₀ 0))
        (L.sx (xs (δ := δ) y₀ 0).ctl (xs (δ := δ) y₀ 0).ans (js L y₀ 0)) k).2 := by
  rw [trace_eq]
  exact (L.tick _ _ _ (js L y₀ k) (zs_inv L y₀ k).1 (legal_zs L y₀ k)).1

/-- The pattern of tick `k`. -/
def pat (y₀ : Cfg Reg S) (k : ℕ) : Set (ℤ × ℤ) :=
  sig L.g.inp (L.sx (xs (δ := δ) y₀ k).ctl (xs (δ := δ) y₀ k).ans (js L y₀ k)) ∪
    L.g.body (L.sst (zs L y₀ k))

/-- **The pattern runs the tick machine.** -/
lemma run (y₀ : Cfg Reg S) (k : ℕ) : stepSet^[k * L.g.T] (pat L y₀ 0) = pat L y₀ k := by
  have h := SGate.loop L.g L.hloop _ _ (ok_trace L y₀) k
  rw [trace_eq] at h
  exact h

/-- After a halt, the controller and the registers' values stay; the registers only idle. -/
lemma halted_stays (y₀ : Cfg Reg S) {k : ℕ} {s : S} (hs : (xs (δ := δ) y₀ k).ctl = .run s)
    (hδ : δ s = .halt) (j : ℕ) :
    (xs (δ := δ) y₀ (k + j)).ctl = .run s ∧
      (∀ r, (xs (δ := δ) y₀ (k + j)).regs r = (xs (δ := δ) y₀ k).regs r) ∧
      ∀ r, zs L y₀ (k + j) r = (fun st => L.nxt st .idle)^[j] (zs L y₀ k r) := by
  induction j with
  | zero => exact ⟨hs, fun r => rfl, fun r => rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hc : ∀ r, cmds (δ := δ) y₀ (k + j) r = .idle := fun r => by
      simp only [cmds, h1, TickMachine.control, hδ]
    refine ⟨?_, fun r => ?_, fun r => ?_⟩
    · rw [← add_assoc, xs_succ]; simp only [tstep, h1, TickMachine.control, hδ]
    · rw [← add_assoc, xs_succ]; simp only [tstep, h1, TickMachine.control, hδ, AReg.act]; exact h2 r
    · rw [← add_assoc, zs]
      simp only
      rw [hc r, h3 r, Function.iterate_succ_apply']

/-- At a tick where the controller runs, no register is broken. -/
lemma run_unbroken (y₀ : Cfg Reg S) {k : ℕ} {s : S} (hs : (xs (δ := δ) y₀ k).ctl = .run s)
    (r : Reg) : ((xs (δ := δ) y₀ k).regs r).broken = false := by
  obtain ⟨y, -, hk | ⟨r', z, p, y', -, -, hk⟩⟩ := ticks_reachable δ y₀ k
  · rw [xs, hk]; rfl
  · rw [xs, hk] at hs; simp [mid] at hs

end Run

section TM

deriving instance Fintype for CounterMachine.St

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [DecidableEq Γ]

instance : Inhabited (CounterMachine.St Γ Λ) := ⟨.run default default⟩

/-- The head symbol of a control state. -/
def dispTM : CounterMachine.St Γ Λ → Γ
  | .run _ a => a
  | _ => default

lemma tr_halt (M : TM0.Machine Γ Λ) {s : CounterMachine.St Γ Λ} (h : tr M s = .halt) :
    ∃ q a, s = .run q a := by
  cases s with
  | run q a => exact ⟨q, a, rfl⟩
  | addDigit d q a k =>
    simp only [tr] at h; split_ifs at h
  | _ => simp [tr] at h

lemma regs_init (l : List Γ) (r : Reg) :
    regs (TM0.init (Λ := Λ) l).Tape r = if r = .R then FiniteStatement.inputPos l else 0 := by
  cases r <;> simp [regs, TM0.init, FiniteStatement.inputPos, Tape.mk₁, Tape.mk₂, Tape.mk',
    num_mk, numL]

end TM

/-- **Life is Turing complete, finite form, given loops.** If every counter
    machine with a finite control has a Life loop, then for every Turing
    machine there is one finite pattern per input that runs it. -/
theorem finite_turing_complete_of_loops
    (H : ∀ (S V : Type) [Fintype S] [DecidableEq S] [Inhabited S] [Fintype V] [DecidableEq V]
      [Inhabited V]
      (δ : S → Act Reg S) (disp : S → V), Nonempty (LifeLoop δ disp)) :
    FiniteStatement.FiniteTuringComplete := by
  intro Γ Λ _ _ _ _ _ M
  classical
  obtain ⟨L⟩ := H (CounterMachine.St Γ Λ) Γ (tr M) dispTM
  refine ⟨L.core, L.blk, fun a => L.hd (.run default a),
    ⟨L.haltW, L.haltP, L.viewW, L.view, L.origin, L.dir⟩, L.g.T, ?_⟩
  intro l T P
  set y₀ := CounterMachine.enc (TM0.init (Λ := Λ) l) with hy₀
  have hP : (P : Set (ℤ × ℤ)) = pat L y₀ 0 := by
    have h := L.init (.run default l.headI) (FiniteStatement.inputPos l)
    rw [pat, show (xs (δ := tr M) y₀ 0) = TickMachine.enc y₀ from rfl]
    have hz : zs L y₀ 0 = fun r => L.fresh (if r = .R then FiniteStatement.inputPos l else 0) := by
      funext r; rw [zs, hy₀, CounterMachine.enc]; simp only; rw [regs_init]
    have hs : y₀.s = .run default l.headI := by
      rw [hy₀]; simp [CounterMachine.enc, TM0.init, Tape.mk₁, Tape.mk₂]
    rw [hz]; simp only [TickMachine.enc, hs]; exact h.symm
  have hrun : ∀ j, stepSet^[j * L.g.T] P = pat L y₀ j := fun j => by
    rw [hP]; exact run L y₀ j
  -- At a halted tick `k`, from `k + N` on the pattern shows the halt and the output.
  have later : ∀ {k : ℕ} {s : CounterMachine.St Γ Λ}, (xs (δ := tr M) y₀ k).ctl = .run s →
      tr M s = .halt → ∃ N, ∀ j ≥ N,
        (∀ p ∈ L.haltW, p ∈ pat L y₀ (k + j) ↔ p ∈ L.haltP) ∧
        (∀ w : Finset (ℤ × ℤ), (∀ p, p ∈ w ↔ p ∈ L.viewW ∧ p ∈ pat L y₀ (k + j)) →
          L.view w = dispTM s) ∧
        ∀ i : ℕ, L.origin + (i : ℤ) • L.dir ∈ pat L y₀ (k + j) ↔
          i = ((xs (δ := tr M) y₀ k).regs .R).val := by
    intro k s hs hδ
    have inv := zs_inv L y₀ k
    have hb : (zs L y₀ k .R).reg.broken = false := by
      rw [inv.2]; exact run_unbroken (δ := tr M) y₀ hs .R
    obtain ⟨N, hN⟩ := L.settle _ (inv.1 .R) hb
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := halted_stays L y₀ hs hδ j
    have inv' := zs_inv L y₀ (k + j)
    unfold pat
    rw [h1]
    refine ⟨(L.halt _ _ _ _ inv'.1).mpr ⟨s, rfl, hδ⟩, fun w hw => L.shows s _ _ _ inv'.1 w hw,
      fun i => ?_⟩
    have hsR : L.Settled (zs L y₀ (k + j) .R) := by rw [h3]; exact hN j hj
    have hbR : (zs L y₀ (k + j) .R).reg.broken = false := by
      rw [inv'.2, h2]; exact run_unbroken (δ := tr M) y₀ hs .R
    rw [L.ray _ _ _ _ inv'.1 hsR hbR i, inv'.2, h2]
  constructor
  · intro h
    rw [mem_eval_iff] at h
    obtain ⟨k, s, hs, hδ, hout⟩ := (eval_iff_ticks (tr M) y₀ _).mp h
    obtain ⟨q, a, rfl⟩ := tr_halt M hδ
    obtain ⟨N, hN⟩ := later hs hδ
    refine ⟨k + N, fun j hj => ?_⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
    obtain ⟨hH, hV, hR⟩ := hN j' (by omega)
    rw [hrun]
    refine ⟨hH, ⟨L.viewW.filter (· ∈ pat L y₀ (k + j')), fun p => by simp, ?_⟩,
      ((xs (δ := tr M) y₀ k).regs .R).val, hR, fun n => ?_⟩
    · change L.view _ = T.head
      rw [hV _ (fun p => by simp), ← ListBlank.nth_zero]; simpa [output] using hout 0
    · simpa [output] using hout (n + 1)
  · rintro ⟨K, hK⟩
    have h0 := (hK K le_rfl).1
    rw [hrun] at h0
    have inv := zs_inv L y₀ K
    obtain ⟨s, hs, hδ⟩ := (L.halt _ _ _ _ inv.1).mp h0
    obtain ⟨q, a, rfl⟩ := tr_halt M hδ
    obtain ⟨N, hN⟩ := later hs hδ
    obtain ⟨hH, hV, hR⟩ := hN N le_rfl
    obtain ⟨-, ⟨w, hw, hhead⟩, m, hm, hdig⟩ := hK (K + N) (by omega)
    rw [hrun] at hw hm
    have hmv : m = ((xs (δ := tr M) y₀ K).regs .R).val := (hR m).mp ((hm m).mpr rfl)
    change L.view w = T.head at hhead
    rw [hV w hw] at hhead
    rw [mem_eval_iff]
    refine (eval_iff_ticks (tr M) y₀ _).mpr ⟨K, .run q a, hs, hδ, fun n => ?_⟩
    rcases n with _ | n
    · simp only [output, ↓reduceIte]; rw [ListBlank.nth_zero, ← hhead]; rfl
    · simp only [output, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← hdig n, hmv]; rfl

end FiniteProof
