import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring.RingNF

/-!
# Counter machines simulate Turing machines

No cells here: this fixes the register operations Life must provide. A *counter machine* has a
finite control `S` and counters `K`; a state does `halt`, `jump s`, `inc r s`, or `dec r z p` (zero:
go to `z`; else subtract one, go to `p`).

TM0 → counter machine: counters `L`, `R` hold the two tape halves as numbers `Σ digitᵢ bⁱ` (`Γ ≃ Fin
b`, blank = 0, so `num` is defined on `ListBlank`), `S` is scratch; head symbol and state live in
the control. A head move pushes `X := b·X + d` (moving `X` through `S`) and pops `Y := Y / b`
(counting decrements mod `b`). `eval_tr` (Mathlib's `tr_eval'`) and `mem_eval_iff`: the TM halts
with `T` iff the counter machine halts with head symbol and `R` spelling `T`.
-/

open Turing

set_option linter.unusedSectionVars false

namespace CounterMachine

/-- What a control state does. -/
inductive Act (K S : Type*)
  | halt
  | jump (s : S)
  | inc (r : K) (s : S)
  | dec (r : K) (z p : S)

/-- A configuration: control state and counter values. -/
structure Cfg (K S : Type*) where
  s : S
  c : K → ℕ

variable {K S : Type*} [DecidableEq K]

/-- One step of the counter machine `δ`. -/
def step (δ : S → Act K S) (x : Cfg K S) : Option (Cfg K S) :=
  match δ x.s with
  | .halt => none
  | .jump s => some ⟨s, x.c⟩
  | .inc r s => some ⟨s, Function.update x.c r (x.c r + 1)⟩
  | .dec r z p => if x.c r = 0 then some ⟨z, x.c⟩ else some ⟨p, Function.update x.c r (x.c r - 1)⟩

section Steps

variable {δ : S → Act K S}

lemma step_jump {s s' : S} (c : K → ℕ) (h : δ s = .jump s') : step δ ⟨s, c⟩ = some ⟨s', c⟩ := by
  simp [step, h]

lemma step_inc {s s' : S} {r : K} (c : K → ℕ) (h : δ s = .inc r s') :
    step δ ⟨s, c⟩ = some ⟨s', Function.update c r (c r + 1)⟩ := by
  simp [step, h]

lemma step_dec_zero {s z p : S} {r : K} {c : K → ℕ} (h : δ s = .dec r z p) (hc : c r = 0) :
    step δ ⟨s, c⟩ = some ⟨z, c⟩ := by
  simp [step, h, hc]

lemma step_dec_pos {s z p : S} {r : K} {c : K → ℕ} {n : ℕ} (h : δ s = .dec r z p)
    (hc : c r = n + 1) : step δ ⟨s, c⟩ = some ⟨p, Function.update c r n⟩ := by
  simp [step, h, hc]

/-- Prepend one step to a run. -/
lemma reaches_head {x y z : Cfg K S} (h : step δ x = some y)
    (h' : StateTransition.Reaches (step δ) y z) : StateTransition.Reaches (step δ) x z :=
  Relation.ReflTransGen.head (by rw [h]; rfl) h'

/-- **A transfer loop**: `s` takes one from `a`, and from `s₁` the machine adds `m` to `b` and
    returns to `s`, until `a` is empty. -/
lemma transfer {s s₁ z : S} {a b : K} (m : ℕ) (hab : a ≠ b) (hs : δ s = .dec a z s₁)
    (hin : ∀ c, StateTransition.Reaches (step δ) ⟨s₁, c⟩ ⟨s, Function.update c b (c b + m)⟩) :
    ∀ (n : ℕ) (c : K → ℕ), c a = n →
      StateTransition.Reaches (step δ) ⟨s, c⟩ ⟨z, Function.update (Function.update c a 0) b (c b + m * n)⟩
  | 0, c, h => by
    refine reaches_head (step_dec_zero hs h) ?_
    rw [mul_zero, add_zero, ← h, Function.update_eq_self, Function.update_eq_self]
    exact Relation.ReflTransGen.refl
  | n + 1, c, h => by
    refine reaches_head (step_dec_pos hs h) ((hin _).trans ?_)
    refine (transfer m hab hs hin n _ (by simp [Function.update_apply, hab])).trans ?_
    convert Relation.ReflTransGen.refl using 2
    funext r; simp only [Function.update_apply]; split_ifs <;> simp_all; ring

/-- A transfer loop of single increments. -/
lemma transfer₁ {s s₁ z : S} {a b : K} (hab : a ≠ b) (hs : δ s = .dec a z s₁) (hs₁ : δ s₁ = .inc b s)
    (n : ℕ) (c : K → ℕ) (h : c a = n) :
    StateTransition.Reaches (step δ) ⟨s, c⟩ ⟨z, Function.update (Function.update c a 0) b (c b + 1 * n)⟩ :=
  transfer 1 hab hs (fun c => reaches_head (step_inc c hs₁) Relation.ReflTransGen.refl) n c h

end Steps

section Digits

variable {Γ : Type*} [Inhabited Γ] [Fintype Γ] [DecidableEq Γ]

/-- The number of symbols, the base. -/
abbrev base (Γ : Type*) [Fintype Γ] : ℕ := Fintype.card Γ

lemma base_pos : 0 < base Γ := Fintype.card_pos

/-- A numbering of the symbols with the blank first. -/
noncomputable def code : Γ ≃ Fin (base Γ) :=
  (Fintype.equivFin Γ).trans (Equiv.swap (Fintype.equivFin Γ default) ⟨0, base_pos⟩)


/-- The digit of a symbol. -/
noncomputable def digit (a : Γ) : ℕ := (code a : ℕ)

lemma digit_lt (a : Γ) : digit a < base Γ := (code a).2

/-- The symbol of a digit (blank beyond the base). -/
noncomputable def sym (n : ℕ) : Γ := if h : n < base Γ then code.symm ⟨n, h⟩ else default

lemma sym_digit (a : Γ) : sym (digit a) = a := by simp [sym, digit]

/-- The number of a list of symbols, least significant first. -/
noncomputable def numL (l : List Γ) : ℕ := l.foldr (fun a n => digit a + base Γ * n) 0

lemma numL_append_blanks (l : List Γ) (k : ℕ) : numL (l ++ List.replicate k default) = numL l := by
  have h0 : numL (List.replicate k (default : Γ)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, numL, List.foldr_cons, ← numL, ih]; simp [digit, code, Equiv.swap_apply_left]
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.cons_append, numL, List.foldr_cons] at ih ⊢; rw [ih]

/-- The number of a half-tape. Padding with blanks does not change it. -/
noncomputable def num (L : ListBlank Γ) : ℕ :=
  L.liftOn numL (by rintro a _ ⟨k, rfl⟩; exact (numL_append_blanks a k).symm)

lemma num_mk (l : List Γ) : num (ListBlank.mk l) = numL l := rfl

lemma num_cons (a : Γ) (L : ListBlank Γ) : num (L.cons a) = digit a + base Γ * num L := by
  induction L using ListBlank.induction_on with
  | h l => rw [ListBlank.cons_mk, num_mk, num_mk, numL, List.foldr_cons, ← numL]

lemma num_eq (L : ListBlank Γ) : num L = digit L.head + base Γ * num L.tail := by
  conv_lhs => rw [← ListBlank.cons_head_tail L]
  exact num_cons _ _

lemma num_mod (L : ListBlank Γ) : num L % base Γ = digit L.head := by
  rw [num_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digit_lt _)]

lemma num_div (L : ListBlank Γ) : num L / base Γ = num L.tail := by
  rw [num_eq, Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt (digit_lt _), zero_add]

/-- The digits of `num L` are the symbols of `L`. -/
lemma num_digit (L : ListBlank Γ) (i : ℕ) : num L / base Γ ^ i % base Γ = digit (L.nth i) := by
  induction i generalizing L with
  | zero => rw [pow_zero, Nat.div_one, num_mod, ListBlank.nth_zero]
  | succ i ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, num_div, ih, ListBlank.nth_succ]

lemma sym_num (L : ListBlank Γ) (i : ℕ) : sym (num L / base Γ ^ i % base Γ) = L.nth i := by
  rw [num_digit, sym_digit]

end Digits

/-- The three counters. -/
inductive Reg
  | L
  | R
  | S
  deriving DecidableEq, Fintype

instance : Fintype Dir where
  elems := {Dir.left, Dir.right}
  complete d := by cases d <;> simp

/-- The half-tape a move pushes onto. -/
def pushReg : Dir → Reg
  | .left => .R
  | .right => .L

/-- The half-tape a move pops from. -/
def popReg : Dir → Reg
  | .left => .L
  | .right => .R

variable (Γ Λ : Type*) [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [DecidableEq Γ]

/-- The control states. `run q a` is a TM configuration with head symbol `a`;
    the others are the phases of one move in direction `d` to state `q`. -/
inductive St
  /-- Before the TM step. -/
  | run (q : Λ) (a : Γ)
  /-- Push, phase 1: take one from `X`... -/
  | mulDec (d : Dir) (q : Λ) (a : Γ)
  /-- ...and add `b` to `S` (`k` added so far). -/
  | mulInc (d : Dir) (q : Λ) (a : Γ) (k : Fin (base Γ))
  /-- Push, phase 2: move `S` back to `X`. -/
  | back (d : Dir) (q : Λ) (a : Γ)
  | backInc (d : Dir) (q : Λ) (a : Γ)
  /-- Push, phase 3: add the digit of `a` to `X` (`k` added so far). -/
  | addDigit (d : Dir) (q : Λ) (a : Γ) (k : Fin (base Γ))
  /-- Pop, phase 1: take one from `Y`, `j` taken since the last carry. -/
  | popDec (d : Dir) (q : Λ) (j : Fin (base Γ))
  /-- A full group of `b`: add one to `S`. -/
  | popInc (d : Dir) (q : Λ)
  /-- Pop, phase 2: move `S` back to `Y`; the new head symbol is `j`. -/
  | popBack (d : Dir) (q : Λ) (j : Fin (base Γ))
  | popBackInc (d : Dir) (q : Λ) (j : Fin (base Γ))
  deriving DecidableEq

variable {Γ Λ}

/-- The zero digit. -/
def fin0 : Fin (base Γ) := ⟨0, base_pos⟩

/-- The counter machine of `M`. -/
noncomputable def tr (M : TM0.Machine Γ Λ) : St Γ Λ → Act Reg (St Γ Λ)
  | .run q a => match M q a with
    | none => .halt
    | some (q', .write a') => .jump (.run q' a')
    | some (q', .move d) => .jump (.mulDec d q' a)
  | .mulDec d q a => .dec (pushReg d) (.back d q a) (.mulInc d q a fin0)
  | .mulInc d q a k =>
    .inc .S (if h : k.1 + 1 < base Γ then .mulInc d q a ⟨k.1 + 1, h⟩ else .mulDec d q a)
  | .back d q a => .dec .S (.addDigit d q a fin0) (.backInc d q a)
  | .backInc d q a => .inc (pushReg d) (.back d q a)
  | .addDigit d q a k =>
    if h : k.1 < digit a then .inc (pushReg d) (.addDigit d q a ⟨k.1 + 1, by
      have := digit_lt a; omega⟩)
    else .jump (.popDec d q fin0)
  | .popDec d q j =>
    .dec (popReg d) (.popBack d q j)
      (if h : j.1 + 1 < base Γ then .popDec d q ⟨j.1 + 1, h⟩ else .popInc d q)
  | .popInc d q => .inc .S (.popDec d q fin0)
  | .popBack d q j => .dec .S (.run q (sym j.1)) (.popBackInc d q j)
  | .popBackInc d q j => .inc (popReg d) (.popBack d q j)

/-- The counters of a tape. -/
noncomputable def regs (T : Tape Γ) : Reg → ℕ
  | .L => num T.left
  | .R => num T.right
  | .S => 0

/-- The encoding of a TM configuration. -/
noncomputable def enc (x : TM0.Cfg Γ Λ) : Cfg Reg (St Γ Λ) := ⟨.run x.q x.Tape.head, regs x.Tape⟩

section Loops

variable (M : TM0.Machine Γ Λ)

local notation "Reach" => StateTransition.Reaches (step (tr M))

lemma refl_of_eq {x y : Cfg Reg (St Γ Λ)} (h : x = y) : Reach x y := h ▸ Relation.ReflTransGen.refl

open Function in
lemma mulInc_loop (d : Dir) (q : Λ) (a : Γ) :
    ∀ (n : ℕ) (k : Fin (base Γ)) (c : Reg → ℕ), k.1 + n = base Γ →
      Reach ⟨.mulInc d q a k, c⟩ ⟨.mulDec d q a, update c .S (c .S + n)⟩ := by
  intro n
  induction n with
  | zero => intro k c h; have := k.2; omega
  | succ n ih =>
    intro k c h
    refine reaches_head (step_inc c rfl) ?_
    by_cases hk : k.1 + 1 < base Γ
    · simp only [hk, dite_true]
      refine (ih ⟨k.1 + 1, hk⟩ (update c .S (c .S + 1)) (by simp; omega)).trans
        (refl_of_eq M ?_)
      congr 1; (funext r; cases r <;> grind [Function.update, pushReg, popReg])
    · simp only [hk, dite_false]
      have hn : n = 0 := by omega
      subst hn; exact Relation.ReflTransGen.refl

open Function in
lemma addDigit_loop (d : Dir) (q : Λ) (a : Γ) :
    ∀ (n : ℕ) (k : Fin (base Γ)) (c : Reg → ℕ), k.1 + n = digit a →
      Reach ⟨.addDigit d q a k, c⟩
        ⟨.popDec d q fin0, update c (pushReg d) (c (pushReg d) + n)⟩ := by
  intro n
  induction n with
  | zero =>
    intro k c h
    refine reaches_head (step_jump (s' := .popDec d q fin0) c
      (by simp [tr, show ¬k.1 < digit a by omega]))
      (refl_of_eq M ?_)
    congr 1; cases d <;> (funext r; cases r <;> grind [Function.update, pushReg, popReg])
  | succ n ih =>
    intro k c h
    have hk : k.1 < digit a := by omega
    refine reaches_head (step_inc (r := pushReg d)
      (s' := .addDigit d q a ⟨k.1 + 1, by have := digit_lt a; omega⟩) c (by simp [tr, hk])) ?_
    refine (ih _ _ (by simp; omega)).trans (refl_of_eq M ?_)
    congr 1; cases d <;> (funext r; cases r <;> grind [Function.update, pushReg, popReg])

open Function in
lemma popDec_loop (d : Dir) (q : Λ) :
    ∀ (n : ℕ) (j : Fin (base Γ)) (c : Reg → ℕ), c (popReg d) = n →
      Reach ⟨.popDec d q j, c⟩
        ⟨.popBack d q ⟨(j.1 + n) % base Γ, Nat.mod_lt _ base_pos⟩,
          update (update c (popReg d) 0) .S (c .S + (j.1 + n) / base Γ)⟩ := by
  intro n
  induction n with
  | zero =>
    intro j c h
    refine reaches_head (step_dec_zero rfl h) (refl_of_eq M ?_)
    congr 1
    · congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
    · rw [add_zero, Nat.div_eq_of_lt j.2]
      cases d <;> (simp only [popReg] at h) <;> (funext r; cases r <;> grind [Function.update, pushReg, popReg])
  | succ n ih =>
    intro j c h
    refine reaches_head (step_dec_pos rfl h) ?_
    by_cases hj : j.1 + 1 < base Γ
    · simp only [hj, dite_true]
      have hr := ih ⟨j.1 + 1, hj⟩ (update c (popReg d) n) (by simp)
      refine hr.trans (refl_of_eq M ?_)
      have e : j.1 + 1 + n = j.1 + (n + 1) := by omega
      congr 1
      · congr 1; exact Fin.ext (by simp only [e])
      · simp only [e]; cases d <;> (funext r; cases r <;> grind [Function.update, pushReg, popReg])
    · simp only [hj, dite_false]
      have hb : j.1 + 1 = base Γ := by have := j.2; omega
      refine reaches_head (step_inc _ rfl) ?_
      have hr := ih fin0 (update (update c (popReg d) n) .S
        (update c (popReg d) n .S + 1)) (by cases d <;> simp [update, popReg])
      refine hr.trans (refl_of_eq M ?_)
      have e₁ : (j.1 + (n + 1)) % base Γ = (0 + n) % base Γ := by
        rw [show j.1 + (n + 1) = n + base Γ by omega, Nat.add_mod_right, zero_add]
      have e₂ : (j.1 + (n + 1)) / base Γ = (0 + n) / base Γ + 1 := by
        rw [show j.1 + (n + 1) = n + base Γ * 1 by omega, Nat.add_mul_div_left _ _ base_pos,
          zero_add]
      congr 1
      · congr 1; exact Fin.ext (by simp only [fin0, e₁])
      · simp only [fin0, e₂]; cases d <;> (funext r; cases r <;> grind [Function.update, pushReg, popReg])

/-- **One move.** From the start of a move, with `S = 0`, the machine pushes the digit of `a` onto
    `X` and pops `Y`, and returns to `run` with the popped symbol. -/
lemma move_reaches (d : Dir) (q : Λ) (a : Γ) (c : Reg → ℕ) (hS : c .S = 0) :
    Reach ⟨.mulDec d q a, c⟩
      ⟨.run q (sym (c (popReg d) % base Γ)),
        fun r => if r = pushReg d then base Γ * c (pushReg d) + digit a
          else if r = popReg d then c (popReg d) / base Γ else 0⟩ := by
  refine (transfer (δ := tr M) (s := .mulDec d q a) (b := .S) (base Γ) (by cases d <;> decide) rfl
    (fun c => mulInc_loop M d q a _ fin0 c (by simp [fin0])) _ c rfl).trans ?_
  refine (transfer₁ (δ := tr M) (s := .back d q a) (b := pushReg d) (by cases d <;> decide) rfl rfl _ _ rfl).trans ?_
  refine (addDigit_loop M d q a (digit a) fin0 _ (by simp [fin0])).trans ?_
  refine (popDec_loop M d q (c (popReg d)) fin0 _ (by
    cases d <;> simp [Function.update, popReg, pushReg])).trans ?_
  refine (transfer₁ (δ := tr M) (s := .popBack d q _) (b := popReg d)
    (by cases d <;> decide) rfl rfl _ _ rfl).trans (refl_of_eq M ?_)
  simp only [fin0, zero_add]
  congr 1; cases d <;> (funext r; cases r <;> grind [Function.update, pushReg, popReg])

end Loops

/-- The counter machine respects the Turing machine. -/
theorem respects (M : TM0.Machine Γ Λ) :
    StateTransition.Respects (TM0.step M) (step (tr M)) fun x y => enc x = y := by
  rw [StateTransition.fun_respects]
  rintro ⟨q, ⟨a, L, R⟩⟩
  rcases hM : M q a with _ | ⟨q', s⟩
  · simp only [TM0.step, hM, Option.map_none, StateTransition.FRespects, enc, step, tr]
  · cases s with
    | write a' =>
      simp only [TM0.step, hM, Option.map_some, StateTransition.FRespects]
      refine Relation.TransGen.single ?_
      simp only [enc, step, tr, hM]
      rfl
    | move d =>
      simp only [TM0.step, hM, Option.map_some, StateTransition.FRespects]
      refine Relation.TransGen.head' (b := ⟨.mulDec d q' a, regs ⟨a, L, R⟩⟩) ?_ ?_
      · simp only [enc, step, tr, hM]; rfl
      · refine (move_reaches M d q' a _ rfl).trans (refl_of_eq M ?_)
        cases d
        all_goals
          simp only [enc, Tape.move, Cfg.mk.injEq]
          refine ⟨?_, ?_⟩
          · simp [regs, popReg, num_mod, sym_digit]
          · funext r; cases r <;> simp [regs, pushReg, popReg, num_cons, num_div]; ring

/-- **Simulation.** The counter machine's results from the encoded start are the
    encodings of the Turing machine's results. -/
theorem eval_tr (M : TM0.Machine Γ Λ) (x : TM0.Cfg Γ Λ) :
    StateTransition.eval (step (tr M)) (enc x) = (StateTransition.eval (TM0.step M) x).map enc :=
  StateTransition.tr_eval' _ _ _ (respects M) x

/-- The output read off a halted counter machine: the head symbol, then the digits of `R`. -/
noncomputable def output (y : Cfg Reg (St Γ Λ)) (n : ℕ) : Γ :=
  match y.s with
  | .run _ a => if n = 0 then a else sym (y.c .R / base Γ ^ (n - 1) % base Γ)
  | _ => default

lemma output_enc (x : TM0.Cfg Γ Λ) (n : ℕ) : output (enc x) n = x.Tape.right₀.nth n := by
  cases n with
  | zero => simp [output, enc, Tape.right₀, ListBlank.nth_zero, ListBlank.head_cons]
  | succ n => simp [output, enc, regs, Tape.right₀, ListBlank.nth_succ, sym_num]

/-- **The Turing machine halts with output `T` iff its counter machine halts with output `T`.** -/
theorem mem_eval_iff (M : TM0.Machine Γ Λ) (l : List Γ) (T : ListBlank Γ) :
    T ∈ TM0.eval M l ↔
      ∃ y ∈ StateTransition.eval (step (tr M)) (enc (TM0.init l)), ∀ n, output y n = T.nth n := by
  rw [eval_tr, TM0.eval]
  simp only [Part.mem_map_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨enc x, ⟨x, hx, rfl⟩, fun n => output_enc x n⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ListBlank.ext fun n => ?_⟩
    rw [← hy n, output_enc]

end CounterMachine
