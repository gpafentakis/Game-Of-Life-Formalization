import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Nat.SuccPred

/-!
# Boolean circuits and functional completeness

The abstract counterpart of `Hardware/Circuit.lean`, with no Life in it: circuits from primitives by
`seq` and `par`, over the same `BFun`. Primitives: `wire`, `and`, `inh` `(a∧¬b, b∧¬a)`, `fork`,
`cross`, `sink`. None creates a signal, so constants come from one input lane held `true`. Life
realises circuits through bus circuits (`Logic/Bus.lean`, compiled by `Hardware/StdBlock.lean`).

`Circ.route`: every rewiring `x ↦ x ∘ σ` is a circuit; `Realizable`, with `realizable_comp`,
`realizable_fanin`; `functional_completeness`: **every** `F : BFun n m` is realizable.
-/

/-- An `n`-input, `m`-output Boolean function. -/
abbrev BFun (n m : ℕ) := (Fin n → Bool) → (Fin m → Bool)

/-- Sequential composition of Boolean functions. -/
def BFun.seq {n k m : ℕ} (f : BFun n k) (g : BFun k m) : BFun n m := g ∘ f

/-- Parallel composition: `f` on the first `n₁` inputs, `g` on the rest. -/
def BFun.par {n₁ m₁ n₂ m₂ : ℕ} (f : BFun n₁ m₁) (g : BFun n₂ m₂) : BFun (n₁ + n₂) (m₁ + m₂) :=
  fun x => Fin.append (f (fun i => x (Fin.castAdd n₂ i))) (g (fun i => x (Fin.natAdd n₁ i)))

/-- `Fin.append`, read off by index value. -/
lemma Fin.append_val {α : Type*} {m k : ℕ} (a : Fin m → α) (b : Fin k → α) (j : Fin (m + k)) :
    Fin.append a b j = if h : (j : ℕ) < m then a ⟨j, h⟩ else b ⟨j - m, by omega⟩ := by
  induction j using Fin.addCases with
  | left i => simp [Fin.append_left]
  | right i => simp [Fin.append_right]

/-- The primitive gates, indexed by input and output arity. -/
inductive Prim : ℕ → ℕ → Type where
  | wire  : Prim 1 1
  | and   : Prim 2 1
  | inh   : Prim 2 2
  | fork  : Prim 1 2
  | cross : Prim 2 2
  | sink  : Prim 1 0
  deriving DecidableEq

/-- What each primitive computes. -/
def Prim.eval : {n m : ℕ} → Prim n m → BFun n m
  | _, _, .wire  => id
  | _, _, .and   => fun x _ => x 0 && x 1
  | _, _, .inh   => fun x j => x j && !x (Fin.rev j)
  | _, _, .fork  => fun x _ => x 0
  | _, _, .cross => fun x j => x (Fin.rev j)
  | _, _, .sink  => fun _ j => j.elim0

/-- Circuits: primitives closed under sequential and parallel composition.
    `empty` is the circuit with no wires. -/
inductive Circ : ℕ → ℕ → Type where
  | empty : Circ 0 0
  | prim {n m : ℕ} : Prim n m → Circ n m
  | seq {n k m : ℕ} : Circ n k → Circ k m → Circ n m
  | par {n₁ m₁ n₂ m₂ : ℕ} : Circ n₁ m₁ → Circ n₂ m₂ → Circ (n₁ + n₂) (m₁ + m₂)

namespace Circ

/-- What a circuit computes. -/
def eval : {n m : ℕ} → Circ n m → BFun n m
  | _, _, .empty   => fun _ j => j.elim0
  | _, _, .prim p  => p.eval
  | _, _, .seq c d => BFun.seq c.eval d.eval
  | _, _, .par c d => BFun.par c.eval d.eval

@[simp] lemma eval_prim {n m : ℕ} (p : Prim n m) : (prim p).eval = p.eval := rfl
@[simp] lemma eval_seq {n k m : ℕ} (c : Circ n k) (d : Circ k m) (x : Fin n → Bool) :
    (seq c d).eval x = d.eval (c.eval x) := rfl
@[simp] lemma eval_par {n₁ m₁ n₂ m₂ : ℕ} (c : Circ n₁ m₁) (d : Circ n₂ m₂)
    (x : Fin (n₁ + n₂) → Bool) :
    (par c d).eval x
      = Fin.append (c.eval fun i => x (Fin.castAdd n₂ i)) (d.eval fun i => x (Fin.natAdd n₁ i)) :=
  rfl

/-- Reindex the outputs along an equality of arities (no gates). -/
def castOut {n m m' : ℕ} (h : m = m') (c : Circ n m) : Circ n m' := h ▸ c

lemma eval_castOut {n m m' : ℕ} (h : m = m') (c : Circ n m) (x : Fin n → Bool) (j : Fin m') :
    (castOut h c).eval x j = c.eval x (Fin.cast h.symm j) := by
  subst h; rfl

/-- `n` parallel wires. -/
def idn : (n : ℕ) → Circ n n
  | 0     => empty
  | n + 1 => par (idn n) (prim .wire)

@[simp] lemma eval_idn (n : ℕ) (x : Fin n → Bool) : (idn n).eval x = x := by
  induction n with
  | zero => funext j; exact j.elim0
  | succ n ih =>
    simp only [idn, eval_par, ih, eval_prim, Prim.eval, id]
    exact Fin.append_castAdd_natAdd

/-- Swallow all `n` inputs. -/
def dropAll : (n : ℕ) → Circ n 0
  | 0     => empty
  | n + 1 => par (dropAll n) (prim .sink)

/-- Keep all inputs and append a copy of input `i` at the end: a fan-out of
    `i` followed by a chain of crossings that carries the copy to the end. -/
def tap : (n : ℕ) → Fin n → Circ n (n + 1)
  | 0, i     => i.elim0
  | n + 1, i =>
    if h : (i : ℕ) = n then @par n n 1 2 (idn n) (prim .fork)
    else seq (@par n (n + 1) 1 1 (tap n ⟨i, by omega⟩) (prim .wire))
      (@par n n 2 2 (idn n) (prim .cross))

lemma eval_tap (n : ℕ) (i : Fin n) (x : Fin n → Bool) :
    (tap n i).eval x = Fin.append x (fun _ => x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    funext j
    unfold tap
    split_ifs with h
    · simp only [eval_par, eval_idn, eval_prim, Prim.eval, Fin.append_val]
      split_ifs
      all_goals (first | (refine congrArg _ (Fin.ext ?_); simp_all <;> omega) | (exfalso; simp_all <;> omega))
    · simp only [eval_seq, eval_par, eval_idn, eval_prim, Prim.eval, id, ih, Fin.append_val]
      have hi : (i : ℕ) < n := by omega
      split_ifs
      all_goals (first | (refine congrArg _ (Fin.ext ?_); simp_all <;> omega) | (exfalso; simp_all <;> omega))

/-- Keep all inputs and append `x ∘ σ` after them. -/
def tapAll {n : ℕ} : (m : ℕ) → (Fin m → Fin n) → Circ n (n + m)
  | 0, _     => idn n
  | m + 1, σ => seq (tapAll m (σ ∘ Fin.castSucc)) (tap (n + m) (Fin.castAdd m (σ (Fin.last m))))

lemma eval_tapAll {n : ℕ} (m : ℕ) (σ : Fin m → Fin n) (x : Fin n → Bool) :
    (tapAll m σ).eval x = Fin.append x (x ∘ σ) := by
  induction m with
  | zero =>
    funext j
    simp only [tapAll, eval_idn, Fin.append_val]
    rw [dif_pos (by omega)]
    rfl
  | succ m ih =>
    funext j
    simp only [tapAll, eval_seq, ih, eval_tap, Fin.append_val, Function.comp]
    have hj := j.isLt
    split_ifs
    all_goals first
      | (first | (refine congrArg _ (Fin.ext ?_); simp_all <;> omega) | (exfalso; simp_all <;> omega))
      | (refine congrArg x (Fin.ext ?_)
         simp only [Fin.val_castAdd]
         congr 2
         ext
         simp only [Fin.val_last]
         omega)

/-- The circuit computing the rewiring `x ↦ x ∘ σ`. -/
def route {n m : ℕ} (σ : Fin m → Fin n) : Circ n m :=
  castOut (Nat.zero_add m) (seq (tapAll m σ) (par (dropAll n) (idn m)))

@[simp] lemma eval_route {n m : ℕ} (σ : Fin m → Fin n) (x : Fin n → Bool) :
    (route σ).eval x = x ∘ σ := by
  funext j
  simp only [route, eval_castOut, eval_seq, eval_par, eval_idn, eval_tapAll, Fin.append_val]
  rw [dif_neg (by simp), dif_neg (by simp)]
  simp only [Function.comp, Fin.val_cast]
  congr 2
  ext; simp

/-- Two circuits on the same inputs, outputs side by side. -/
def fanin {N m₁ m₂ : ℕ} (c₁ : Circ N m₁) (c₂ : Circ N m₂) : Circ N (m₁ + m₂) :=
  seq (route (Fin.append id id)) (par c₁ c₂)

@[simp] lemma eval_fanin {N m₁ m₂ : ℕ} (c₁ : Circ N m₁) (c₂ : Circ N m₂) (x : Fin N → Bool) :
    (fanin c₁ c₂).eval x = Fin.append (c₁.eval x) (c₂.eval x) := by
  simp only [fanin, eval_seq, eval_par, eval_route, Function.comp_def, Fin.append_left,
    Fin.append_right, id]

end Circ

/-- The inputs of `F`, followed by the constant lane. -/
def withOne {n : ℕ} (x : Fin n → Bool) : Fin (n + 1) → Bool := Fin.append x fun _ => true

@[simp] lemma withOne_castAdd {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    withOne x (Fin.castAdd 1 i) = x i := Fin.append_left _ _ _

@[simp] lemma withOne_natAdd {n : ℕ} (x : Fin n → Bool) (i : Fin 1) :
    withOne x (Fin.natAdd n i) = true := Fin.append_right _ _ _

/-- `F` is computed by a circuit whose extra last input is held `true`. -/
def Realizable {n m : ℕ} (F : BFun n m) : Prop :=
  ∃ c : Circ (n + 1) m, ∀ x, c.eval (withOne x) = F x

/-- The constant lane, as a one-output circuit. -/
def oneLane (n : ℕ) : Circ (n + 1) 1 := Circ.route fun _ => Fin.natAdd n 0

lemma eval_oneLane {n : ℕ} (x : Fin n → Bool) : (oneLane n).eval (withOne x) = fun _ => true := by
  funext j; simp [oneLane]

theorem realizable_route {n m : ℕ} (σ : Fin m → Fin n) : Realizable fun x : Fin n → Bool => x ∘ σ :=
  ⟨Circ.route (Fin.castAdd 1 ∘ σ), fun x => by funext j; simp⟩

theorem realizable_fanin {n m₁ m₂ : ℕ} {F₁ : BFun n m₁} {F₂ : BFun n m₂} (h₁ : Realizable F₁)
    (h₂ : Realizable F₂) : Realizable fun x => Fin.append (F₁ x) (F₂ x) := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  exact ⟨Circ.fanin c₁ c₂, fun x => by simp [hc₁, hc₂]⟩

/-- Realizable functions compose: the constant lane is forked past the first
    circuit into the second. -/
theorem realizable_comp {n k m : ℕ} {F : BFun n k} {G : BFun k m}
    (hF : Realizable F) (hG : Realizable G) : Realizable (G ∘ F) := by
  obtain ⟨c₁, hc₁⟩ := hF
  obtain ⟨c₂, hc₂⟩ := hG
  refine ⟨Circ.seq (Circ.fanin c₁ (oneLane n)) c₂, fun x => ?_⟩
  simp only [Circ.eval_seq, Circ.eval_fanin, hc₁, eval_oneLane, Function.comp]
  exact hc₂ (F x)

/-- A primitive, fed from the inputs only, is realizable. -/
theorem realizable_prim {n m : ℕ} (p : Prim n m) : Realizable p.eval :=
  ⟨Circ.seq (Circ.route (Fin.castAdd 1)) (Circ.prim p), fun x => by
    simp only [Circ.eval_seq, Circ.eval_route, Circ.eval_prim]
    congr 1
    funext i
    simp⟩

/-- A single-output function is realizable. -/
def Realizable₁ {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := Realizable fun x (_ : Fin 1) => f x

theorem realizable₁_var {n : ℕ} (i : Fin n) : Realizable₁ fun x : Fin n → Bool => x i :=
  realizable_route fun _ => i

theorem realizable₁_true (n : ℕ) : Realizable₁ fun _ : Fin n → Bool => true :=
  ⟨oneLane n, eval_oneLane⟩

theorem realizable₁_comp {n k : ℕ} {F : BFun n k} {g : (Fin k → Bool) → Bool}
    (hF : Realizable F) (hg : Realizable₁ g) : Realizable₁ fun x => g (F x) :=
  realizable_comp hF hg

/-- NOT, from the inhibit gate fed by the constant lane: `true ∧ ¬a`. -/
theorem realizable₁_not_var : Realizable₁ fun x : Fin 1 → Bool => !x 0 := by
  refine ⟨Circ.seq (Circ.seq (Circ.prim .cross) (Circ.prim .inh))
    (Circ.par (Circ.prim .wire) (Circ.prim .sink)), fun x => ?_⟩
  funext j
  rw [Subsingleton.elim j 0]
  simp [Prim.eval, withOne, Fin.append_val, Fin.rev]

theorem realizable₁_not {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Realizable₁ f) :
    Realizable₁ fun x => !f x :=
  realizable₁_comp hf (g := fun y => !y 0) realizable₁_not_var

/-- AND, straight from the `and` primitive. -/
theorem realizable₁_and_var : Realizable₁ fun x : Fin 2 → Bool => x 0 && x 1 :=
  realizable_prim Prim.and

theorem realizable₁_and {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : Realizable₁ f) (hg : Realizable₁ g) : Realizable₁ fun x => f x && g x := by
  have h := realizable₁_comp (realizable_fanin hf hg) realizable₁_and_var
  simpa [Fin.append_val] using h

theorem realizable₁_or {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : Realizable₁ f) (hg : Realizable₁ g) : Realizable₁ fun x => f x || g x := by
  have h := realizable₁_not (realizable₁_and (realizable₁_not hf) (realizable₁_not hg))
  simpa [Bool.not_and, Bool.not_not] using h

theorem realizable₁_false (n : ℕ) : Realizable₁ fun _ : Fin n → Bool => false := by
  simpa using realizable₁_not (realizable₁_true n)

/-- Restricting to the tail of the inputs. -/
theorem realizable₁_tail {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Realizable₁ f) :
    Realizable₁ fun x : Fin (n + 1) → Bool => f (Fin.tail x) :=
  realizable₁_comp (realizable_route Fin.succ) hf

/-- **Every single-output Boolean function is realizable** (Shannon expansion
    on the first input). -/
theorem realizable₁_all : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), Realizable₁ f
  | 0, f => by
    have hf : f = fun _ => f Fin.elim0 := by funext x; congr 1; funext i; exact i.elim0
    rw [hf]
    cases f Fin.elim0
    exacts [realizable₁_false 0, realizable₁_true 0]
  | n + 1, f => by
    have h₁ := realizable₁_tail (realizable₁_all fun y => f (Fin.cons true y))
    have h₀ := realizable₁_tail (realizable₁_all fun y => f (Fin.cons false y))
    have h := realizable₁_or (realizable₁_and (realizable₁_var 0) h₁)
      (realizable₁_and (realizable₁_not (realizable₁_var 0)) h₀)
    convert h using 3 with x
    conv_lhs => rw [← Fin.cons_self_tail x]
    cases x 0 <;> simp

/-- **Functional completeness.** Every Boolean function `F : BFun n m` is
    computed by a circuit of `wire`, `and`, `inh`, `fork`, `cross` and `sink`
    gates whose extra last input is the constant `true`. -/
theorem functional_completeness : ∀ {n m : ℕ} (F : BFun n m), Realizable F
  | n, 0, F => ⟨Circ.dropAll (n + 1), fun x => by funext j; exact j.elim0⟩
  | n, m + 1, F => by
    have h := realizable_fanin (functional_completeness fun x j => F x (Fin.castAdd 1 j))
      (realizable₁_all fun x => F x (Fin.natAdd m 0))
    convert h using 2 with x
    conv_lhs => rw [← Fin.append_castAdd_natAdd (f := F x)]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
