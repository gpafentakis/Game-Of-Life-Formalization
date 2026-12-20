import GameOfLifeFormalization.Logic.BooleanCircuit
import Mathlib.GroupTheory.Perm.Sign

/-!
# Bus circuits

A *bus circuit* has as many lanes out as in, the shape a Life layout implements directly.
Primitives: `wire`, `fork` `(a, b) ↦ (a, a)`, `inh` `(a, b) ↦ (a ∧ ¬b, false)`, `cross` `(a, b) ↦
(b, a)`. The semantics acts on streams `ℕ → Bool` (a width-`w` bus changes lanes `< w`, so lane
arithmetic is plain `ℕ`); `Bus.eval` is the `Fin` view. `Bus.perm_realizable`: every lane
permutation is a bus circuit; `circ_busImpl`: every `Circ` compiles to one; `bus_complete`: **every
Boolean function is a bus circuit** fed with the inputs, a constant-`true` lane and spare lanes.
-/

/-- Bus primitives, indexed by their number of lanes. -/
inductive BPrim : ℕ → Type where
  | wire  : BPrim 1
  | fork  : BPrim 2
  | inh   : BPrim 2
  | cross : BPrim 2
  deriving DecidableEq

/-- A primitive acting on the first lanes of a stream. -/
def BPrim.run : {w : ℕ} → BPrim w → (ℕ → Bool) → (ℕ → Bool)
  | _, .wire  => id
  | _, .fork  => fun x j => if j < 2 then x 0 else x j
  | _, .inh   => fun x j => if j = 0 then (x 0 && !x 1) else if j = 1 then false else x j
  | _, .cross => fun x j => if j = 0 then x 1 else if j = 1 then x 0 else x j

/-- Bus circuits: lane-preserving composition of primitives. -/
inductive Bus : ℕ → Type where
  | nil : Bus 0
  | prim {w : ℕ} : BPrim w → Bus w
  | seq {w : ℕ} : Bus w → Bus w → Bus w
  | par {w₁ w₂ : ℕ} : Bus w₁ → Bus w₂ → Bus (w₁ + w₂)
  | cast {w w' : ℕ} : w = w' → Bus w → Bus w'

namespace Bus

/-- Lanes `k, k+1, …` of a stream, renumbered from `0`. -/
def shift (k : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun i => x (k + i)

def run : {w : ℕ} → Bus w → (ℕ → Bool) → (ℕ → Bool)
  | _, .nil      => id
  | _, .prim p   => p.run
  | _, .seq a b  => fun x => b.run (a.run x)
  | _, @par w₁ _ a b => fun x j => if j < w₁ then a.run x j else b.run (shift w₁ x) (j - w₁)
  | _, .cast _ b => b.run

@[simp] lemma run_prim {w : ℕ} (p : BPrim w) : (prim p).run = p.run := rfl
@[simp] lemma run_seq {w : ℕ} (a b : Bus w) (x : ℕ → Bool) : (seq a b).run x = b.run (a.run x) :=
  rfl
lemma run_par {w₁ w₂ : ℕ} (a : Bus w₁) (b : Bus w₂) (x : ℕ → Bool) (j : ℕ) :
    (par a b).run x j = if j < w₁ then a.run x j else b.run (shift w₁ x) (j - w₁) := rfl
@[simp] lemma run_cast {w w' : ℕ} (h : w = w') (b : Bus w) : (cast h b).run = b.run := rfl

/-- A bus leaves the lanes above its width alone. -/
lemma run_ge : ∀ {w : ℕ} (b : Bus w) (x : ℕ → Bool) (j : ℕ), w ≤ j → b.run x j = x j
  | _, .nil, _, _, _ => rfl
  | _, .prim .wire, _, _, _ => rfl
  | _, .prim .fork, x, j, h => by simp [BPrim.run]; omega
  | _, .prim .inh, x, j, h => by
    simp only [run_prim, BPrim.run]; rw [if_neg (by omega), if_neg (by omega)]
  | _, .prim .cross, x, j, h => by
    simp only [run_prim, BPrim.run]; rw [if_neg (by omega), if_neg (by omega)]
  | _, .seq a b, x, j, h => by rw [run_seq, run_ge b _ j h, run_ge a _ j h]
  | _, @par w₁ w₂ a b, x, j, h => by
    rw [run_par, if_neg (by omega), run_ge b _ _ (by omega)]
    simp only [shift]
    congr 1
    omega
  | _, .cast rfl b, x, j, h => run_ge b x j h

/-- The first `w` output lanes depend only on the first `w` input lanes. -/
lemma run_congr : ∀ {w : ℕ} (b : Bus w) {x y : ℕ → Bool}, (∀ i < w, x i = y i) →
    ∀ j < w, b.run x j = b.run y j
  | _, .nil, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, .prim .wire, _, _, h, j, hj => h j hj
  | _, .prim .fork, x, y, h, j, hj => by
    simp only [run_prim, BPrim.run, if_pos hj]; exact h 0 (by omega)
  | _, .prim .inh, x, y, h, j, hj => by
    simp only [run_prim, BPrim.run]
    rw [h 0 (by omega), h 1 (by omega), h j hj]
  | _, .prim .cross, x, y, h, j, hj => by
    simp only [run_prim, BPrim.run]
    rw [h 0 (by omega), h 1 (by omega), h j hj]
  | _, .seq a b, x, y, h, j, hj => by
    rw [run_seq, run_seq]
    exact run_congr b (fun i hi => run_congr a h i hi) j hj
  | _, @par w₁ w₂ a b, x, y, h, j, hj => by
    rw [run_par, run_par]
    split_ifs with h₁
    · exact run_congr a (fun i hi => h i (by omega)) j h₁
    · exact run_congr b (fun i hi => h (w₁ + i) (by omega)) (j - w₁) (by omega)
  | _, .cast rfl b, x, y, h, j, hj => run_congr b h j hj

/-- `r` parallel wires. -/
def ids : (r : ℕ) → Bus r
  | 0     => nil
  | r + 1 => par (ids r) (prim .wire)

@[simp] lemma run_ids (r : ℕ) (x : ℕ → Bool) : (ids r).run x = x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext j
    simp only [ids, run_par, ih, run_prim, BPrim.run, id, shift]
    split_ifs
    · rfl
    · congr 1; omega

/-- A bus widened to `W` lanes (the extra lanes are wires). -/
def pad {w : ℕ} (b : Bus w) (W : ℕ) (h : w ≤ W) : Bus W := cast (by omega) (par b (ids (W - w)))

@[simp] lemma run_pad {w : ℕ} (b : Bus w) (W : ℕ) (h : w ≤ W) : (b.pad W h).run = b.run := by
  funext x j
  simp only [pad, run_cast, run_par, run_ids, shift]
  split_ifs with hj
  · rfl
  · rw [run_ge b x j (by omega)]; congr 1; omega

/-- The `Fin` view: a function on `w` Booleans. -/
def eval {w : ℕ} (b : Bus w) (x : Fin w → Bool) (j : Fin w) : Bool :=
  b.run (fun i => if h : i < w then x ⟨i, h⟩ else false) j

/-- Cross lanes `i` and `i+1` of an `n+1`-lane bus. -/
def adj (n : ℕ) (i : Fin n) : Bus (n + 1) :=
  pad (par (ids i) (prim .cross)) (n + 1) (by have := i.isLt; omega)

lemma run_adj (n : ℕ) (i : Fin n) (x : ℕ → Bool) (j : ℕ) (hj : j < n + 1) :
    (adj n i).run x j = x (Equiv.swap i.castSucc i.succ ⟨j, hj⟩) := by
  simp only [adj, run_pad, run_par, run_ids, run_prim, BPrim.run, shift]
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> (try simp only [Fin.val_succ, Fin.val_castSucc]) <;>
    first | rfl | (exfalso; omega) | (congr 1; omega)

/-- **Every permutation of the lanes is realised by crossings.** -/
theorem perm_realizable {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    ∃ b : Bus w, ∀ x, ∀ j (hj : j < w), b.run x j = x (σ ⟨j, hj⟩) := by
  cases w with
  | zero => exact ⟨nil, fun x j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction with
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      exact ⟨adj n i, run_adj n i⟩
    | one => exact ⟨ids (n + 1), fun x j hj => by simp⟩
    | mul τ υ _ _ hτ hυ =>
      obtain ⟨bτ, hbτ⟩ := hτ
      obtain ⟨bυ, hbυ⟩ := hυ
      refine ⟨seq bτ bυ, fun x j hj => ?_⟩
      rw [run_seq, hbυ, hbτ]
      rfl

/-- A lane map with an inverse on `[0, w)` is a bus circuit. -/
theorem lanes_realizable (w : ℕ) (π ρ : ℕ → ℕ) (hπ : ∀ i < w, π i < w) (hρ : ∀ i < w, ρ i < w)
    (h₁ : ∀ i < w, ρ (π i) = i) (h₂ : ∀ i < w, π (ρ i) = i) :
    ∃ b : Bus w, ∀ x, ∀ j < w, b.run x j = x (π j) := by
  let σ : Equiv.Perm (Fin w) :=
    { toFun := fun i => ⟨π i, hπ i i.isLt⟩
      invFun := fun i => ⟨ρ i, hρ i i.isLt⟩
      left_inv := fun i => Fin.ext (h₁ i i.isLt)
      right_inv := fun i => Fin.ext (h₂ i i.isLt) }
  obtain ⟨b, hb⟩ := perm_realizable σ
  exact ⟨b, fun x j hj => hb x j hj⟩

/-- Swap two adjacent blocks: lanes `(u, v, w, z)` with sizes `(p, q, r, ·)`
    become `(u, w, v, z)`. -/
def shufVal (p q r : ℕ) (i : ℕ) : ℕ :=
  if i < p then i else if i < p + r then i + q else if i < p + r + q then i - r else i

theorem shuffle_realizable (p q r W : ℕ) (hW : p + q + r ≤ W) :
    ∃ b : Bus W, ∀ x, ∀ j < W, b.run x j = x (shufVal p q r j) :=
  lanes_realizable W _ (shufVal p r q)
    (fun i hi => by unfold shufVal; split_ifs <;> omega)
    (fun i hi => by unfold shufVal; split_ifs <;> omega)
    (fun i _ => by unfold shufVal; split_ifs <;> omega)
    (fun i _ => by unfold shufVal; split_ifs <;> omega)

end Bus

/-- `b` computes `f` on its first `m` lanes from the first `N` lanes, whatever
    the spare lanes carry. -/
def BusImpl {N m : ℕ} (f : BFun N m) : Prop :=
  ∃ a : ℕ, ∃ b : Bus (N + a), m ≤ N + a ∧
    ∀ (x : ℕ → Bool) (j : ℕ) (hj : j < m), b.run x j = f (fun i => x i) ⟨j, hj⟩

namespace BusImpl

open Bus

/-- Each `Circ` primitive as a small bus circuit. -/
theorem prim {N m : ℕ} (p : Prim N m) : BusImpl p.eval := by
  cases p with
  | wire =>
    refine ⟨0, Bus.prim .wire, le_rfl, fun x j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rfl
  | and =>
    -- (a, b, g) ↦ (a, g, b) ↦ (a, a, b) ↦ (a, a∧¬b, 0) ↦ (a∧¬(a∧¬b), 0, 0)
    refine ⟨1, seq (@Bus.par 1 2 (Bus.prim .wire) (Bus.prim .cross))
      (seq (pad (Bus.prim .fork) 3 (by omega))
        (seq (@Bus.par 1 2 (Bus.prim .wire) (Bus.prim .inh))
          (pad (Bus.prim .inh) 3 (by omega)))), by omega, fun x j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp only [run_seq, run_pad, run_par, run_prim, BPrim.run, shift, Prim.eval, id]
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  | inh =>
    -- (a, b, g, h) ↦ (a, g, b, h) ↦ (a, a, b, b) ↦ (a, b, a, b)
    --   ↦ (a∧¬b, 0, b, a) ↦ (a∧¬b, 0, b∧¬a, 0) ↦ (a∧¬b, b∧¬a, 0, 0)
    refine ⟨2, seq (@Bus.par 1 3 (Bus.prim .wire) (pad (Bus.prim .cross) 3 (by omega)))
      (seq (@Bus.par 2 2 (Bus.prim .fork) (Bus.prim .fork))
        (seq (@Bus.par 1 3 (Bus.prim .wire) (pad (Bus.prim .cross) 3 (by omega)))
          (seq (@Bus.par 2 2 (Bus.prim .inh) (Bus.prim .cross))
            (seq (@Bus.par 2 2 (ids 2) (Bus.prim .inh))
              (@Bus.par 1 3 (Bus.prim .wire) (pad (Bus.prim .cross) 3 (by omega))))))), by omega,
      fun x j hj => ?_⟩
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;>
    · simp only [run_seq, run_pad, run_par, run_ids, run_prim, BPrim.run, shift, Prim.eval, id]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
  | fork =>
    refine ⟨1, Bus.prim .fork, le_rfl, fun x j hj => ?_⟩
    simp [BPrim.run, Prim.eval, hj]
  | cross =>
    refine ⟨0, Bus.prim .cross, le_rfl, fun x j hj => ?_⟩
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  | sink => exact ⟨0, Bus.prim .wire, by omega, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩

theorem empty : BusImpl (Circ.empty.eval) :=
  ⟨0, Bus.nil, le_rfl, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- Sequential composition: run `b₁`, then `b₂` on the first lanes. -/
theorem seq {N k m : ℕ} {f : BFun N k} {g : BFun k m} (hf : BusImpl f) (hg : BusImpl g) :
    BusImpl (BFun.seq f g) := by
  obtain ⟨a₁, b₁, h₁, e₁⟩ := hf
  obtain ⟨a₂, b₂, h₂, e₂⟩ := hg
  refine ⟨a₁ + (k + a₂), Bus.seq (b₁.pad _ (by omega)) (b₂.pad _ (by omega)), by omega,
    fun x j hj => ?_⟩
  rw [run_seq, run_pad, run_pad, e₂ _ j hj]
  simp only [BFun.seq]
  congr 1
  funext i
  exact e₁ x i i.isLt

/-- Parallel composition: shuffle the second inputs above the first part's
    spare lanes, run both parts, shuffle the second outputs down. -/
theorem par {N₁ m₁ N₂ m₂ : ℕ} {f : BFun N₁ m₁} {g : BFun N₂ m₂} (hf : BusImpl f)
    (hg : BusImpl g) : BusImpl (BFun.par f g) := by
  obtain ⟨a₁, b₁, h₁, e₁⟩ := hf
  obtain ⟨a₂, b₂, h₂, e₂⟩ := hg
  obtain ⟨s₁, hs₁⟩ := shuffle_realizable N₁ N₂ a₁ (N₁ + N₂ + (a₁ + a₂)) (by omega)
  obtain ⟨s₂, hs₂⟩ := shuffle_realizable m₁ (N₁ + a₁ - m₁) m₂ (N₁ + N₂ + (a₁ + a₂)) (by omega)
  refine ⟨a₁ + a₂, Bus.seq s₁ (Bus.seq (Bus.cast (by omega) (Bus.par b₁ b₂)) s₂), by omega,
    fun x j hj => ?_⟩
  rw [run_seq, run_seq, hs₂ _ j (by omega), run_cast, run_par]
  simp only [BFun.par, Fin.append_val]
  unfold shufVal
  split_ifs with c₁ c₂ c₃ <;> try omega
  · -- an output of `f`
    rw [e₁ _ _ c₁]
    congr 1
    funext i
    rw [hs₁ x i (by omega), Fin.val_castAdd]
    unfold shufVal
    rw [if_pos i.isLt]
  · -- an output of `g`
    rw [e₂ _ _ (by omega)]
    congr 1
    · funext i
      simp only [shift, Fin.val_natAdd]
      rw [hs₁ x _ (by omega)]
      unfold shufVal
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    · ext; simp; omega

end BusImpl

/-- Every circuit compiles to a bus circuit. -/
theorem circ_busImpl : ∀ {N m : ℕ} (c : Circ N m), BusImpl c.eval
  | _, _, .empty => BusImpl.empty
  | _, _, .prim p => BusImpl.prim p
  | _, _, .seq c d => BusImpl.seq (circ_busImpl c) (circ_busImpl d)
  | _, _, .par c d => BusImpl.par (circ_busImpl c) (circ_busImpl d)

/-- **Every Boolean function is a bus circuit.** Lanes `0, …, n-1` carry the inputs, lane `n`
    carries `true`, the other lanes carry anything; the outputs appear on lanes `0, …, m-1`. -/
theorem bus_complete {n m : ℕ} (F : BFun n m) :
    ∃ a : ℕ, ∃ b : Bus (n + 1 + a), m ≤ n + 1 + a ∧
      ∀ (x : ℕ → Bool), x n = true → ∀ (j : ℕ) (hj : j < m),
        b.run x j = F (fun i => x i) ⟨j, hj⟩ := by
  obtain ⟨c, hc⟩ := functional_completeness F
  obtain ⟨a, b, h, e⟩ := circ_busImpl c
  refine ⟨a, b, h, fun x hx j hj => ?_⟩
  rw [e _ _ hj, ← hc]
  congr 2
  funext i
  simp only [withOne, Fin.append_val]
  split_ifs with hi
  · rfl
  · rw [show (i : ℕ) = n by omega, hx]
