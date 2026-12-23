import GameOfLifeFormalization.Hardware.Controller
import GameOfLifeFormalization.Hardware.GlobalLoop

noncomputable section

/-!
# The global loop for a counter machine

`Controller.ctrl_exists` gives the controller block for `δ` on `nIn + 1 + a` lanes. Here it is
renamed to the width `245 + w` with `w = nL + 1 + a` (the looped lanes, the constant, the ancillas),
padded with straight lanes until `xo = 60 + X ≥ xoMin`, and turned into the parameters
`ControlStage.Geo` of the global loop (`GlobalLoop.g`). The zone path's length `Lg` is chosen to
satisfy the side conditions (`hk`, `room`).
-/

open LGate Device TickMachine CounterMachine Controller

namespace LoopInst

variable {S V : Type} [Fintype S] [DecidableEq S] [Inhabited S] [Fintype V] [DecidableEq V]
  [Inhabited V] (δ : S → Act Reg S) (disp : S → V)

/-- A block on a bus of equal width. -/
def castB {N M : ℕ} (h : N = M) (B : StdBlock kitG N) : StdBlock kitG M := h ▸ B

lemma castB_fn {N M : ℕ} (h : N = M) (B : StdBlock kitG N) (x : Fin M → Bool) (i : Fin M) :
    (castB h B).g.fn x i = B.g.fn (fun j => x (Fin.cast h j)) (Fin.cast h.symm i) := by
  subst h; rfl

/-- **The controller block at width `245 + w`.** -/
structure Ctrl where
  a : ℕ
  B : StdBlock kitG (245 + (nL S V + 1 + a))
  hB : ∀ x : Fin (245 + (nL S V + 1 + a)) → Bool, x ⟨245 + nL S V, by omega⟩ = true →
      ∀ (j : ℕ) (hj : j < 245 + nL S V + 1),
        B.g.fn x ⟨j, by omega⟩ = Controller.out δ disp
          (readCtl (V := V) fun i => x ⟨i, by have := i.isLt; unfold nIn lp0 at this; omega⟩)
          (readAns (S := S) (V := V) fun i => x ⟨i, by have := i.isLt; unfold nIn lp0 at this; omega⟩) j

/-- The chosen controller. -/
noncomputable def ctrl : Ctrl δ disp := Classical.choice <| by
  obtain ⟨a, B, h⟩ := ctrl_exists δ disp
  have e : nIn S V + 1 + a = 245 + (nL S V + 1 + a) := by unfold nIn lp0; omega
  refine ⟨⟨a, castB e B, fun x hx j hj => ?_⟩⟩
  rw [castB_fn]
  exact (h _ hx).2 j (by unfold nIn lp0; omega)

/-- The looped lanes: control, halt, display, the constant, the ancillas. -/
noncomputable abbrev w : ℕ := nL S V + 1 + (ctrl δ disp).a

lemma w_eq : w δ disp = nL S V + 1 + (ctrl δ disp).a := rfl

/-- The padded block: `xoMin / 30` periods of straight lanes after the controller. -/
noncomputable def blk : StdBlock kitG (245 + w δ disp) :=
  (ctrl δ disp).B.seq (StdBlock.rays kitG _ (TokenReturn.xoMin / 30))

lemma blk_fn : (blk δ disp).g.fn = (ctrl δ disp).B.g.fn := rfl
lemma blk_X : (blk δ disp).X = (ctrl δ disp).B.X + Kit.pitch + 30 * (TokenReturn.xoMin / 30) := rfl

/-- The controller's output lanes that the loop keeps are all its live ones. -/
lemma fn_off (y : Fin (245 + w δ disp) → Bool) (hy : y ⟨245 + nL S V, by rw [w_eq]; omega⟩ = true)
    (l : Fin (245 + w δ disp)) (hl : ¬ ControlStage.Kept l) : (blk δ disp).g.fn y l = false := by
  have hl' : (l : ℕ) < 245 := by unfold ControlStage.Kept at hl; omega
  have := w_eq δ disp
  rw [blk_fn, show l = ⟨l, by omega⟩ from rfl, (ctrl δ disp).hB y hy l (by omega)]
  unfold Controller.out
  unfold ControlStage.Kept at hl
  by_cases h5 : (l : ℕ) < 5
  · rw [if_pos h5]
  rw [if_neg h5]
  by_cases h239 : (l : ℕ) < 239
  · rw [dif_pos h239, if_neg (by omega)]
  rw [dif_neg h239, if_pos (by omega)]

/-- The zone path's length: the least, and what the controller's step `k` (`TokenReturn.Geo.hk`)
    and each looped lane (`PathStage.Geo.room`) need. -/
def Lg (k w : ℕ) : ℕ := TokenReturn.lgMin + 300 * k + (2 * Loop.nest + 3 * (Loop.nest / 4)) * w

/-- **The parameters of the global loop.** -/
noncomputable def geo : ControlStage.Geo where
  xo := 60 + (blk δ disp).X
  Lg := Lg (blk δ disp).k (w δ disp)
  k := (blk δ disp).k
  hxo := by have := (blk δ disp).hX; (simp only [consts] at *; omega)
  hLg := by
    simp only [Lg, consts]
    omega
  hk := by
    simp only [Lg, consts]
    omega
  hxo' := by
    simp only [blk_X, consts]
    omega
  hLg' := by
    simp only [Lg, consts]
    omega
  w := w δ disp
  hw := by rw [w_eq]; omega
  room := by
    simp only [Lg, consts]
    omega
  B := blk δ disp
  hX := rfl
  hkB := rfl
  cst := nL S V
  hcst := by rw [w_eq]; omega
  hoff := fun y hy l hl => fn_off δ disp y hy l hl

/-- **The global loop for `δ`.** -/
noncomputable def loop : SGate (6 + w δ disp) (6 + w δ disp) := GlobalLoop.g (geo δ disp)

end LoopInst
