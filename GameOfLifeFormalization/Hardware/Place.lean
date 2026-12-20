import GameOfLifeFormalization.Hardware.Device

/-!
# Translating stateful gates

Life commutes with translation (`stepSet_iterate_shift`). So a stateful gate can be
placed anywhere, with the same states, ticks and functions.
-/

open LifeSet

namespace Device

/-- The set `S` moved by `d`. -/
def shift (S : Set (ℤ × ℤ)) (d : ℤ × ℤ) : Set (ℤ × ℤ) := {p | p - d ∈ S}

lemma mem_shift {S : Set (ℤ × ℤ)} {d p : ℤ × ℤ} : p ∈ shift S d ↔ p - d ∈ S := Iff.rfl

lemma shift_union (A B : Set (ℤ × ℤ)) (d : ℤ × ℤ) : shift (A ∪ B) d = shift A d ∪ shift B d := rfl

lemma shift_mono {A B : Set (ℤ × ℤ)} (h : A ⊆ B) (d : ℤ × ℤ) : shift A d ⊆ shift B d :=
  fun _ hp => h hp

lemma shift_coe (s : GameState) (d : ℤ × ℤ) :
    shift (s : Set (ℤ × ℤ)) d = ((s.image (· + d) : GameState) : Set (ℤ × ℤ)) := by
  ext p
  simp only [mem_shift, Finset.mem_coe, Finset.mem_image]
  exact ⟨fun h => ⟨p - d, h, by simp⟩, fun ⟨q, hq, e⟩ => by rw [← e]; simpa using hq⟩

lemma nbrs_shift (S : Set (ℤ × ℤ)) (d p : ℤ × ℤ) : nbrs (shift S d) p = nbrs S (p - d) := by
  unfold nbrs
  congr 1
  refine List.filter_congr fun e _ => ?_
  rw [decide_eq_decide, mem_shift]
  constructor <;> intro h <;> convert h using 2 <;> simp <;> ring

/-- **Life commutes with translation.** -/
lemma stepSet_shift (S : Set (ℤ × ℤ)) (d : ℤ × ℤ) : stepSet (shift S d) = shift (stepSet S) d := by
  ext p
  simp only [stepSet, Set.mem_setOf_eq, mem_shift, nbrs_shift]

lemma stepSet_iterate_shift (S : Set (ℤ × ℤ)) (d : ℤ × ℤ) (k : ℕ) :
    stepSet^[k] (shift S d) = shift (stepSet^[k] S) d := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepSet_shift, ih]

lemma sig_translate {n : ℕ} (ps : Fin n → Port) (x : Fin n → Bool) (d : ℤ × ℤ) :
    sig (fun i => (ps i).translate d) x = shift (sig ps x) d := by
  rw [sig, sig, signals_translate, shift_coe]

lemma farSets_shift {A B : Set (ℤ × ℤ)} (h : FarSets A B) (d : ℤ × ℤ) :
    FarSets (shift A d) (shift B d) := by
  intro p hp q hq
  have := h _ hp _ hq
  unfold Far at this ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at this
  omega

namespace SGate

variable {n m : ℕ}

/-- **The gate `g` moved by `d`.** -/
def translate (g : SGate n m) (d : ℤ × ℤ) : SGate n m where
  __ := g
  body s := shift (g.body s) d
  inp i := (g.inp i).translate d
  out j := (g.out j).translate d
  tight := shift g.tight d
  procs := shift g.procs d
  idle_run s k hk := by rw [stepSet_iterate_shift, g.idle_run s k hk]
  idle_in s k := by rw [stepSet_iterate_shift]; exact shift_mono (g.idle_in s k) d
  run s x hx := by
    rw [sig_translate, sig_translate, ← shift_union, stepSet_iterate_shift, g.run s x hx,
      shift_union]
  run_in s x hx k hk := by
    rw [sig_translate, ← shift_union, stepSet_iterate_shift]
    exact shift_mono (g.run_in s x hx k hk) d

end SGate

end Device
