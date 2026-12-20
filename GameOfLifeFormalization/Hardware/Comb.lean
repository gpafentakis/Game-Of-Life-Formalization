import GameOfLifeFormalization.Hardware.Bus

/-!
# Combs, reordered outputs, long sinks

* `LGate.extend0`: a gate without outputs, kept any number of periods longer (after its run it is
  its idle body, which is periodic).
* `LGate.comb`: a trunk of forks `k - 1, …, 0` ending in a sink; fork `j` sends its copy into lane
  `j`. The forks are concrete gates, the lanes are known only through their envelopes, so every side
  condition is a statement about lists of boxes (`CombStep`). The comb copies its input onto every
  lane: output `j` is lane `j`.
-/

namespace LGate

open BoundingBox

variable {n m : ℕ}

lemma par_latency {n₁ m₁ n₂ m₂ : ℕ} (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) (sp : ParSpec g₁ g₂) :
    (g₁.par g₂ sp).latency = g₁.latency := rfl
lemma par_period {n₁ m₁ n₂ m₂ : ℕ} (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) (sp : ParSpec g₁ g₂) :
    (g₁.par g₂ sp).period = Nat.lcm g₁.period g₂.period := rfl
lemma par_inp {n₁ m₁ n₂ m₂ : ℕ} (g₁ : LGate n₁ m₁) (g₂ : LGate n₂ m₂) (sp : ParSpec g₁ g₂) :
    (g₁.par g₂ sp).inp = Fin.append g₁.inp g₂.inp := rfl

/-- A bus's bodies, covered by all the lanes' body envelopes. -/
lemma IsBus.coveredT {w : ℕ} {g : Fin w → LGate 1 1} {ET E : Fin w → List BoundingBox} {L : ℕ}
    {G : LGate w w} (h : IsBus g ET E L G) :
    Covered G.tight ((List.finRange w).flatMap ET) := fun b hb => by
  obtain ⟨i, e, he, hs⟩ := h.tightT b hb
  exact ⟨e, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩, hs⟩

/-- A bus's work, covered by all the lanes' envelopes. -/
lemma IsBus.coveredP {w : ℕ} {g : Fin w → LGate 1 1} {ET E : Fin w → List BoundingBox} {L : ℕ}
    {G : LGate w w} (h : IsBus g ET E L G) :
    Covered G.procs ((List.finRange w).flatMap E) := fun b hb => by
  obtain ⟨i, e, he, hs⟩ := h.procs b hb
  exact ⟨e, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩, hs⟩

/-- **A long sink.** A gate without outputs, `t` periods longer. -/
def extend0 (g : LGate n 0) (t : ℕ) : LGate n 0 where
  __         := g
  latency    := g.latency + g.period * t
  procs      := g.procs ++ g.tight
  proc x := by
    refine StaysIn.append ((g.proc x).mono fun b hb => List.mem_append_left _ hb) ?_
    rw [g.run x, signals_zero, Finset.union_empty]
    exact (g.body_staysIn _).mono fun b hb => List.mem_append_right _ hb
  run x := by
    rw [add_comm, Function.iterate_add_apply, g.run x, signals_zero, Finset.union_empty]
    exact g.idle (dvd_mul_right _ _)

section Comb

variable (f : ℕ → LGate 1 2) (ℓ : ℕ → LGate 1 1) (s : LGate 1 0) (M : ℕ)
  (LT LP : ℕ → List BoundingBox)

/-- The input of the comb of `k` forks. -/
def combInp : ℕ → Port
  | 0 => s.inp 0
  | k + 1 => (f k).inp 0

/-- The latency of the comb of `k` forks. -/
def combLat : ℕ → ℕ
  | 0 => s.latency
  | k + 1 => (f k).latency + 4 * M + combLat k

/-- Envelope of the bodies of the comb of `k` forks. -/
def combT : ℕ → List BoundingBox
  | 0 => s.tight
  | k + 1 => (f k).tight ++ (combT k ++ LT k)

/-- The two wires out of fork `k`. -/
def combCors (k : ℕ) : List BoundingBox := [((f k).out 0).corridor M, ((f k).out 1).corridor M]

/-- Envelope of the work of the comb of `k` forks; it holds the bodies too (`combT_cov`), so
    each level adds only its own boxes. -/
def combP : ℕ → List BoundingBox
  | 0 => s.procs ++ s.tight
  | k + 1 => (f k).procs ++ (f k).tight ++ combCors f M k ++ LT k ++ (combP k ++ LP k)

lemma combT_cov : ∀ k, Covered (combT f s LT k) (combP f s M LT LP k)
  | 0 => (Covered.refl s.tight).right
  | k + 1 => ((Covered.refl _).mono fun e he => by simp [combP, he]).append
      (((combT_cov k).mono fun e he => by simp [combP, he]).append
        ((Covered.refl _).mono fun e he => by simp [combP, he]))

/-- What fork `k` needs: its wires into the comb below and into lane `k`, the
    lane's latency, and the separations, all on envelopes. -/
structure CombStep (k : ℕ) : Prop where
  w₀ : ((f k).out 0).advance M = combInp f s k
  w₁ : ((f k).out 1).advance M = (ℓ k).inp 0
  lat : (ℓ k).latency = combLat f s M k
  s₁ : BoxesSep (f k).tight (combT f s LT k ++ LT k)
  s₂ : BoxesSep (f k).procs (combT f s LT k ++ LT k)
  s₃ : BoxesSep (f k).tight (combP f s M LT LP k ++ LP k)
  s₄ : BoxesSep (f k).tight (combCors f M k)
  s₅ : BoxesSep (combCors f M k) (combT f s LT k ++ LT k)
  s₆ : BoxSep (((f k).out 0).corridor M) (((f k).out 1).corridor M)
  p₁ : BoxesSep (combT f s LT k) (LT k)
  p₂ : BoxesSep (combP f s M LT LP k) (LP k)

/-- What the comb of `k` forks is. -/
structure IsComb (k : ℕ) (g : LGate 1 k) : Prop where
  inp : g.inp 0 = combInp f s k
  out : ∀ j : Fin k, g.out j = (ℓ j).out 0
  fn : g.fn = fun x _ => x 0
  latency : g.latency = combLat f s M k
  period : g.period ∣ Kit.period
  tight : Covered g.tight (combT f s LT k)
  procs : Covered g.procs (combP f s M LT LP k)

variable {f ℓ s M LT LP}

/-- **The comb.** -/
def comb (n : ℕ) (hM : 1 ≤ M) (h60M : Kit.period ∣ 4 * M)
    (hf : ∀ k, (f k).fn = (fun x _ => x 0) ∧ (f k).period ∣ Kit.period ∧ Kit.period ∣ (f k).latency)
    (hs : s.period ∣ Kit.period ∧ Kit.period ∣ s.latency)
    (hℓ : ∀ k, (ℓ k).fn = id ∧ (ℓ k).period ∣ Kit.period ∧ Covered (ℓ k).tight (LT k) ∧
      Covered (ℓ k).procs (LP k))
    (hstep : ∀ k < n, CombStep f ℓ s M LT LP k) :
    (k : ℕ) → k ≤ n → {g : LGate 1 k // IsComb f ℓ s M LT LP k g ∧ Kit.period ∣ g.latency}
  | 0, _ => ⟨s, ⟨rfl, fun j => j.elim0, funext fun x => funext fun j => j.elim0, rfl, hs.1,
      Covered.refl _, (Covered.refl _).left⟩, hs.2⟩
  | k + 1, hk =>
    let A := comb n hM h60M hf hs hℓ hstep k (by omega)
    let hA := A.2.1
    let st := hstep k (by omega)
    let pspec : ParSpec A.1 (ℓ k) :=
      { hlat := by rw [hA.latency, st.lat]
        sep_bodies := BoxesSep.of_covered hA.tight (hℓ k).2.2.1 st.p₁
        sep_proc := BoxesSep.of_covered hA.procs (hℓ k).2.2.2 st.p₂ }
    let B := A.1.par (ℓ k) pspec
    have hBT : Covered B.tight (combT f s LT k ++ LT k) := par_tight_covered _ hA.tight (hℓ k).2.2.1
    have hBP : Covered B.procs (combP f s M LT LP k ++ LP k) := par_procs_covered _ hA.procs (hℓ k).2.2.2
    have hBper : B.period ∣ Kit.period := Nat.lcm_dvd hA.period (hℓ k).2.1
    have hcor : ∀ j : Fin 2, ((f k).out j).corridor M ∈ combCors f M k := by
      intro j; fin_cases j <;> simp [combCors]
    let sspec : SeqSpec (f k) B :=
      { M := M, hM := hM
        wire := fun j => by
          fin_cases j
          · show ((f k).out 0).advance M = Fin.append A.1.inp (ℓ k).inp (Fin.castAdd 1 0)
            rw [Fin.append_left, hA.inp, st.w₀]
          · show ((f k).out 1).advance M = Fin.append A.1.inp (ℓ k).inp (Fin.natAdd 1 0)
            rw [Fin.append_right, st.w₁]
        div₂₁ := dvd_trans hBper (hf k).2.2
        div₁M := dvd_trans (hf k).2.1 h60M
        div₂M := dvd_trans hBper h60M
        div₁₂ := by show (f k).period ∣ A.1.latency; exact dvd_trans (hf k).2.1 A.2.2
        sep_bodies := BoxesSep.of_covered (Covered.refl _) hBT st.s₁
        sep_proc₁ := BoxesSep.of_covered (Covered.refl _) hBT st.s₂
        sep_proc₂ := BoxesSep.of_covered (Covered.refl _) hBP st.s₃
        sep_w₁ := fun j a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact st.s₄ a ha _ (hcor j)
        sep_w₂ := fun j a ha b hb => by
          rw [List.mem_singleton] at ha; subst ha
          exact BoxesSep.of_covered (Covered.refl _) hBT st.s₅ _ (hcor j) b hb
        sep_ww := BoxSep.fin2 st.s₆ }
    ⟨(f k).seq B sspec,
      ⟨rfl,
       Fin.addCases (fun i => (Fin.append_left _ _ i).trans (hA.out i))
         fun j => by rw [Fin.fin_one_eq_zero j]; exact Fin.append_right _ _ 0,
       by
          rw [seq_fn, par_fn, hA.fn, (hℓ k).1, (hf k).1]
          funext x j
          simp only [BFun.par, Function.comp]
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [Fin.fin_one_eq_zero],
       by show (f k).latency + 4 * M + A.1.latency = _; rw [hA.latency]; rfl,
       Nat.lcm_dvd (hf k).2.1 hBper,
       seq_tight_covered sspec (Covered.refl _) hBT,
       (seq_procs_covered sspec (Covered.refl _) (Covered.refl _)
         (hBT.trans ((combT_cov f s M LT LP k).left.append (Covered.refl _).right)) hBP fun j c hc =>
         ⟨c, List.mem_singleton.1 hc ▸ hcor j, by unfold BoundingBox.Sub; omega⟩).mono fun e he => by
           simp only [combP, List.mem_append] at he ⊢; tauto⟩,
      by
        show Kit.period ∣ (f k).latency + 4 * M + A.1.latency
        exact dvd_add (dvd_add (hf k).2.2 h60M) A.2.2⟩

end Comb

end LGate
