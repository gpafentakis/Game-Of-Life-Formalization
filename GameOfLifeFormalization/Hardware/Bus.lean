import GameOfLifeFormalization.Hardware.Envelope

/-!
# Many one-lane gates side by side

`LGate.lanes` puts `w` one-lane gates in parallel. Each lane is covered by an *envelope* (a short
list of boxes holding its bodies and its work), and the envelopes are pairwise far apart. The lanes
then compose by `par` one at a time, and the composite carries each lane's port and the identity.

The envelopes are what the layout certifies: a few boxes per lane, compared pairwise, instead of
every box of every tile.
-/

namespace LGate

open BoundingBox

/-- What a bus of lanes guarantees. -/
structure IsBus {w : ℕ} (g : Fin w → LGate 1 1) (ET E : Fin w → List BoundingBox) (L : ℕ)
    (G : LGate w w) : Prop where
  inp : ∀ i, G.inp i = (g i).inp 0
  out : ∀ i, G.out i = (g i).out 0
  fn : G.fn = id
  latency : G.latency = L
  period : G.period ∣ Kit.period
  tight : ∀ b ∈ G.tight, ∃ i, ∃ e ∈ E i, b.Sub e
  tightT : ∀ b ∈ G.tight, ∃ i, ∃ e ∈ ET i, b.Sub e
  procs : ∀ b ∈ G.procs, ∃ i, ∃ e ∈ E i, b.Sub e

lemma snoc_cover {w : ℕ} {E : Fin (w + 1) → List BoundingBox} {X Y : List BoundingBox}
    (hX : ∀ b ∈ X, ∃ i : Fin w, ∃ e ∈ E i.castSucc, b.Sub e) (hY : Covered Y (E (Fin.last w))) :
    ∀ b ∈ X ++ Y, ∃ i, ∃ e ∈ E i, b.Sub e := fun b hb => by
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨i, e, he, hbe⟩ := hX b hb; exact ⟨_, e, he, hbe⟩
  · obtain ⟨e, he, hbe⟩ := hY b hb; exact ⟨_, e, he, hbe⟩

/-- **Lanes side by side.** One-lane identity gates of one latency, each
    covered by its envelope, the envelopes pairwise far apart. The bodies are
    also covered by a second family `ET` (the envelope of the bodies alone). -/
def lanes : (w : ℕ) → (g : Fin w → LGate 1 1) → (ET E : Fin w → List BoundingBox) → (L : ℕ) →
    (hL : ∀ i, (g i).latency = L) → (hfn : ∀ i, (g i).fn = id) →
    (hper : ∀ i, (g i).period ∣ Kit.period) →
    (hc : ∀ i, Covered (g i).tight (E i) ∧ Covered (g i).procs (E i)) →
    (hcT : ∀ i, Covered (g i).tight (ET i)) →
    (hs : ∀ i j, i < j → BoxesSep (E i) (E j)) → {G : LGate w w // IsBus g ET E L G}
  | 0, _, _, _, L, _, _, _, _, _, _ =>
    ⟨void L, fun i => i.elim0, fun i => i.elim0, rfl, rfl, one_dvd _,
      fun b hb => by simp [void] at hb, fun b hb => by simp [void] at hb,
      fun b hb => by simp [void] at hb⟩
  | w + 1, g, ET, E, L, hL, hfn, hper, hc, hcT, hs =>
    let A := lanes w (fun i => g i.castSucc) (fun i => ET i.castSucc) (fun i => E i.castSucc) L
      (fun i => hL _) (fun i => hfn _) (fun i => hper _) (fun i => hc _) (fun i => hcT _)
      (fun i j h => hs _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
    let hA := A.2
    have hsep : ∀ b, (∃ i : Fin w, ∃ e ∈ E i.castSucc, b.Sub e) → ∀ c, (∃ f ∈ E (Fin.last w), c.Sub f) →
        BoxSep b c := by
      rintro b ⟨i, e, he, hbe⟩ c ⟨f, hf, hcf⟩
      exact BoxSep.of_sub hbe hcf (hs _ _ (Fin.castSucc_lt_last i) e he f hf)
    let spec : ParSpec A.1 (g (Fin.last w)) :=
      { hlat := by rw [hA.latency, hL]
        sep_bodies := fun b hb c hc' => hsep b (hA.tight b hb) c ((hc _).1 c hc')
        sep_proc := fun b hb c hc' => hsep b (hA.procs b hb) c ((hc _).2 c hc') }
    ⟨A.1.par (g (Fin.last w)) spec,
      { inp := Fin.addCases (fun i => (Fin.append_left _ _ i).trans (hA.inp i))
          fun j => by rw [Fin.fin_one_eq_zero j]; exact Fin.append_right _ _ 0
        out := Fin.addCases (fun i => (Fin.append_left _ _ i).trans (hA.out i))
          fun j => by rw [Fin.fin_one_eq_zero j]; exact Fin.append_right _ _ 0
        fn := by
          rw [par_fn, hA.fn, hfn]
          funext x
          exact Fin.append_castAdd_natAdd
        latency := hA.latency
        period := Nat.lcm_dvd hA.period (hper _)
        tight := snoc_cover hA.tight (hc _).1
        tightT := snoc_cover hA.tightT (hcT _)
        procs := snoc_cover hA.procs (hc _).2 }⟩

end LGate
