import GameOfLifeFormalization.Hardware.Register

/-!
# Register zones: generic facts

For any table, no cells: `lane p = col - row` is constant along a glider, so lanes 5 apart are far
(`lane_gl`, `lane_con`); under `RunGe b` every cell is a glider in flight or has diagonal at least
`lo + 6b` (`cfgAt_sub`); `cfgAt_shift` restarts the train at any time; `run_shift`, `runGe_shift`:
the abstract register is translation invariant, so operations are checked at position 0.
-/

open LifeSet Device

namespace Register

/-- The lane of a cell: constant along the path of a south-east glider. -/
def lane (p : ℤ × ℤ) : ℤ := p.2 - p.1

namespace Table

variable (Tb : Table)

lemma lane_gl {L σ : ℤ} {t : ℕ} {p : ℤ × ℤ} (hp : p ∈ Tb.gl L σ t) :
    L - 2 ≤ lane p ∧ lane p ≤ L + 1 := by
  obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
  have := Tb.glider_lanes (t % 4) (Nat.mod_lt _ (by norm_num)) r hr
  simp only [lane, gpos, Prod.fst_add, Prod.snd_add] at this ⊢
  omega

/-- The run is defined and the constellation stays at positions `≥ b`. -/
def RunGe (b : ℤ) : Tb.Shape → ℤ → List ℤ → Prop
  | _, n, [] => b ≤ n
  | s, n, L :: Ls => b ≤ n ∧ ∃ s' k, Tb.react s L = some (s', k) ∧ RunGe b s' (n + k) Ls

lemma RunGe.le {b : ℤ} : ∀ {s : Tb.Shape} {n : ℤ} {Ls : List ℤ}, Tb.RunGe b s n Ls → b ≤ n
  | _, _, [], h => h
  | _, _, _ :: _, h => h.1

lemma RunGe.final {b : ℤ} : ∀ {s : Tb.Shape} {n : ℤ} {Ls : List ℤ}, Tb.RunGe b s n Ls →
    ∃ s' n', Tb.run s n Ls = some (s', n') ∧ b ≤ n'
  | s, n, [], h => ⟨s, n, rfl, h⟩
  | s, n, L :: Ls, ⟨_, s', k, hr, h⟩ => by
    obtain ⟨s'', n'', h₁, h₂⟩ := RunGe.final h
    exact ⟨s'', n'', by simp [run, hr, h₁], h₂⟩

lemma RunGe.defined {b : ℤ} : ∀ (gs : List (ℤ × ℤ)) {s : Tb.Shape} {n : ℤ},
    Tb.RunGe b s n (gs.map Prod.fst) → Tb.Defined s n gs
  | [], _, _, _ => trivial
  | (_, _) :: gs, _, _, ⟨_, s', k, hr, h⟩ => ⟨s', k, hr, RunGe.defined gs h⟩

lemma RunGe.append {b : ℤ} : ∀ {s : Tb.Shape} {n : ℤ} {xs ys : List ℤ} {s' : Tb.Shape} {n' : ℤ},
    Tb.RunGe b s n xs → Tb.run s n xs = some (s', n') → Tb.RunGe b s' n' ys →
    Tb.RunGe b s n (xs ++ ys)
  | _, _, [], _, _, _, _, h, h' => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact h'
  | _, _, x :: xs, _, _, _, ⟨hb, s₁, k, hr, h₁⟩, h, h' => by
    simp only [run, hr] at h
    exact ⟨hb, s₁, k, hr, RunGe.append h₁ h h'⟩

/-- The abstract register is translation invariant. -/
lemma run_shift : ∀ (s : Tb.Shape) (n c : ℤ) (Ls : List ℤ),
    Tb.run s (n + c) Ls = (Tb.run s n Ls).map fun p => (p.1, p.2 + c)
  | _, _, _, [] => rfl
  | s, n, c, L :: Ls => by
    simp only [run]
    rcases Tb.react s L with _ | ⟨s', k⟩
    · rfl
    · simp only
      rw [show n + c + k = (n + k) + c by ring]
      exact run_shift s' (n + k) c Ls

lemma runGe_shift (b : ℤ) : ∀ (s : Tb.Shape) (n c : ℤ) (Ls : List ℤ),
    Tb.RunGe b s n Ls → Tb.RunGe (b + c) s (n + c) Ls
  | _, _, _, [], h => by simp only [RunGe] at h ⊢; omega
  | s, n, c, L :: Ls, ⟨hb, s', k, hr, h⟩ => by
    refine ⟨by omega, s', k, hr, ?_⟩
    rw [show n + c + k = (n + k) + c by ring]
    exact runGe_shift b s' (n + k) c Ls h

lemma runGe_mono {b b' : ℤ} (hb : b' ≤ b) : ∀ {s : Tb.Shape} {n : ℤ} {Ls : List ℤ},
    Tb.RunGe b s n Ls → Tb.RunGe b' s n Ls
  | _, _, [], h => le_trans hb h
  | _, _, _ :: _, ⟨h₀, s', k, hr, h⟩ => ⟨le_trans hb h₀, s', k, hr, runGe_mono hb h⟩

lemma lane_con {s : Tb.Shape} {n : ℤ} {p : ℤ × ℤ} (hp : p ∈ Tb.con s n) :
    Tb.llo ≤ lane p ∧ lane p ≤ Tb.lhi := by
  obtain ⟨r, hr, rfl⟩ := mem_tr.mp hp
  have := Tb.cells_lanes s r hr
  simp only [lane, bpos, Prod.fst_add, Prod.snd_add] at this ⊢
  omega

/-- **Where the train is.** Every cell is a glider in flight, or belongs to
    a constellation or reaction at a position `≥ b`: then it is downstream
    of `lo + 6b` and on a lane in `[llo, lhi]`. -/
theorem cfgAt_sub (b : ℤ) (hlo : Tb.lo ≤ 2 * Tb.start + Tb.Lmax + Tb.gW + 6) :
    ∀ (gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ), Tb.RunGe b s n (gs.map Prod.fst) →
      ∀ (T : ℕ), ∀ p ∈ Tb.cfgAt s n gs T, (∃ x ∈ gs, p ∈ Tb.gl x.1 x.2 T) ∨
        (Tb.lo + 6 * b ≤ dg p ∧ Tb.llo ≤ lane p ∧ lane p ≤ Tb.lhi)
  | [], s, n, h, T, p, hp => by
    right
    simp only [cfgAt] at hp
    have := Tb.dg_con hp
    have := Tb.lane_con hp
    simp only [List.map_nil, RunGe] at h
    refine ⟨by omega, this⟩
  | (L, σ) :: rest, s, n, ⟨hb, s', k, hr, h⟩, T, p, hp => by
    by_cases h₁ : T < Tb.arrive n σ
    · rw [cfgAt_pre Tb h₁] at hp
      rcases hp with hp | hp
      · right; have := Tb.dg_con hp; exact ⟨by omega, Tb.lane_con hp⟩
      · left; exact (Tb.mem_flight).mp hp
    by_cases h₂ : T < Tb.arrive n σ + 4 * Tb.q
    · rw [cfgAt_mid Tb (not_lt.mp h₁) h₂] at hp
      rcases hp with hp | hp
      · right
        rw [Finset.mem_coe, rx_iter] at hp
        obtain ⟨r, hr', rfl⟩ := mem_tr.mp hp
        have := Tb.cert_in s L s' k hr _ (by omega) r hr'
        have := Tb.cert_lanes s L s' k hr _ (by omega) r hr'
        simp only [dg, lane, bpos, Prod.fst_add, Prod.snd_add] at *
        omega
      · left
        obtain ⟨x, hx, hpx⟩ := (Tb.mem_flight).mp hp
        exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩
    · rw [cfgAt_post Tb hr (not_lt.mp h₂)] at hp
      rcases cfgAt_sub b hlo rest s' (n + k) h T p hp with ⟨x, hx, hpx⟩ | h'
      exacts [Or.inl ⟨x, List.mem_cons_of_mem _ hx, hpx⟩, Or.inr h']

/-- **The train runs from any time**, given its conditions at time 0. -/
theorem cfgAt_shift {gs : List (ℤ × ℤ)} {s : Tb.Shape} {n : ℤ} (hs : Tb.Spaced gs)
    (hd : Tb.Defined s n gs) (hh : ∀ x ∈ gs, x.2 ≤ 3 * n + Tb.start) (T τ : ℕ) :
    stepSet^[τ] (Tb.cfgAt s n gs T) = Tb.cfgAt s n gs (T + τ) := by
  have h := Tb.train_run gs s n 0 hs hd (dvd_zero 4) (by simpa using hh)
  rw [← zero_add T, ← h T, ← Function.iterate_add_apply, h]
  congr 1; ring

lemma RunGe.split {b : ℤ} : ∀ {s : Tb.Shape} {n : ℤ} {xs ys : List ℤ},
    Tb.RunGe b s n (xs ++ ys) → ∃ s' n', Tb.run s n xs = some (s', n') ∧ Tb.RunGe b s' n' ys
  | s, n, [], ys, h => ⟨s, n, rfl, h⟩
  | s, n, x :: xs, ys, ⟨_, s₁, k, hr, h⟩ => by
    obtain ⟨s', n', h₁, h₂⟩ := RunGe.split h
    exact ⟨s', n', by simp [Table.run, hr, h₁], h₂⟩

/-- **Many gliders added to a train**, none of which has reached the constellation yet. -/
theorem cfgAt_append_list (b : ℤ) : ∀ (ys gs : List (ℤ × ℤ)) (s : Tb.Shape) (n : ℤ) (T : ℕ),
    Tb.RunGe b s n ((gs ++ ys).map Prod.fst) →
    (∀ y ∈ ys, y.2 + (T / 4 : ℕ) < 3 * b + Tb.start) →
    Tb.cfgAt s n (gs ++ ys) T = Tb.cfgAt s n gs T ∪ Tb.flight ys T
  | [], gs, s, n, T, _, _ => by simp [flight]
  | (L, σ) :: ys, gs, s, n, T, h, hy => by
    have e : gs ++ (L, σ) :: ys = (gs ++ [(L, σ)]) ++ ys := by simp
    rw [e] at h ⊢
    rw [cfgAt_append_list b ys (gs ++ [(L, σ)]) s n T h
      (fun y hy' => hy y (List.mem_cons_of_mem _ hy'))]
    rw [List.map_append, List.map_append, List.append_assoc] at h
    obtain ⟨s', n', hr, hge⟩ := RunGe.split Tb h
    have hb := RunGe.le Tb hge
    have hσ := hy (L, σ) List.mem_cons_self
    rw [Tb.cfgAt_append gs s n s' n' L σ T hr (by simp only at hσ; omega), flight,
      Set.union_assoc]

/-- A glider placed at stage `σ` at time `t` (a multiple of 4). -/
lemma gl_at {L σ : ℤ} {t : ℕ} (ht : 4 ∣ t) :
    Tb.gl L (σ - (t / 4 : ℕ)) t = tr Tb.glider (gpos L σ) := by
  simp only [gl, Nat.mod_eq_zero_of_dvd ht, Function.iterate_zero_apply, sub_add_cancel]

end Table

end Register
