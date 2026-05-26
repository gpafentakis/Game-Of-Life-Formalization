import GameOfLifeFormalization.Basic
import GameOfLifeFormalization.Topology
import Mathlib
def LWSSOnly : GameState := {
  (1, 2), (1, 3), (1, 4), (1, 5),
  (2, 1), (2, 5),
  (3, 5),
  (4, 1), (4, 4)
}
set_option maxRecDepth 10000 in
theorem lwss_propagates (g : GameState) (h : g = LWSSOnly) (n : ℕ) :
    (step^[4*(n+1)] g) = g.image (fun (i, j) => (i, j + 2 * ((n : ℤ) + 1))) := by
  have h_zero_case:  (step ( step ( step (step LWSSOnly ))) ) =
  LWSSOnly.image (fun (i, j) => (i, j + 2)) := by
    decide
  induction n with
  | zero =>
    simp [h,h_zero_case]
  | succ n ih =>
    have h_exp : 4 * (n + 1 + 1) =  4*(n+1) + 4 := by ring
    rw [h_exp,add_comm, Function.iterate_add_apply,ih,h,LWSSOnly]
    simp
    set d : ℤ × ℤ := (0, 2 * ((n : ℤ) + 1))
    have hset : ({(1, 2 + d.2), (1, 3 + d.2), (1, 4 + d.2), (1, 5 + d.2),
                  (2, 1 + d.2), (2, 5 + d.2), (3, 5 + d.2), (4, 1 + d.2),
                  (4, 4 + d.2)} : GameState) =
                LWSSOnly.image (fun x : ℤ × ℤ => x + d) := by
                  ext ⟨x, y⟩
                  simp [LWSSOnly, d]
    rw [hset]
    have hstep : step (step (step (step (Finset.image (fun x => x + d) LWSSOnly)))) =
                (step (step (step (step LWSSOnly)))).image (fun x => x + d) := by
      iterate 4 rw [step_translate]
    simp only [hstep]
    rw [h_zero_case]
    simp [d,LWSSOnly]
    ring_nf
lemma lwss_min_j_grows (s : GameState) (hs : s = LWSSOnly) (n : ℕ) :
    ∀ p ∈ step^[4*n] s, p.2 ≥ (LWSSOnly.inf' (by decide) Prod.snd) + 2*n := by
  intro p hp
  cases n with
   | zero =>
    rw [hs] at hp
    have := Finset.inf'_le (f := Prod.snd) hp
    simpa using this
   | succ n =>
    have := lwss_propagates s hs n
    rw [this] at hp
    simp only [Finset.mem_image] at hp
    obtain ⟨⟨i, j⟩, hmem, rfl⟩ := hp
    simp only
    have hj : (LWSSOnly.inf' (by decide) Prod.snd) ≤ j := by
      have := Finset.inf'_le (f := Prod.snd) hmem
      norm_num [this]
      aesop
    push_cast
    linarith
lemma lwss_nonempty (s : GameState) (hs : s = LWSSOnly) (n : ℕ) :
    (step^[n] s).Nonempty := by
  have h4 : (step^[4 * (n / 4 + 1)] s).Nonempty := by
    rw [lwss_propagates s hs,hs,LWSSOnly]
    aesop
  have hge : n ≤ 4 * (n / 4 + 1) := by omega
  by_contra hempty
  simp only [Finset.not_nonempty_iff_eq_empty] at hempty
  have := dead_stays_dead (step^[n] s) (4 * (n / 4 + 1) - n) hempty
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge] at this
  grind


-- ============================================================
-- The LWSS outruns any periodic structure it has passed
-- ============================================================
lemma lwss_leaves_structure_behind (s t : GameState)
    (hs : s = LWSSOnly)
    (ht_alive : ∀ n, (step^[n] t).Nonempty)
    (hpast : passedThrough s t)
    (ksig krest : ℕ) :
    distanceBetween (step^[ksig] s) (step^[krest] t) > 2 := by
  obtain ⟨b, hbox, habove⟩ := hpast
  set minJ := LWSSOnly.inf' (by decide) Prod.snd with hminJ_def
  have hminJ_gt : minJ > b.yMax + 5 := by
    rw [hminJ_def, gt_iff_lt, Finset.lt_inf'_iff]
    intro p hp
    have hps : p ∈ s := by rw [hs]; exact hp
    exact habove p hps
  have hnonempty_s : (step^[ksig] s).Nonempty := lwss_nonempty s hs ksig
  have hnonempty_t : (step^[krest] t).Nonempty := ht_alive krest
  obtain ⟨p, hp, q, hq, hmin⟩ :=
    distanceBetween_eq_pair _ _ hnonempty_s hnonempty_t
  rw [hmin]
  -- q is in t's box — at step krest
  have hqj : q.2 ≤ b.yMax := by
    have hc := hbox krest q hq
    simp only [BoundingBox.contains, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  -- pull p back along the SIGNAL step count ksig
  have hle : 4 * (ksig / 4) ≤ ksig := Nat.mul_div_le ksig 4
  obtain ⟨p', hp', hdpp'⟩ : ∃ p' ∈ step^[4*(ksig/4)] s,
      chebyshevDist p p' ≤ ksig - 4*(ksig/4) := by
    have hpin : p ∈ step^[4*(ksig/4) + (ksig - 4*(ksig/4))] s := by
      rwa [Nat.add_sub_cancel' hle]
    exact step_iterate_contained s (4*(ksig/4)) (ksig - 4*(ksig/4)) p hpin
  have hp'j : p'.2 ≥ minJ + 2 * (ksig / 4 : ℕ) := by
    have hgrow := lwss_min_j_grows s hs (ksig/4) p' hp'
    rw [hminJ_def]; exact hgrow
  have hrem_le : ksig - 4 * (ksig / 4) ≤ 3 := by omega
  have hle3 : chebyshevDist p p' ≤ 3 :=
    _root_.le_trans hdpp' (by exact hrem_le)
  have hpj : p.2 ≥ p'.2 - 3 := by
    have hcheb : (p'.2 - p.2).toNat ≤ chebyshevDist p p' := by
      unfold chebyshevDist; simp only [Nat.max_def]; split_ifs <;> grind
    omega
  have hcheb_j : chebyshevDist p q ≥ (p.2 - q.2).toNat := by
    unfold chebyshevDist; simp only [Nat.max_def]; split_ifs <;> grind
  have hpq_j : p.2 > q.2 + 2 := by
    have h2n : (0 : ℤ) ≤ 2 * (ksig / 4 : ℕ) := by positivity
    omega
  have htn : (p.2 - q.2).toNat ≥ 3 := by omega
  omega

theorem passedThrough_splits (s t : GameState) (n : ℕ)
    (hs : s = LWSSOnly)
    (ht_alive : ∀ n, (step^[n] t).Nonempty)
    (hpast : passedThrough s t) :
    step^[n] (s ∪ t) = step^[n] s ∪ step^[n] t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih]
    apply step_splits_when_separated
    exact lwss_leaves_structure_behind s t hs ht_alive hpast n n
def P : ℤ := 10

/-- A stream of `N` LWSSes traveling in +j on lane `lane` (the i-coord).
    `start` is the j-position of the first (oldest) ship; ship `m` sits
    `P*m` further along. -/
def streamPattern (lane start : ℤ) (N : ℕ) : GameState :=
  (Finset.range N).biUnion (fun m =>
    LWSSOnly.image (· + (lane, start + P * (m : ℤ))))

/-- A single ship of the stream, by index. -/
def shipAt (lane start : ℤ) (m : ℕ) : GameState :=
  LWSSOnly.image (· + (lane, start + P * (m : ℤ)))

lemma streamPattern_eq_biUnion (lane start : ℤ) (N : ℕ) :
    streamPattern lane start N
      = (Finset.range N).biUnion (fun m => shipAt lane start m) := rfl

lemma shipAt_succ (lane start : ℤ) (m : ℕ) :
    shipAt lane start (m+1) = (shipAt lane start m).image (· + (0, P)) := by
  unfold shipAt
  rw [Finset.image_image]
  apply Finset.image_congr
  intro (a,b) hx
  simp [P]
  ring_nf

lemma consecutive_ships_separated (lane start : ℤ) (m : ℕ) :
    distanceBetween (shipAt lane start m) (shipAt lane start (m+1)) > 2 := by
  have h1 : shipAt lane start m
      = LWSSOnly.image (· + (lane, start + P * (m:ℤ))) := rfl
  have h2 : shipAt lane start (m+1)
      = (LWSSOnly.image (· + (0, P))).image (· + (lane, start + P * (m:ℤ))) := by
    unfold shipAt
    rw [Finset.image_image]
    apply Finset.image_congr
    intro (a,b) _
    simp only [Function.comp]
    push_cast [P]
    norm_num
    ring_nf
  rw [h1, h2]
  -- now: distanceBetween (A.image (·+d)) (B.image (·+d)) with
  --   A = LWSSOnly, B = LWSSOnly.image (·+(0,P)), d = (lane, start+P*m)
  rw [show LWSSOnly.image (· + (lane, start + P*(m:ℤ)))
        = LWSSOnly.image (· + (lane, start + P*(m:ℤ))) from rfl]
  rw [distanceBetween_translate LWSSOnly (LWSSOnly.image (· + (0, P)))
        (lane, start + P * (m:ℤ))]
  -- goal is now fully concrete
  decide
-- ============================================================
-- SIGNAL LAYER: lanes carrying LWSS-stream signals
-- ============================================================

/-- A lane/wire: signals travel in the +j direction at perpendicular
    coordinate `perp` (the i-coordinate of the lane). -/
structure Lane where
  perp : ℤ

/-- The canonical signal on lane `L`: `N` ships, the oldest at j-position
    `start`, successive ships `P` apart, sampled in phase `i` of the
    LWSS's 4-generation cycle. -/
def Lane.signal (L : Lane) (i : ℕ) (start : ℕ) (N : ℕ) : GameState :=
  step^[i] (streamPattern L.perp start N)

/-- Lane `L` CARRIES the specific signal `(i, start, N)` in state `s`:
    every cell of that signal is present in `s`. Local — says nothing
    about cells off the lane, so gates and other lanes coexist. -/
def Lane.carries (L : Lane) (s : GameState) (i : ℕ) (start : ℕ) (N : ℕ) : Prop :=
  ∃ rest : GameState,
    s = L.signal i start N ∪ rest ∧
    1 ≤ N ∧
    (∀ k, (step^[k] rest).Nonempty) ∧
    (∀ m < N, passedThrough (shipAt L.perp start m) rest)

/-- Lane `L` is HIGH in `s`: it carries some signal, in some phase. -/
def Lane.high (L : Lane) (s : GameState) : Prop :=
  ∃ i start N, i < 4 ∧ 1 ≤ N ∧ L.carries s i start N

/-- Lane `L` is LOW in `s`: it carries no signal at all. -/
def Lane.low (L : Lane) (s : GameState) : Prop :=
  ¬ L.high s
-- ============================================================
-- Foundation: an LWSS and a far-enough j-shifted copy are separated
-- ============================================================

/-- Every cell of LWSSOnly has j-coordinate in [1,5]. One cheap `decide`. -/
lemma LWSSOnly_jbounds : ∀ p ∈ LWSSOnly, 1 ≤ p.2 ∧ p.2 ≤ 5 := by decide

/-- LWSSOnly is nonempty. -/
lemma LWSSOnly_nonempty : LWSSOnly.Nonempty := by decide

/-- A single LWSS and a j-shifted copy of it are separated by
    distanceBetween > 2, provided the shift `c` satisfies `|c| ≥ 7`.
    (LWSS spans 5 cells in j; need a gap > 2, so 5 + 2 = 7.) -/
lemma lwss_jshift_separated (c : ℤ) (hc : 7 ≤ |c|) :
    distanceBetween LWSSOnly (LWSSOnly.image (· + (0, c))) > 2 := by
  unfold distanceBetween
  have hne_l : LWSSOnly.Nonempty := LWSSOnly_nonempty
  have hne_r : (LWSSOnly.image (· + (0, c))).Nonempty :=
    hne_l.image _
  simp only [hne_l, hne_r, dite_true]
  rw [gt_iff_lt, Finset.lt_inf'_iff]
  intro p hp
  rw [Finset.lt_inf'_iff]
  intro q hq
  -- p ∈ LWSSOnly, q = b + (0,c) for some b ∈ LWSSOnly
  simp only [Finset.mem_image] at hq
  obtain ⟨b, hb, rfl⟩ := hq
  -- j-bounds on p and b
  obtain ⟨hp1, hp5⟩ := LWSSOnly_jbounds p hp
  obtain ⟨hb1, hb5⟩ := LWSSOnly_jbounds b hb
  -- rewrite the awkward projection everywhere up front
  have hjcomp : (b + (0, c)).2 = b.2 + c := by simp [Prod.add_def]
  have hicomp : (b + (0, c)).1 = b.1 := by simp [Prod.add_def]
  unfold chebyshevDist
  rw [hjcomp, hicomp]
  -- now everything is in terms of p.2, b.2, c with explicit bounds
  have hj : 3 ≤ |p.2 - (b.2 + c)| := by
    rcases le_or_gt 0 c with hcpos | hcneg
    · have hc7 : 7 ≤ c := by rwa [abs_of_nonneg hcpos] at hc
      rw [abs_of_nonpos (by omega)]
      omega
    · have hc7 : c ≤ -7 := by rw [abs_of_neg hcneg] at hc; omega
      rw [abs_of_nonneg (by omega)]
      omega
  have hge : 3 ≤ (|p.2 - (b.2 + c)|).toNat := by omega
  have hmax : (|p.2 - (b.2 + c)|).toNat ≤
      (|p.1 - b.1|).toNat.max (|p.2 - (b.2 + c)|).toNat :=
    le_max_right _ _
  omega
lemma ships_separated (lane start : ℤ) (m m' : ℕ) (hmm : m ≠ m') :
    distanceBetween (shipAt lane start m) (shipAt lane start m') > 2 := by
  -- ship m' is ship m translated by (0, P*(m'-m)); both share the
  -- common translation (lane, start + P*m).
  have hm' : shipAt lane start m'
      = (LWSSOnly.image (· + (0, P * ((m':ℤ) - (m:ℤ))))).image
          (· + (lane, start + P * (m:ℤ))) := by
    unfold shipAt
    rw [Finset.image_image]
    apply Finset.image_congr
    rintro ⟨a, b⟩ _
    simp only [Function.comp, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · simp
    · push_cast; ring_nf
  have hm : shipAt lane start m
      = LWSSOnly.image (· + (lane, start + P * (m:ℤ))) := rfl
  rw [hm, hm',distanceBetween_translate LWSSOnly
        (LWSSOnly.image (· + (0, P * ((m':ℤ) - (m:ℤ)))))
        (lane, start + P * (m:ℤ))]
  apply lwss_jshift_separated
  have hne : (m':ℤ) - (m:ℤ) ≠ 0 := by
    intro h
    apply hmm
    omega
  have hP : P = 10 := rfl
  rw [hP, abs_mul]
  have h1 : |(10:ℤ)| = 10 := by norm_num
  have h2 : 1 ≤ |(m':ℤ) - (m:ℤ)| := by
    rcases lt_or_gt_of_ne hne with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
  rw [h1]
  nlinarith

lemma stream_separated_from_ship (lane start : ℤ) (N M : ℕ)
    (hM : N ≤ M) (hne : (streamPattern lane start N).Nonempty) :
    distanceBetween (streamPattern lane start N) (shipAt lane start M) > 2 := by
  induction N with
  | zero => simp [streamPattern] at hne
  | succ n ih =>
    have hsplit : streamPattern lane start (n+1)
        = streamPattern lane start n ∪ shipAt lane start n := by
      unfold streamPattern shipAt
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    rw [hsplit]
    have hsep_n : distanceBetween (shipAt lane start n)
                    (shipAt lane start M) > 2 :=
      ships_separated lane start n M (by omega)
    by_cases hn0 : (streamPattern lane start n).Nonempty
    · exact distanceBetween_union_left _ _ _
        (ih (by omega) hn0) hsep_n
    · simp only [Finset.not_nonempty_iff_eq_empty] at hn0
      rw [hn0, Finset.empty_union]
      exact hsep_n
lemma ship_separated_from_stream (lane start : ℤ) (N : ℕ)
    (hne : (streamPattern lane start N).Nonempty) :
    distanceBetween (streamPattern lane start N) (shipAt lane start N) > 2 :=
  stream_separated_from_ship lane start N N (_root_.le_refl N) hne
lemma stream_step_splits (lane start : ℤ) (N : ℕ) :
    step (streamPattern lane start N)
      = (Finset.range N).biUnion (fun m => step (shipAt lane start m)) := by
  induction N with
  | zero => simp [streamPattern, step]
  | succ n ih =>
    have hsplit : streamPattern lane start (n+1)
        = streamPattern lane start n ∪ shipAt lane start n := by
      unfold streamPattern shipAt
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    rw [hsplit]
    by_cases hn0 : (streamPattern lane start n).Nonempty
    · -- step splits across the separated union
      rw [step_splits_when_separated _ _
            (ship_separated_from_stream lane start n hn0)]
      rw [ih,Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    · -- empty earlier stream forces n = 0
      have hn : n = 0 := by
        by_contra hn
        apply hn0
        -- ship 0 is nonempty and is part of streamPattern … n
        have h0lt : 0 < n := Nat.pos_of_ne_zero hn
        have hship0 : shipAt lane start 0 ⊆ streamPattern lane start n := by
          unfold streamPattern shipAt
          intro x hx
          rw [Finset.mem_biUnion]
          exact ⟨0, Finset.mem_range.mpr h0lt, hx⟩
        have hship0_ne : (shipAt lane start 0).Nonempty := by
          unfold shipAt
          exact (LWSSOnly_nonempty).image _
        exact hship0_ne.mono hship0
      simp [hn,streamPattern, Finset.biUnion_empty]
/-- Ship `m` is ship `0` translated by (0, P*m). -/
lemma shipAt_eq_translate (lane start : ℤ) (m : ℕ) :
    shipAt lane start m = (shipAt lane start 0).image (· + (0, P * (m:ℤ))) := by
  unfold shipAt
  rw [Finset.image_image]
  apply Finset.image_congr
  rintro ⟨a, b⟩ _
  simp only [Function.comp, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_
  · simp
  · push_cast; ring

/-- Each ship evolves by pure translation: step^[k] of ship m equals
    step^[k] of ship 0, shifted by (0, P*m). -/
lemma shipAt_iterate (lane start : ℤ) (m : ℕ) (k : ℕ) :
    step^[k] (shipAt lane start m)
      = (step^[k] (shipAt lane start 0)).image (· + (0, P * (m:ℤ))) := by
  rw [shipAt_eq_translate lane start m, iterate_step_translate]


set_option maxRecDepth 10000 in
lemma lwss_phase_jbounds :
    ∀ r < 4, ∀ p ∈ step^[r] LWSSOnly, 1 ≤ p.2 ∧ p.2 ≤ 7 := by
  decide

/-- step^[k] LWSSOnly lives in a j-window of width ≤ 7 around 2*(k/4):
    every cell has j-coordinate in [1 + 2*(k/4), 7 + 2*(k/4)]. -/
lemma lwss_extent_bound (k : ℕ) :
    ∀ p ∈ step^[k] LWSSOnly,
      1 + 2 * ((k / 4 : ℕ) : ℤ) ≤ p.2 ∧ p.2 ≤ 7 + 2 * ((k / 4 : ℕ) : ℤ) := by
  intro p hp
  -- decompose k = 4*(k/4) + (k%4)
  have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  -- step^[k] LWSSOnly = step^[k%4] (step^[4*(k/4)] LWSSOnly)
  have hsplit : step^[k] LWSSOnly
      = step^[k % 4] (step^[4 * (k / 4)] LWSSOnly) := by
    conv_lhs => rw [show k = k % 4 + 4 * (k / 4) from by omega]
    rw [Function.iterate_add_apply]
  -- step^[4*(k/4)] LWSSOnly = LWSSOnly shifted by (0, 2*(k/4))
  have hphase : step^[4 * (k / 4)] LWSSOnly
      = LWSSOnly.image (· + (0, 2 * ((k / 4 : ℕ) : ℤ))) := by
    -- lwss_propagates is stated for 4*(n+1); handle k/4 = 0 separately
    rcases Nat.eq_zero_or_pos (k / 4) with hq0 | hqpos
    · rw [hq0]
      have hfn : (fun x : ℤ × ℤ => x + (0, 2 * ((0:ℕ):ℤ))) = id := by
        funext x
        simp [Prod.ext_iff]
      simp only [Nat.mul_zero, Function.iterate_zero, id_eq, hfn, Finset.image_id]
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k / 4 ≠ 0)
      rw [hq]
      have := lwss_propagates LWSSOnly rfl q
      rw [this]
      apply Finset.image_congr
      rintro ⟨a, b⟩ _
      simp only [Prod.mk_add_mk]
      push_cast
      ring_nf
  rw [hsplit, hphase,iterate_step_translate] at hp
  simp only [Finset.mem_image] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  -- p' is in one of the 4 phases; bound its j by lwss_phase_jbounds
  have hr : k % 4 < 4 := Nat.mod_lt k (by omega)
  obtain ⟨hj1, hj7⟩ := lwss_phase_jbounds (k % 4) hr p' hp'
  -- (p' + (0, 2*(k/4))).2 = p'.2 + 2*(k/4)
  rw [Prod.mk_add_mk]
  omega

/-- A stepped ship is nonempty (the LWSS never dies). -/
lemma stepped_ship0_nonempty (lane start : ℤ) (k : ℕ) :
    (step^[k] (shipAt lane start 0)).Nonempty := by
  have hship0 : shipAt lane start 0 = LWSSOnly.image (· + (lane, start)) := by
    unfold shipAt
    apply Finset.image_congr
    rintro ⟨a, b⟩ _
    simp
  rw [hship0, iterate_step_translate]
  apply Finset.Nonempty.image
  exact (lwss_nonempty LWSSOnly rfl k)
lemma stepped_ship0_jbounds (lane start : ℤ) (k : ℕ) :
    ∀ p ∈ step^[k] (shipAt lane start 0),
      start + 1 + 2 * ((k / 4 : ℕ) : ℤ) ≤ p.2 ∧
      p.2 ≤ start + 7 + 2 * ((k / 4 : ℕ) : ℤ) := by
  intro p hp
  have hship0 : shipAt lane start 0 = LWSSOnly.image (· + (lane, start)) := by
    unfold shipAt
    apply Finset.image_congr
    rintro ⟨a, b⟩ _
    simp
  rw [hship0, iterate_step_translate] at hp
  simp only [Finset.mem_image] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨hlo, hhi⟩ := lwss_extent_bound k p' hp'
  rw [Prod.mk_add_mk]
  omega
/-- A stepped ship and a far-enough j-translate of it are separated.
    Both copies fit in a j-window of width 6 (stepped_ship0_jbounds);
    P = 10 gives shift ≥ 10, so gap ≥ 10 - 6 = 4 > 2. -/
lemma stepped_jshift_separated (lane start : ℤ) (k : ℕ) (c : ℤ) (hc : 10 ≤ |c|) :
    distanceBetween (step^[k] (shipAt lane start 0))
        ((step^[k] (shipAt lane start 0)).image (· + (0, c))) > 2 := by
  unfold distanceBetween
  have hne_l : (step^[k] (shipAt lane start 0)).Nonempty :=
    stepped_ship0_nonempty lane start k
  have hne_r : ((step^[k] (shipAt lane start 0)).image (· + (0, c))).Nonempty :=
    hne_l.image _
  simp only [hne_l, hne_r, dite_true]
  rw [gt_iff_lt, Finset.lt_inf'_iff]
  intro p hp
  rw [Finset.lt_inf'_iff]
  intro q hq
  simp only [Finset.mem_image] at hq
  obtain ⟨b, hb, rfl⟩ := hq
  obtain ⟨hp_lo, hp_hi⟩ := stepped_ship0_jbounds lane start k p hp
  obtain ⟨hb_lo, hb_hi⟩ := stepped_ship0_jbounds lane start k b hb
  unfold chebyshevDist
  simp only [Prod.snd_add, Prod.fst_add, add_zero]
  have hj : 3 ≤ |p.2 - (b.2 + c)| := by
    rcases le_or_gt 0 c with hcpos | hcneg
    · have hc10 : 10 ≤ c := by rwa [abs_of_nonneg hcpos] at hc
      rw [abs_of_nonpos (by omega)]
      omega
    · have hc10 : c ≤ -10 := by rw [abs_of_neg hcneg] at hc; omega
      rw [abs_of_nonneg (by omega)]
      omega
  have hge : 3 ≤ (|p.2 - (b.2 + c)|).toNat := by
    rw [Int.le_toNat (by positivity)]; exact_mod_cast hj
  have hmax : (|p.2 - (b.2 + c)|).toNat ≤
      (|p.1 - b.1|).toNat.max (|p.2 - (b.2 + c)|).toNat :=
    le_max_right _ _
  omega

lemma stepped_ships_separated (lane start : ℤ) (m m' : ℕ) (k : ℕ)
    (hmm : m ≠ m') :
    distanceBetween (step^[k] (shipAt lane start m))
                    (step^[k] (shipAt lane start m')) > 2 := by
  -- both stepped ships are translates of step^[k] (shipAt lane start 0)
  rw [shipAt_iterate lane start m k, shipAt_iterate lane start m' k]
  set C := step^[k] (shipAt lane start 0) with hC
  -- ship m' copy = (ship m'-m shifted C) translated by (0, P*m)
  have hm' : C.image (· + (0, P * (m':ℤ)))
      = (C.image (· + (0, P * ((m':ℤ) - (m:ℤ))))).image (· + (0, P * (m:ℤ))) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    rintro ⟨a, b⟩ _
    simp only [Function.comp, Prod.mk_add_mk]
    refine Prod.ext (by simp) ?_
    push_cast; ring
  rw [hm']
  -- factor out the common translation (0, P*m)
  rw [distanceBetween_translate C
        (C.image (· + (0, P * ((m':ℤ) - (m:ℤ))))) (0, P * (m:ℤ))]
  -- now: distanceBetween C (C.image (·+(0, P*(m'-m)))) > 2
  -- apply stepped_jshift_separated with shift c = P*(m'-m)
  rw [hC]
  apply stepped_jshift_separated
  -- need 10 ≤ |P * (m' - m)|
  have hne : (m':ℤ) - (m:ℤ) ≠ 0 := by
    intro h; apply hmm; omega
  have hP : P = 10 := rfl
  rw [hP, abs_mul]
  have h1 : |(10:ℤ)| = 10 := by norm_num
  have h2 : 1 ≤ |(m':ℤ) - (m:ℤ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  rw [h1]
  nlinarith

lemma stream_iterate_splits (lane start : ℤ) (N : ℕ) (k : ℕ) :
    step^[k] (streamPattern lane start N)
      = (Finset.range N).biUnion (fun m => step^[k] (shipAt lane start m)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
    step_biUnion_split N (fun m => step^[k] (shipAt lane start m))
          (fun i _ j _ hij => stepped_ships_separated lane start i j k hij)]
    -- fold step ∘ step^[k] into step^[k+1] under the biUnion binder
    simp only [← Function.iterate_succ_apply']

lemma shipAt_propagates (lane start : ℤ) (m : ℕ) (n : ℕ) :
    step^[4*(n+1)] (shipAt lane start m)
      = shipAt lane (start + 2*((n:ℤ)+1)) m := by
  -- shipAt lane start m = LWSSOnly.image (·+(lane, start + P*m))
  have hship : shipAt lane start m
      = LWSSOnly.image (· + (lane, start + P * (m:ℤ))) := rfl
  rw [hship, iterate_step_translate]
  -- step^[4*(n+1)] LWSSOnly = LWSSOnly.image (fun (i,j) => (i, j + 2*(n+1)))
  rw [lwss_propagates LWSSOnly rfl n]
  -- now compose the two translations and match shipAt at the new start
  unfold shipAt
  rw [Finset.image_image]
  apply Finset.image_congr
  rintro ⟨a, b⟩ _
  simp only [Function.comp, Prod.mk_add_mk]
  refine Prod.ext (by simp) ?_
  push_cast
  ring

theorem wire_propagates (lane start : ℤ) (N : ℕ) (n : ℕ) :
    step^[4*(n+1)] (streamPattern lane start N)
      = streamPattern lane (start + 2*(n+1)) N := by
  -- split into ships
  rw [stream_iterate_splits]
  -- each ship propagates
  have hships : (fun m => step^[4*(n+1)] (shipAt lane start m))
              = (fun m => shipAt lane (start + 2*((n:ℤ)+1)) m) := by
    funext m
    exact shipAt_propagates lane start m n
  rw [hships]
  -- reassemble: biUnion of ships = streamPattern
  rw [← streamPattern_eq_biUnion]


/-- lwss_min_j_grows for a translated LWSS. -/
lemma translated_lwss_min_j_grows (d : ℤ × ℤ) (n : ℕ) :
    ∀ p ∈ step^[4*n] (LWSSOnly.image (· + d)),
      p.2 ≥ (LWSSOnly.inf' (by decide) Prod.snd) + d.2 + 2*n := by
  intro p hp
  rw [iterate_step_translate] at hp
  simp only [Finset.mem_image] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  have := lwss_min_j_grows LWSSOnly rfl n p' hp'
  simp only [Prod.add_def]
  omega

/-- lwss_nonempty for a translated LWSS. -/
lemma translated_lwss_nonempty (d : ℤ × ℤ) (n : ℕ) :
    (step^[n] (LWSSOnly.image (· + d))).Nonempty := by
  rw [iterate_step_translate]
  exact (lwss_nonempty LWSSOnly rfl n).image _


/-- An N-ship stream outruns any bounded structure it has passed.
    Each ship must individually have passed `rest`. -/
-- A stream is nonempty whenever it has at least one ship. -/
lemma streamPattern_nonempty (lane start : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    (streamPattern lane start N).Nonempty := by
  rw [streamPattern_eq_biUnion]
  rw [Finset.biUnion_nonempty]
  refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  unfold shipAt
  exact LWSSOnly_nonempty.image _
/-- A stream stays nonempty under stepping (ships are immortal). -/
lemma stream_iterate_nonempty (lane start : ℤ) (N : ℕ) (k : ℕ) (hN : 1 ≤ N) :
    (step^[k] (streamPattern lane start N)).Nonempty := by
  rw [stream_iterate_splits]
  refine ⟨?_, ?_⟩
  · exact (stepped_ship0_nonempty lane start k).choose
  · rw [Finset.mem_biUnion]
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    exact (stepped_ship0_nonempty lane start k).choose_spec

lemma iterate_splits_of_persep (sig rst : GameState) (k : ℕ)
    (hsep : ∀ j ≤ k, distanceBetween (step^[j] sig) (step^[j] rst) > 2) :
    step^[k] (sig ∪ rst) = step^[k] sig ∪ step^[k] rst := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj => hsep j (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih']
    exact step_splits_when_separated _ _ (hsep k (by omega))
/-- Decoupled version: the LWSS stepped `ksig` times stays separated from
    `t` stepped `krest` times, for ANY pair of step counts. The two counts
    are independent because `t` is bounded by a fixed box at every step. -/

lemma translated_lwss_leaves_structure_behind
    (d : ℤ × ℤ) (t : GameState)
    (ht_alive : ∀ n, (step^[n] t).Nonempty)
    (hpast : passedThrough (LWSSOnly.image (· + d)) t)
    (ksig krest : ℕ) :
    distanceBetween (step^[ksig] (LWSSOnly.image (· + d)))
                    (step^[krest] t) > 2 := by
  obtain ⟨b, hbox, habove⟩ := hpast
  set minJ := LWSSOnly.inf' (by decide) Prod.snd with hminJ_def
  have hminJ_gt : minJ + d.2 > b.yMax + 5 := by
    have hkey : ∀ p ∈ LWSSOnly.image (· + d), p.2 > b.yMax + 5 := habove
    have hge : ∀ p ∈ LWSSOnly, (p + d).2 > b.yMax + 5 := by
      intro p hp
      exact hkey (p + d) (Finset.mem_image_of_mem _ hp)
    obtain ⟨pm, hpm, hpm_eq⟩ :=
      Finset.exists_mem_eq_inf' (by decide : LWSSOnly.Nonempty) Prod.snd
    have hpmd := hge pm hpm
    have hmeq : minJ = pm.2 := by rw [hminJ_def, hpm_eq]
    simp only [Prod.add_def] at hpmd
    omega
  have hnonempty_s : (step^[ksig] (LWSSOnly.image (· + d))).Nonempty :=
    translated_lwss_nonempty d ksig
  have hnonempty_t : (step^[krest] t).Nonempty := ht_alive krest
  obtain ⟨p, hp, q, hq, hmin⟩ :=
    distanceBetween_eq_pair _ _ hnonempty_s hnonempty_t
  rw [hmin]
  have hqj : q.2 ≤ b.yMax := by
    have hc := hbox krest q hq
    simp only [BoundingBox.contains, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hle : 4 * (ksig / 4) ≤ ksig := Nat.mul_div_le ksig 4
  obtain ⟨p', hp', hdpp'⟩ :
      ∃ p' ∈ step^[4*(ksig/4)] (LWSSOnly.image (· + d)),
        chebyshevDist p p' ≤ ksig - 4*(ksig/4) := by
    have hpin : p ∈ step^[4*(ksig/4) + (ksig - 4*(ksig/4))] (LWSSOnly.image (· + d)) := by
      rwa [Nat.add_sub_cancel' hle]
    exact step_iterate_contained (LWSSOnly.image (· + d))
            (4*(ksig/4)) (ksig - 4*(ksig/4)) p hpin
  have hp'j : p'.2 ≥ minJ + d.2 + 2 * (ksig / 4 : ℕ) := by
    have hgrow := translated_lwss_min_j_grows d (ksig/4) p' hp'
    rw [hminJ_def]; exact hgrow
  have hrem_le : ksig - 4 * (ksig / 4) ≤ 3 := by omega
  have hle3 : chebyshevDist p p' ≤ 3 :=
    _root_.le_trans hdpp' (by exact hrem_le)
  have hpj : p.2 ≥ p'.2 - 3 := by
    have hcheb : (p'.2 - p.2).toNat ≤ chebyshevDist p p' := by
      unfold chebyshevDist; simp only [Nat.max_def]; split_ifs <;> grind
    omega
  have hcheb_j : chebyshevDist p q ≥ (p.2 - q.2).toNat := by
    unfold chebyshevDist; simp only [Nat.max_def]; split_ifs <;> grind
  have hpq_j : p.2 > q.2 + 2 := by
    have h2n : (0 : ℤ) ≤ 2 * (ksig / 4 : ℕ) := by positivity
    omega
  have htn : (p.2 - q.2).toNat ≥ 3 := by omega
  omega
lemma ship_leaves_bounded_behind
    (lane start : ℤ) (m : ℕ) (rest : GameState)
    (hrest_alive : ∀ k, (step^[k] rest).Nonempty)
    (hpast : passedThrough (shipAt lane start m) rest)
    (ksig krest : ℕ) :
    distanceBetween (step^[ksig] (shipAt lane start m))
                    (step^[krest] rest) > 2 := by
  have hship : shipAt lane start m
      = LWSSOnly.image (· + (lane, start + P * (m:ℤ))) := rfl
  rw [hship] at hpast ⊢
  exact translated_lwss_leaves_structure_behind
          (lane, start + P * (m:ℤ)) rest hrest_alive hpast ksig krest
lemma stream_leaves_bounded_behind
    (lane start : ℤ) (N : ℕ) (rest : GameState)
    (hN : 1 ≤ N)
    (hrest_alive : ∀ k, (step^[k] rest).Nonempty)
    (hpast : ∀ m < N, passedThrough (shipAt lane start m) rest)
    (ksig krest : ℕ) :
    distanceBetween (step^[ksig] (streamPattern lane start N))
                    (step^[krest] rest) > 2 := by
  rw [stream_iterate_splits]
  rw [distanceBetween_symm]
  apply distanceBetween_biUnion_right (step^[krest] rest) N
          (fun m => step^[ksig] (shipAt lane start m))
  · intro m hm
    rw [distanceBetween_symm]
    exact ship_leaves_bounded_behind lane start m rest
            hrest_alive (hpast m hm) ksig krest
  · rw [← stream_iterate_splits]
    exact stream_iterate_nonempty lane start N ksig hN
lemma signal_leaves_bounded_behind (L : Lane)
    (i : ℕ) (start : ℕ) (N : ℕ) (rest : GameState) (hN : 1 ≤ N)
    (hrest_alive : ∀ k, (step^[k] rest).Nonempty)
    (hpast : ∀ m < N, passedThrough (shipAt L.perp start m) rest)
    (k : ℕ) :
    distanceBetween (step^[k] (L.signal i start N)) (step^[k] rest) > 2 := by
  unfold Lane.signal
  rw [← Function.iterate_add_apply]
  -- step^[k] (step^[i] stream) = step^[k+i] stream; rest still at step k
  exact stream_leaves_bounded_behind L.perp start N rest hN
          hrest_alive hpast (k + i) k
-- ============================================================
-- Lane.carries_iterate : a carried signal stays carried
-- ============================================================

/-- The advanced ship has still passed the stepped rest: the ship moved
    +2(n+1) further from the box. rest stays bounded by the same box. -/
lemma ship_passedThrough_iterate (lane start : ℤ) (m : ℕ)
    (rest : GameState) (n : ℕ)
    (h : passedThrough (shipAt lane start m) rest) :
    passedThrough (shipAt lane (start + 2*((n:ℤ)+1)) m)
                  (step^[4*(n+1)] rest) := by
  obtain ⟨b, hbox, habove⟩ := h
  refine ⟨b, ?_, ?_⟩
  · -- the same box still bounds every iterate of (step^[4(n+1)] rest)
    intro k' p hp
    rw [← Function.iterate_add_apply] at hp
    exact hbox (k' + 4*(n+1)) p hp
  · -- every cell of the advanced ship is > b.yMax + 5
    intro p hp
    unfold shipAt at hp
    simp only [Finset.mem_image] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    -- the corresponding cell of the ORIGINAL ship
    have hc_orig : c + (lane, start + P * (m:ℤ)) ∈ shipAt lane start m := by
      unfold shipAt
      exact Finset.mem_image_of_mem _ hc
    have horig := habove _ hc_orig
    simp only [Prod.add_def] at horig ⊢
    omega

theorem Lane.carries_iterate (L : Lane) (s : GameState)
    (i : ℕ) (start : ℕ) (N : ℕ) (n : ℕ)
    (hcarry : L.carries s i start N) :
    L.carries (step^[4*(n+1)] s) i (start + 2*((n)+1)) N := by
  obtain ⟨rest, hdecomp, hN, hrest_alive, hpast⟩ := hcarry
  refine ⟨step^[4*(n+1)] rest, ?_, hN, ?_, ?_⟩
  · -- step^[4(n+1)] s = (advanced signal) ∪ (stepped rest)
    rw [hdecomp]
    have hsplit : step^[4*(n+1)] (L.signal i start N ∪ rest)
        = step^[4*(n+1)] (L.signal i start N) ∪ step^[4*(n+1)] rest := by
      apply iterate_splits_of_persep
      intro j _
      exact signal_leaves_bounded_behind L i start N rest hN
              hrest_alive hpast j
    rw [hsplit]
    -- the signal part advances by wire_propagates
    have hsig : step^[4*(n+1)] (L.signal i start N)
              = L.signal i (start + 2*((n)+1)) N := by
      unfold Lane.signal
      rw [← Function.iterate_add_apply, Nat.add_comm,
          Function.iterate_add_apply, wire_propagates]
      simp
    rw [hsig]
  · -- step^[4(n+1)] rest is still immortal
    intro k
    rw [← Function.iterate_add_apply]
    exact hrest_alive (k + 4*(n+1))
  · -- every ship of the advanced signal has still passed the stepped rest
    intro m hm
    exact ship_passedThrough_iterate L.perp start m rest n (hpast m hm)

theorem Lane.high_iterate (L : Lane) (s : GameState) (n : ℕ)
    (h : L.high s) : L.high (step^[4*(n+1)] s) := by
  obtain ⟨i, start, N, hi, hN, hcarry⟩ := h
  refine ⟨i, start + 2*(n+1), N, hi, hN, ?_⟩
  exact Lane.carries_iterate L s i start N n hcarry
