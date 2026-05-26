import GameOfLifeFormalization.Basic
import GameOfLifeFormalization.Matrix
import Mathlib

lemma step_translate (s : GameState) (d : ℤ × ℤ) :
    step (s.image (· + d)) = (step s).image (· + d) := by
  apply toMatrix_injective
  set s' := s.image (fun x => x + d) with hs'
  rw [toMatrix_step s', toMatrix_translate]
  rw [matrixStep_translate]
  rw [toMatrix_translate, toMatrix_step]


def liveNeighborsBounded (s : GameState) (b : BoundingBox) (i j : ℤ) : ℕ :=
  (neighborOffsets.filter fun d =>
    let p := (i + d.1, j + d.2)
    (decide (p ∈ s)) && b.contains p).length

def boundedStep (s : GameState) (b : BoundingBox) : GameState :=
  let inside := s.filter (fun p => b.contains p)
  let candidates : Finset (ℤ × ℤ) :=
    inside.biUnion (fun (i, j) =>
      ((neighborOffsets.map (fun d => (i + d.1, j + d.2))).toFinset
        ∪ {(i, j)}).filter (fun p => b.contains p))
  candidates.filter (fun (i, j) =>
    let n := liveNeighborsBounded s b i j
    if (i, j) ∈ s then n == 2 || n == 3 else n == 3)

def chebyshevDist (p q : ℤ × ℤ) : ℕ :=
  (|p.1 - q.1|).toNat.max (|p.2 - q.2|).toNat


def distanceBetween (s t : GameState) : ℕ :=
  if hs : s.Nonempty then
    if ht : t.Nonempty then
      s.inf' hs (fun p => t.inf' ht (fun q => chebyshevDist p q))
    else 0
  else 0

lemma filter_length_union (l : List (ℤ × ℤ)) (p q : ℤ × ℤ → Bool)
    (hpq : ∀ x ∈ l, ¬(p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length =
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    have hpq_t : ∀ x ∈ t, ¬(p x = true ∧ q x = true) :=
      fun x hx => hpq x (List.mem_cons_of_mem _ hx)
    have hh := hpq h (List.mem_cons.mpr (Or.inl rfl))
    specialize ih hpq_t
    simp only [List.filter]
    by_cases hp : p h = true <;> by_cases hq : q h = true <;>
      simp_all <;> omega

lemma liveNeighbors_splits (s t : GameState) (p : ℤ × ℤ)
    (hdist : distanceBetween s t > 1) :
    liveNeighbors (s ∪ t) p.1 p.2 =
    liveNeighbors s p.1 p.2 + liveNeighbors t p.1 p.2 := by
  unfold liveNeighbors
  -- Rewrite ∈ s ∪ t as ∈ s ∨ ∈ t
  have hmem_union : ∀ d : ℤ × ℤ,
      decide ((p.1 + d.1, p.2 + d.2) ∈ s ∪ t) =
      (decide ((p.1 + d.1, p.2 + d.2) ∈ s) ||
       decide ((p.1 + d.1, p.2 + d.2) ∈ t)) := by
    intro d
    simp [Finset.mem_union, Bool.decide_or]
  -- No neighbor is in both s and t
  have hdisj_pts : ∀ d ∈ neighborOffsets,
      ¬ (decide ((p.1 + d.1, p.2 + d.2) ∈ s) = true ∧
         decide ((p.1 + d.1, p.2 + d.2) ∈ t) = true) := by
    intro d _ ⟨hs, ht⟩
    rw [decide_eq_true_eq] at hs ht
    -- They share a point, so distance ≤ 0 (same point) which is ≤ 1
    have hne_s : s.Nonempty := ⟨_, hs⟩
    have hbound : distanceBetween s t ≤ 0 := by
      unfold distanceBetween
      have hne_t : t.Nonempty := ⟨_, ht⟩
      simp only [hne_s, hne_t, dite_true]
      apply  _root_.le_trans (Finset.inf'_le _ hs)
      have : chebyshevDist (p.1 + d.1, p.2 + d.2) (p.1 + d.1, p.2 + d.2) = 0 := by
        unfold chebyshevDist
        simp
      have hle : Finset.inf' t hne_t (fun q => chebyshevDist (p.1 + d.1, p.2 + d.2) q) ≤ 0 := by
        calc Finset.inf' t hne_t (fun q => chebyshevDist (p.1 + d.1, p.2 + d.2) q)
            ≤ chebyshevDist (p.1 + d.1, p.2 + d.2) (p.1 + d.1, p.2 + d.2) := Finset.inf'_le _ ht
          _ = 0 := this
          _ ≤ 0 := _root_.le_refl 0
      linarith
    linarith
  simp_rw [hmem_union]
  exact filter_length_union neighborOffsets
    (fun d => decide ((p.1 + d.1, p.2 + d.2) ∈ s))
    (fun d => decide ((p.1 + d.1, p.2 + d.2) ∈ t))
    hdisj_pts

-- ===========================================================
-- step splits when states are separated
-- ============================================================

lemma separated_implies_disjoint (s t : GameState)
    (hdist : distanceBetween s t > 1) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro p hs ht
  have hne_s : s.Nonempty := ⟨_, hs⟩
  have hne_t : t.Nonempty := ⟨_, ht⟩
  have hbound : distanceBetween s t ≤ 0 := by
    unfold distanceBetween
    simp only [hne_s, hne_t, dite_true]
    apply _root_.le_trans (Finset.inf'_le _ hs)
    have : chebyshevDist p p = 0 := by
      unfold chebyshevDist; simp
    calc Finset.inf' t hne_t (fun q => chebyshevDist p q)
        ≤ chebyshevDist p p := Finset.inf'_le _ ht
      _ = 0 := this
  linarith


lemma liveNeighborsMatrix_splits (s t : GameState) (i j : ℤ)
    (hdist : distanceBetween s t > 2) :
    liveNeighborsMatrix (fun p => toMatrix s p || toMatrix t p) i j =
    liveNeighborsMatrix (toMatrix s) i j +
    liveNeighborsMatrix (toMatrix t) i j := by
  rw [← SameNeighborsMatrixAndFinset s ⟨i, j⟩,
      ← SameNeighborsMatrixAndFinset t ⟨i, j⟩]
  simp only
  have : liveNeighborsMatrix (fun p => toMatrix s p || toMatrix t p) i j =
         liveNeighbors (s ∪ t) i j := by
    have hunion : (fun p => toMatrix s p || toMatrix t p) = toMatrix (s ∪ t) := by
      funext p; simp [toMatrix_union]
    rw [hunion]
    exact (SameNeighborsMatrixAndFinset (s ∪ t) ⟨i, j⟩).symm
  rw [this]
  exact liveNeighbors_splits s t ⟨i, j⟩ (by linarith)

lemma chebyshevDist_comm (p q : ℤ × ℤ) : chebyshevDist p q = chebyshevDist q p := by
  unfold chebyshevDist
  simp [abs_sub_comm]

lemma distanceBetween_symm (s t : GameState) :
    distanceBetween s t = distanceBetween t s := by
  unfold distanceBetween
  split_ifs with hs ht ht
  · simp [Finset.inf'_comm hs ht,chebyshevDist]
    grind
  all_goals rfl
lemma mem_implies_liveNeighborsMatrix_other_zero (s t : GameState)
    (hdist : distanceBetween s t > 2) (i j : ℤ)
    (his : toMatrix s (i, j) = true) :
    liveNeighborsMatrix (toMatrix t) i j = 0 := by
  simp only [toMatrix, decide_eq_true_eq] at his
  unfold liveNeighborsMatrix
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro d hd
  simp only [toMatrix, decide_eq_true_eq]
  intro hdt
  have hne_s : s.Nonempty := ⟨_, his⟩
  have hne_t : t.Nonempty := ⟨_, hdt⟩
  have hbound : distanceBetween s t ≤ 1 := by
    unfold distanceBetween
    simp only [hne_s, hne_t, dite_true]
    exact _root_.le_trans (Finset.inf'_le _ his) <| _root_.le_trans (Finset.inf'_le _ hdt) <| by
      unfold chebyshevDist; fin_cases hd <;> simp_all
  linarith

lemma mem_s_implies_liveNeighborsMatrix_t_zero (s t : GameState)
    (hdist : distanceBetween s t > 2) (i j : ℤ)
    (his : toMatrix s (i, j) = true) :
    liveNeighborsMatrix (toMatrix t) i j = 0 :=
  mem_implies_liveNeighborsMatrix_other_zero s t hdist i j his

lemma mem_t_implies_liveNeighborsMatrix_s_zero (s t : GameState)
    (hdist : distanceBetween s t > 2) (i j : ℤ)
    (hit : toMatrix t (i, j) = true) :
    liveNeighborsMatrix (toMatrix s) i j = 0 :=
  mem_implies_liveNeighborsMatrix_other_zero t s (distanceBetween_symm s t ▸ hdist) i j hit
lemma neither_implies_liveNeighborsMatrix_one_zero (s t : GameState)
    (hdist : distanceBetween s t > 2) (i j : ℤ) :
    liveNeighborsMatrix (toMatrix s) i j = 0 ∨
    liveNeighborsMatrix (toMatrix t) i j = 0 := by
  by_contra h
  push Not at h
  obtain ⟨hns, hnt⟩ := h
  -- Get witnesses
  have ⟨ds, hds⟩ : ∃ d, d ∈ neighborOffsets.filter
    (fun d => toMatrix s (i + d.1, j + d.2)) := by
    unfold liveNeighborsMatrix at hns
    exact List.exists_mem_of_ne_nil _ (List.length_pos_iff_ne_nil.mp (by omega))
  have ⟨dt, hdt⟩ : ∃ d, d ∈ neighborOffsets.filter
    (fun d => toMatrix t (i + d.1, j + d.2)) := by
    unfold liveNeighborsMatrix at hnt
    exact List.exists_mem_of_ne_nil _ (List.length_pos_iff_ne_nil.mp (by omega))
  rw [List.mem_filter] at hds hdt
  obtain ⟨hds_off, hds_mem⟩ := hds
  obtain ⟨hdt_off, hdt_mem⟩ := hdt
  simp only [toMatrix, decide_eq_true_eq] at hds_mem hdt_mem
  have hne_s : s.Nonempty := ⟨_, hds_mem⟩
  have hne_t : t.Nonempty := ⟨_, hdt_mem⟩
  have hbound : distanceBetween s t ≤ 2 := by
    unfold distanceBetween
    simp only [hne_s, hne_t, dite_true]
    apply _root_.le_trans (Finset.inf'_le _ hds_mem)
    apply _root_.le_trans (Finset.inf'_le _ hdt_mem)
    unfold chebyshevDist; simp only
    have h1 := hds_off; have h2 := hdt_off
    fin_cases h1 <;> fin_cases h2 <;> simp_all
  linarith
lemma matrixStep_splits (s t : GameState) (hdist : distanceBetween s t > 2) (p : ℤ × ℤ) :
    matrixStep (fun q => toMatrix s q || toMatrix t q) p =
    (matrixStep (toMatrix s) p || matrixStep (toMatrix t) p) := by
  obtain ⟨i, j⟩ := p
  simp only [matrixStep]
  have hdisj : Disjoint s t := separated_implies_disjoint s t (by linarith)
  have hnotboth : ¬(toMatrix s (i, j) = true ∧ toMatrix t (i, j) = true) := by
    simp only [toMatrix, decide_eq_true_eq]
    exact fun ⟨hs, ht⟩ => Finset.disjoint_left.mp hdisj hs ht
  have hnn := liveNeighborsMatrix_splits s t i j hdist
  by_cases his : toMatrix s (i, j) = true
  · have hit : toMatrix t (i, j) = false := Bool.eq_false_iff.mpr (fun h => hnotboth ⟨his, h⟩)
    have hnt : liveNeighborsMatrix (toMatrix t) i j = 0 :=
      mem_s_implies_liveNeighborsMatrix_t_zero s t hdist i j his
    simp only [his, hit, Bool.or_false, ite_true]
    grind
  · by_cases hit : toMatrix t (i, j) = true
    · have his' : toMatrix s (i, j) = false := Bool.eq_false_iff.mpr (fun h => hnotboth ⟨h, hit⟩)
      have hns : liveNeighborsMatrix (toMatrix s) i j = 0 :=
        mem_t_implies_liveNeighborsMatrix_s_zero s t hdist i j hit
      simp only [his', hit, Bool.or_true, ite_true]
      grind
    · simp only [Bool.not_eq_true] at his hit
      simp only [his, hit, Bool.or_false]
      rcases neither_implies_liveNeighborsMatrix_one_zero s t hdist i j with h | h <;>
      grind
lemma step_splits_when_separated (s t : GameState)
    (hdist : distanceBetween s t > 2) :
    step (s ∪ t) = step s ∪ step t := by
  apply toMatrix_injective
  rw [toMatrix_step, toMatrix_union,
      toMatrix_union (step s) (step t),
      toMatrix_step s, toMatrix_step t]
  funext p
  exact matrixStep_splits s t hdist p
lemma step_is_a_subset_when_separated (s t : GameState)
    (hdist : distanceBetween s t > 2) :
    step s ⊆ step (s ∪ t) := by
  have h := step_splits_when_separated s t hdist
  simp [h]


def restrictToBox (s : GameState) (b : BoundingBox) : GameState :=
  s.filter (fun p => b.contains p)

lemma restrictToBox_eq_self (s : GameState) (b : BoundingBox)
    (hs : ∀ p ∈ s, b.contains p = true) :
    restrictToBox s b = s := by
  simp [restrictToBox]
  grind

theorem restrictToBox_subset_step_of_contained (s : GameState) (b : BoundingBox)
    (hs : ∀ p ∈ s, b.contains p = true) :
    step (restrictToBox s b) ⊆ step s := by
  rw [restrictToBox_eq_self s b hs]

lemma step_contained_in_neighborhood (s : GameState) (p : ℤ × ℤ)
    (hp : p ∈ step s) :
    ∃ q ∈ s, chebyshevDist p q ≤ 1 := by
  simp only [step, Finset.mem_filter] at hp
  obtain ⟨hcand, _⟩ := hp
  simp only [Finset.mem_biUnion] at hcand
  obtain ⟨⟨a, b⟩, hab, hpab⟩ := hcand
  simp only [Finset.mem_union, Finset.mem_singleton,
             List.mem_toFinset] at hpab
  cases hpab with
  | inl h =>
    exact ⟨(a, b), hab, by simp [chebyshevDist, h]⟩
  | inr h =>
    rw [List.mem_map] at h
    obtain ⟨d, hd, hpd⟩ := h
    refine ⟨(a, b), hab, ?_⟩
    rw [← hpd]
    unfold chebyshevDist
    fin_cases hd <;> simp_all
lemma chebyshevDist_triangle (p q r : ℤ × ℤ) :
    chebyshevDist p r ≤ chebyshevDist p q + chebyshevDist q r := by
  unfold chebyshevDist
  simp only [Nat.max_def]
  split_ifs <;> simp only [Int.toNat_le] at * <;> grind
  --apply abs_add_le (p.2-q.2) (q.2-r.2)

-- distanceBetween is bounded above by any specific pair
lemma distanceBetween_le_pair (s t : GameState)
    (hs : s.Nonempty) (ht : t.Nonempty)
    (p : ℤ × ℤ) (hp : p ∈ s) (q : ℤ × ℤ) (hq : q ∈ t) :
    distanceBetween s t ≤ chebyshevDist p q := by
  unfold distanceBetween
  simp only [hs, ht, dite_true]
  exact _root_.le_trans (Finset.inf'_le _ hp) (Finset.inf'_le _ hq)

lemma distanceBetween_eq_pair (s t : GameState)
    (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ p ∈ s, ∃ q ∈ t,
      distanceBetween s t = chebyshevDist p q := by
  unfold distanceBetween
  simp only [hs, ht, dite_true]
  -- Get p minimizing (fun p => t.inf' ht (chebyshevDist p)) over s
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image s
    (fun p => t.inf' ht (chebyshevDist p)) hs
  -- Get q minimizing (chebyshevDist p) over t
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image t
    (chebyshevDist p) ht
  refine ⟨p, hp, q, hq, ?_⟩
  apply _root_.le_antisymm
  · exact _root_.le_trans (Finset.inf'_le _ hp) (Finset.inf'_le _ hq)
  · apply Finset.le_inf'
    intro x hx
    have hpq_eq : chebyshevDist p q = t.inf' ht (chebyshevDist p) := by
      apply _root_.le_antisymm
      all_goals aesop -- chebyshevDist p q ≤ inf (since q minimizes)
    rw [hpq_eq]
    exact hpmin x hx

lemma distanceBetween_step_ge (s t : GameState)
    (hs' : (step s).Nonempty) (ht' : (step t).Nonempty) :
    distanceBetween s t ≤ distanceBetween (step s) (step t) + 2 := by
  -- s and t are nonempty because step s and step t are
  have hs : s.Nonempty := by
    obtain ⟨p, hp⟩ := hs'
    obtain ⟨q, hq, _⟩ := step_contained_in_neighborhood s p hp
    exact ⟨q, hq⟩
  have ht : t.Nonempty := by
    obtain ⟨p, hp⟩ := ht'
    obtain ⟨q, hq, _⟩ := step_contained_in_neighborhood t p hp
    exact ⟨q, hq⟩
  -- Extract minimizing pair from step s × step t
  obtain ⟨p', hp', q', hq', hmin⟩ :=
    distanceBetween_eq_pair (step s) (step t) hs' ht'
  -- Pull back to witnesses in s and t
  obtain ⟨p, hp, hdp⟩ := step_contained_in_neighborhood s p' hp'
  obtain ⟨q, hq, hdq⟩ := step_contained_in_neighborhood t q' hq'
  -- Triangle inequality chain
  have htri : chebyshevDist p q ≤ chebyshevDist p' q' + 2 := by
    have h1 : chebyshevDist p q ≤
              chebyshevDist p p' + chebyshevDist p' q :=
      chebyshevDist_triangle p p' q
    have h2 : chebyshevDist p' q ≤
              chebyshevDist p' q' + chebyshevDist q' q :=
      chebyshevDist_triangle p' q' q
    have hc1 : chebyshevDist p p' = chebyshevDist p' p :=
      chebyshevDist_comm p p'
    have hc2 : chebyshevDist q' q = chebyshevDist q q' :=
      chebyshevDist_comm q' q
    linarith
  calc distanceBetween s t
      ≤ chebyshevDist p q :=
        distanceBetween_le_pair s t hs ht p hp q hq
    _ ≤ chebyshevDist p' q' + 2 := htri
    _ = distanceBetween (step s) (step t) + 2 := by rw [hmin]

lemma distanceBetween_iterate_ge (s t : GameState) (n : ℕ)
    (hfar : distanceBetween s t > 2 + 2 * n)
    -- Extra: all iterates up to n+1 are nonempty
    (hs_iter : ∀ k ≤ n, (step^[k] s).Nonempty)
    (ht_iter : ∀ k ≤ n, (step^[k] t).Nonempty) :
    ∀ k ≤ n, distanceBetween (step^[k] s) (step^[k] t) > 2 := by
  suffices h : ∀ k ≤ n,
      distanceBetween (step^[k] s) (step^[k] t) + 2 * k > 2 + 2 * n by
    intro k hk; have := h k hk; omega
  intro k hk
  induction k with
  | zero => simpa
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have ih' := ih hk'
    have hsk1 : (step^[k+1] s).Nonempty := hs_iter (k+1) hk
    have htk1 : (step^[k+1] t).Nonempty := ht_iter (k+1) hk
    rw [Function.iterate_succ_apply'] at hsk1 htk1 ⊢
    have hge := distanceBetween_step_ge
      (step^[k] s) (step^[k] t) hsk1 htk1
    have hstep_dist := distanceBetween (step (step^[k] s)) (step (step^[k] t))
    have h1 : distanceBetween (step (step^[k] s)) (step (step^[k] t)) + 2
              + 2 * k > 2 + 2 * n := by
      calc distanceBetween (step (step^[k] s)) (step (step^[k] t)) + 2 + 2 * k
          ≥ distanceBetween (step^[k] s) (step^[k] t) + 2 * k := by
              have := hge; linarith
        _ > 2 + 2 * n := ih'
    have h2 : distanceBetween (step (step^[k] s)) (step (step^[k] t)) + 2
              + 2 * k
            = distanceBetween (step (step^[k] s)) (step (step^[k] t))
              + 2 * (k + 1) := by ring
    rw [Function.iterate_succ_apply' step k t] at *
    linarith
theorem iterate_splits (s t : GameState) (n : ℕ)
    (hfar : distanceBetween s t > 2 + 2 * n)
    (hs_iter : ∀ k ≤ n, (step^[k] s).Nonempty)
    (ht_iter : ∀ k ≤ n, (step^[k] t).Nonempty) :
    step^[n] (s ∪ t) = step^[n] s ∪ step^[n] t := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- discharge ih hypotheses
    have hfar_n : distanceBetween s t > 2 + 2 * n := by omega
    have hs_n : ∀ k ≤ n, (step^[k] s).Nonempty :=
      fun k hk => hs_iter k (Nat.le_succ_of_le hk)
    have ht_n : ∀ k ≤ n, (step^[k] t).Nonempty :=
      fun k hk => ht_iter k (Nat.le_succ_of_le hk)
    have ih' := ih hfar_n hs_n ht_n
    -- unfold one step
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply',ih']
    apply step_splits_when_separated
    exact distanceBetween_iterate_ge _ _ _ hfar_n hs_n ht_n _ (Nat.le_refl _)

theorem periodic_bounded (t : GameState) (hp : periodic_structure t) :
    ∃ B : ℤ, ∀ n : ℕ, ∀ p ∈ step^[n] t, p.2 ≤ B := by
  obtain ⟨k, hk_pos, hk_eq⟩ := hp
  -- Build the finite union of all iterates step^[0] t, ..., step^[k-1] t
  let allCells : Finset (ℤ × ℤ) :=
    (Finset.range k).biUnion (fun i => step^[i] t)
  -- B is the max j-coordinate over all those cells
  by_cases hempty : allCells.Nonempty
  · use allCells.sup' hempty Prod.snd
    intro n p hp_mem
    -- Reduce n to n % k
    have hmod : step^[n] t = step^[n % k] t := by
      conv_lhs => rw [← Nat.div_add_mod n k]
      rw [Function.iterate_add_apply, mul_comm]
      rw [← Function.iterate_add_apply]
      rw [show n / k * k + n % k = n % k + n / k * k by ring]
      simp [Function.iterate_add_apply,periodic_iterate t k hk_eq]
    rw [hmod] at hp_mem
    apply Finset.le_sup'
    simp only [allCells, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨n % k, Nat.mod_lt n (by omega), hp_mem⟩
  · use 0
    intro n p hp_mem
    simp only [allCells, Finset.biUnion_nonempty, Finset.mem_range] at hempty
    push Not at hempty
    have := hempty 0 (by omega)
    simp at this
    have : step^[n] t = ∅ := by
      have h0 : t = ∅ := by simpa
      exact dead_stays_dead t n h0
    simp [this] at hp_mem
lemma step_iterate_contained (s : GameState) (n m : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ step^[n + m] s) :
    ∃ q ∈ step^[n] s, chebyshevDist p q ≤ m := by
  induction m generalizing p with
  | zero =>
    exact ⟨p, by simpa using hp, by simp [chebyshevDist]⟩
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by ring,
        Function.iterate_succ_apply'] at hp
    obtain ⟨r, hr, hdr⟩ := step_contained_in_neighborhood _ p hp
    obtain ⟨q, hq, hdq⟩ := ih r hr
    refine ⟨q, hq, ?_⟩
    calc chebyshevDist p q
        ≤ chebyshevDist p r + chebyshevDist r q := chebyshevDist_triangle p r q
      _ ≤ 1 + m := by omega
      _ = m + 1 := by ring
def passedThrough (s t : GameState) : Prop :=
  ∃ b : BoundingBox,
    (∀ n : ℕ, ∀ p ∈ step^[n] t, b.contains p = true) ∧
    (∀ p ∈ s, p.2 > b.yMax + 5)
lemma periodic_bounded_box (t : GameState) (hp : periodic_structure t) :
    ∃ b : BoundingBox, ∀ n : ℕ, ∀ p ∈ step^[n] t, b.contains p = true := by
  obtain ⟨k, hk_pos, hk_eq⟩ := hp
  let allCells : Finset (ℤ × ℤ) :=
    (Finset.range k).biUnion (fun i => step^[i] t)
  by_cases hempty : allCells.Nonempty
  · refine ⟨⟨allCells.inf' hempty Prod.fst, allCells.sup' hempty Prod.fst,
            allCells.inf' hempty Prod.snd, allCells.sup' hempty Prod.snd⟩, ?_⟩
    intro n p hp_mem
    have hmod : step^[n] t = step^[n % k] t := by
      conv_lhs => rw [← Nat.div_add_mod n k]
      rw [Function.iterate_add_apply, mul_comm,← Function.iterate_add_apply]
      rw [show n / k * k + n % k = n % k + n / k * k by ring]
      rw [Function.iterate_add_apply]
      simp [periodic_iterate t k hk_eq]
    rw [hmod] at hp_mem
    have hmem_all : p ∈ allCells := by
      simp only [allCells, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨n % k, Nat.mod_lt n (by omega), hp_mem⟩
    simp only [BoundingBox.contains, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨Finset.inf'_le _ hmem_all, Finset.le_sup' _ hmem_all⟩,
            Finset.inf'_le _ hmem_all⟩, Finset.le_sup' _ hmem_all⟩
  · refine ⟨⟨0, 0, 0, 0⟩, ?_⟩
    intro n p hp_mem
    have h0 : t = ∅ := by
      by_contra hne
      apply hempty
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact ⟨q, by
        simp only [allCells, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨0, by omega, by simpa using hq⟩⟩
    rw [dead_stays_dead t n h0] at hp_mem
    simp at hp_mem

lemma chebyshevDist_translate (p q d : ℤ × ℤ) :
    chebyshevDist (p + d) (q + d) = chebyshevDist p q := by
  unfold chebyshevDist
  simp [Prod.add_def]

lemma distanceBetween_translate (s t : GameState) (d : ℤ × ℤ) :
    distanceBetween (s.image (· + d)) (t.image (· + d))
      = distanceBetween s t := by
  unfold distanceBetween
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · have hs' : (s.image (· + d)).Nonempty := hs.image _
      have ht' : (t.image (· + d)).Nonempty := ht.image _
      simp only [hs, ht, hs', ht', dite_true]
      apply _root_.le_antisymm
      · -- inf over images ≤ inf over originals
        apply Finset.le_inf'
        intro p hp
        apply Finset.le_inf'
        intro q hq
        -- p ∈ s, q ∈ t ⟹ p+d ∈ image, q+d ∈ image
        have hpd : p + d ∈ s.image (· + d) := Finset.mem_image_of_mem _ hp
        have hqd : q + d ∈ t.image (· + d) := Finset.mem_image_of_mem _ hq
        calc (s.image (· + d)).inf' hs' (fun p' => (t.image (· + d)).inf' ht'
                  (fun q' => chebyshevDist p' q'))
            ≤ (t.image (· + d)).inf' ht' (fun q' => chebyshevDist (p+d) q') :=
              Finset.inf'_le _ hpd
          _ ≤ chebyshevDist (p+d) (q+d) := Finset.inf'_le _ hqd
          _ = chebyshevDist p q := chebyshevDist_translate p q d
      · -- inf over originals ≤ inf over images
        apply Finset.le_inf'
        intro p hp
        apply Finset.le_inf'
        intro q hq
        -- p ∈ image ⟹ p = p₀ + d for some p₀ ∈ s
        simp only [Finset.mem_image] at hp hq
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        calc s.inf' hs (fun p' => t.inf' ht (fun q' => chebyshevDist p' q'))
            ≤ t.inf' ht (fun q' => chebyshevDist p₀ q') := Finset.inf'_le _ hp₀
          _ ≤ chebyshevDist p₀ q₀ := Finset.inf'_le _ hq₀
          _ = chebyshevDist (p₀ + d) (q₀ + d) := (chebyshevDist_translate p₀ q₀ d).symm
    · have ht' : ¬ (t.image (· + d)).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty] at ht ⊢
        rw [ht, Finset.image_empty]
      simp only [hs, ht, ht', dite_false]
      split <;> rfl
  · have hs' : ¬ (s.image (· + d)).Nonempty := by
      rwa [Finset.image_nonempty]
    simp only [hs, hs', dite_false]

lemma distanceBetween_union_left (s t u : GameState)
    (hs : distanceBetween s u > 2) (ht : distanceBetween t u > 2) :
    distanceBetween (s ∪ t) u > 2 := by
  -- handle empties: if u is empty, distanceBetween _ u = 0, contradicting hs
  by_cases hu : u.Nonempty
  · by_cases hst : (s ∪ t).Nonempty
    · -- extract the minimizing pair for (s ∪ t) and u
      obtain ⟨p, hp, q, hq, hpq⟩ :=
        distanceBetween_eq_pair (s ∪ t) u hst hu
      rw [hpq]
      -- p ∈ s ∪ t, so p ∈ s or p ∈ t
      rw [Finset.mem_union] at hp
      rcases hp with hps | hpt
      · -- p ∈ s: distanceBetween s u ≤ chebyshevDist p q
        have hsne : s.Nonempty := ⟨p, hps⟩
        have hle : distanceBetween s u ≤ chebyshevDist p q :=
          distanceBetween_le_pair s u hsne hu p hps q hq
        omega
      · -- p ∈ t
        have htne : t.Nonempty := ⟨p, hpt⟩
        have hle : distanceBetween t u ≤ chebyshevDist p q :=
          distanceBetween_le_pair t u htne hu p hpt q hq
        omega
    · -- s ∪ t empty ⟹ s empty ⟹ distanceBetween s u = 0, contradicts hs
      simp only [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hst
      obtain ⟨hse, _⟩ := hst
      rw [hse] at hs
      simp [distanceBetween] at hs
  · -- u empty ⟹ distanceBetween s u = 0, contradicts hs
    simp only [Finset.not_nonempty_iff_eq_empty] at hu
    rw [hu] at hs
    simp [distanceBetween] at hs
lemma iterate_step_translate (s : GameState) (d : ℤ × ℤ) (k : ℕ) :
    step^[k] (s.image (· + d)) = (step^[k] s).image (· + d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        step_translate]
-- If a family of GameStates indexed by `range N`
-- is pairwise separated, `step` distributes over their biUnion. -/
lemma distanceBetween_biUnion_right (g : GameState) (n : ℕ) (f : ℕ → GameState)
    (hsep : ∀ i < n, distanceBetween g (f i) > 2)
    (hne : ((Finset.range n).biUnion f).Nonempty) :
    distanceBetween g ((Finset.range n).biUnion f) > 2 := by
  induction n with
  | zero => simp at hne
  | succ m ihm =>
    have hrange : Finset.range (m+1) = insert m (Finset.range m) := by
      ext x; simp [Finset.mem_range, Finset.mem_insert]; omega
    rw [hrange, Finset.biUnion_insert]
    rw [distanceBetween_symm]   -- now: distanceBetween (f m ∪ rest) g > 2
    by_cases hm0 : ((Finset.range m).biUnion f).Nonempty
    · apply distanceBetween_union_left
      · simp [distanceBetween_symm, hsep m (by omega)]
      · simp [distanceBetween_symm, ihm (fun i hi => hsep i (by omega)) hm0]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hm0
      rw [hm0, Finset.union_empty, distanceBetween_symm]
      exact hsep m (by omega)

lemma step_biUnion_split (N : ℕ) (f : ℕ → GameState)
    (hsep : ∀ i < N, ∀ j < N, i ≠ j → distanceBetween (f i) (f j) > 2) :
    step ((Finset.range N).biUnion f)
      = (Finset.range N).biUnion (fun m => step (f m)) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.biUnion_empty, Finset.biUnion_empty,
        no_life_from_nothing ∅ rfl]
  | succ n ih =>
    have hrange : Finset.range (n+1) = insert n (Finset.range n) := by
      ext x; simp [Finset.mem_range, Finset.mem_insert]; omega
    rw [hrange, Finset.biUnion_insert, Finset.biUnion_insert]
    have hsep_n : ∀ i < n, distanceBetween (f n) (f i) > 2 :=
      fun i hi => hsep n (by omega) i (by omega) (by omega)
    have ih' := ih (fun i hi j hj hij => hsep i (by omega) j (by omega) hij)
    by_cases hn0 : ((Finset.range n).biUnion f).Nonempty
    · have hsep_union : distanceBetween (f n) ((Finset.range n).biUnion f) > 2 :=
        distanceBetween_biUnion_right (f n) n f hsep_n hn0
      rw [step_splits_when_separated _ _ hsep_union, ih']
    · simp only [Finset.not_nonempty_iff_eq_empty] at hn0
      have hpieces : ∀ i < n, f i = ∅ := by
        intro i hi
        rw [← Finset.subset_empty, ← hn0]
        intro x hx
        rw [Finset.mem_biUnion]
        exact ⟨i, Finset.mem_range.mpr hi, hx⟩
      rw [hn0, Finset.union_empty]
      have hrhs : (Finset.range n).biUnion (fun m => step (f m)) = ∅ := by
        rw [← Finset.subset_empty]
        intro x hx
        rw [Finset.mem_biUnion] at hx
        obtain ⟨i, hi, hxi⟩ := hx
        rw [hpieces i (Finset.mem_range.mp hi), no_life_from_nothing ∅ rfl] at hxi
        exact absurd hxi (Finset.notMem_empty x)
      rw [hrhs, Finset.union_empty]
