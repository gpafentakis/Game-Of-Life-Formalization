import GameOfLifeFormalization.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Life on infinite configurations

`stepSet` is B3/S23 on any set of cells, agreeing with `step` on finite sets (`stepSet_coe`). By
locality, a union of pieces pairwise more than 2 cells apart evolves piece by piece
(`stepSet_iUnion`), however many there are; for finite patterns, `step_iterate_union`.
-/

namespace LifeSet

open Classical in
/-- Live neighbours of `p` in a set of cells. -/
noncomputable def nbrs (S : Set (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  (neighborOffsets.filter fun d => decide ((p.1 + d.1, p.2 + d.2) ∈ S)).length

/-- One generation of Life on a set of cells. -/
def stepSet (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | (p ∈ S ∧ (nbrs S p = 2 ∨ nbrs S p = 3)) ∨ (p ∉ S ∧ nbrs S p = 3)}

/-- `q` lies in the 3×3 block around `p`. -/
def Near (p q : ℤ × ℤ) : Prop := p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1

/-- Two cells more than 2 apart in some coordinate. -/
def Far (p q : ℤ × ℤ) : Prop := p.1 + 2 < q.1 ∨ q.1 + 2 < p.1 ∨ p.2 + 2 < q.2 ∨ q.2 + 2 < p.2

/-- The rule only looks at the 3×3 block. -/
lemma mem_stepSet_congr {S S' : Set (ℤ × ℤ)} {p : ℤ × ℤ}
    (h : ∀ q, Near p q → (q ∈ S ↔ q ∈ S')) : p ∈ stepSet S ↔ p ∈ stepSet S' := by
  have hn : nbrs S p = nbrs S' p := by
    unfold nbrs
    congr 1
    refine List.filter_congr fun d hd => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ : -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by revert d; decide
    rw [decide_eq_decide]
    exact h _ ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
  have hp : p ∈ S ↔ p ∈ S' := h p ⟨by omega, by omega, by omega, by omega⟩
  simp only [stepSet, Set.mem_setOf_eq, hn, hp]

lemma stepSet_empty : stepSet ∅ = ∅ := by ext p; simp [stepSet, nbrs]

lemma liveNeighbors_pos {s : GameState} {i j : ℤ} (h : 0 < liveNeighbors s i j) :
    ∃ d ∈ neighborOffsets, (i + d.1, j + d.2) ∈ s := by
  unfold liveNeighbors at h
  obtain ⟨d, hd⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter] at hd
  exact ⟨d, hd.1, by simpa using hd.2⟩

lemma mem_step (s : GameState) (p : ℤ × ℤ) :
    p ∈ step s ↔ (p ∈ s ∧ (liveNeighbors s p.1 p.2 = 2 ∨ liveNeighbors s p.1 p.2 = 3)) ∨
      (p ∉ s ∧ liveNeighbors s p.1 p.2 = 3) := by
  obtain ⟨i, j⟩ := p
  have hcand : ((i, j) ∈ s ∨ liveNeighbors s i j = 3) →
      (i, j) ∈ s.biUnion (fun (a, b) =>
        {(a, b)} ∪ (neighborOffsets.map (fun q => (a + q.1, b + q.2))).toFinset) := by
    rintro (h | h)
    · exact Finset.mem_biUnion.mpr ⟨(i, j), h, by simp⟩
    · obtain ⟨d, hd, hs⟩ := liveNeighbors_pos (show 0 < liveNeighbors s i j by omega)
      refine Finset.mem_biUnion.mpr ⟨_, hs, ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
      right
      exact ⟨_, (by clear hs; revert d; decide : ∀ d ∈ neighborOffsets, (-d.1, -d.2) ∈ neighborOffsets) d hd, by simp⟩
  simp only [step, Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      exact Or.inl ⟨hs, h⟩
    · simp only [beq_iff_eq] at h
      exact Or.inr ⟨hs, h⟩
  · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
    · refine ⟨hcand (Or.inl hs), ?_⟩
      simp only [hs, if_true, Bool.or_eq_true, beq_iff_eq]
      exact h
    · refine ⟨hcand (Or.inr h), ?_⟩
      simp only [hs, if_false, beq_iff_eq]
      exact h

lemma nbrs_coe (s : GameState) (p : ℤ × ℤ) : nbrs (s : Set (ℤ × ℤ)) p = liveNeighbors s p.1 p.2 := by
  unfold nbrs liveNeighbors
  congr 1
  refine List.filter_congr fun d _ => ?_
  simp

/-- On finite sets the two rules agree. -/
theorem stepSet_coe (s : GameState) : stepSet (s : Set (ℤ × ℤ)) = (step s : Set (ℤ × ℤ)) := by
  ext p
  simp only [stepSet, Set.mem_setOf_eq, Finset.mem_coe, nbrs_coe, mem_step]

theorem stepSet_iterate_coe (s : GameState) (k : ℕ) :
    stepSet^[k] (s : Set (ℤ × ℤ)) = (step^[k] s : Set (ℤ × ℤ)) :=
  (Function.Semiconj.iterate_right (f := ((↑) : GameState → Set (ℤ × ℤ)))
    (fun s => (stepSet_coe s).symm) k s).symm

/-- A cell with no live cell around it stays dead. -/
lemma not_mem_stepSet {S : Set (ℤ × ℤ)} {p : ℤ × ℤ} (h : ∀ q ∈ S, ¬Near p q) : p ∉ stepSet S :=
  fun hp => by
    have := (mem_stepSet_congr (S' := ∅) fun q hq => ⟨fun h' => h q h' hq, False.elim⟩).mp hp
    rwa [stepSet_empty] at this

/-- **A union of far-apart pieces takes one step piece by piece.** -/
theorem stepSet_iUnion {ι : Type*} (t : ι → Set (ℤ × ℤ))
    (hfar : ∀ i j, i ≠ j → ∀ p ∈ t i, ∀ q ∈ t j, Far p q) :
    stepSet (⋃ i, t i) = ⋃ i, stepSet (t i) := by
  ext p
  simp only [Set.mem_iUnion]
  by_cases hA : ∃ i, ∃ q ∈ t i, Near p q
  · obtain ⟨i, q, hq, hpq⟩ := hA
    have honly : ∀ j, j ≠ i → ∀ r ∈ t j, ¬Near p r := fun j hj r hr hpr => by
      have := hfar j i hj r hr q hq
      obtain ⟨a₁, a₂, a₃, a₄⟩ := hpq; obtain ⟨b₁, b₂, b₃, b₄⟩ := hpr
      unfold Far at this; omega
    rw [mem_stepSet_congr (S' := t i) fun r hr => ⟨fun h => ?_, fun h => Set.mem_iUnion.2 ⟨i, h⟩⟩]
    · exact ⟨fun h => ⟨i, h⟩, fun ⟨j, h⟩ =>
        (em (j = i)).elim (· ▸ h) fun hji => (not_mem_stepSet (honly j hji) h).elim⟩
    · obtain ⟨j, h⟩ := Set.mem_iUnion.1 h
      exact (em (j = i)).elim (· ▸ h) fun hji => (honly j hji r h hr).elim
  · push Not at hA
    simp only [not_mem_stepSet (S := ⋃ i, t i) fun r hr => by
      obtain ⟨j, h⟩ := Set.mem_iUnion.1 hr; exact hA j r h, false_iff, not_exists]
    exact fun i => not_mem_stepSet (hA i)

/-- Pieces that stay far apart for `N` generations evolve piece by piece. -/
theorem stepSet_iterate_iUnion_set {ι : Type*} (A : ι → Set (ℤ × ℤ)) (N : ℕ)
    (hfar : ∀ k < N, ∀ i j, i ≠ j → ∀ p ∈ stepSet^[k] (A i), ∀ q ∈ stepSet^[k] (A j), Far p q) :
    stepSet^[N] (⋃ i, A i) = ⋃ i, stepSet^[N] (A i) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih fun k hk => hfar k (by omega), stepSet_iUnion _ (hfar N (by omega))]
    simp only [Function.iterate_succ_apply']

lemma Far.symm {p q : ℤ × ℤ} (h : Far p q) : Far q p := by unfold Far at *; omega

theorem stepSet_union {A B : Set (ℤ × ℤ)} (h : ∀ p ∈ A, ∀ q ∈ B, Far p q) :
    stepSet (A ∪ B) = stepSet A ∪ stepSet B := by
  rw [Set.union_eq_iUnion, Set.union_eq_iUnion, stepSet_iUnion]
  · exact Set.iUnion_congr fun b => by cases b <;> rfl
  · rintro (_ | _) (_ | _) hij
    exacts [absurd rfl hij, fun p hp q hq => (h q hq p hp).symm, h, absurd rfl hij]

/-- Two sets that are far apart at every generation before `N` evolve separately for `N`
    generations. -/
theorem stepSet_iterate_union_farAt {A B : Set (ℤ × ℤ)} (N : ℕ)
    (h : ∀ k < N, ∀ p ∈ stepSet^[k] A, ∀ q ∈ stepSet^[k] B, Far p q) :
    stepSet^[N] (A ∪ B) = stepSet^[N] A ∪ stepSet^[N] B := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk => h k (by omega)), stepSet_union (h N (by omega)),
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Two finite patterns whose cells stay far apart for `N` generations evolve separately. -/
theorem step_iterate_union {A B : GameState} {N : ℕ}
    (h : ∀ k < N, ∀ p ∈ step^[k] A, ∀ q ∈ step^[k] B, Far p q) :
    step^[N] (A ∪ B) = step^[N] A ∪ step^[N] B := by
  have := stepSet_iterate_union_farAt (A := A) (B := B) N fun k hk => by
    simpa only [stepSet_iterate_coe] using h k hk
  simp only [← Finset.coe_union, stepSet_iterate_coe] at this
  exact Finset.coe_injective this

end LifeSet
