import GameOfLifeFormalization.Hardware.BitCore
import GameOfLifeFormalization.Hardware.Signal

/-!
# Box confinement

The geometry every layout fact is stated in: bounding boxes (`translate`, `rotate90`, `union`,
`hull`, containment `Sub`), the box of a travelling LWSS (`ShipBox`, `ship_in_shipBox`), separation
of boxes by more than 2 cells (`BoxSep`, and `BoxesSep` for lists, with `BoxesSep.of_chain` for a
chain of gates), and `StaysIn s bs N`: every generation of `s` up to `N` lies in the boxes `bs`
(union, splitting, time and box monotonicity).
-/

/-- The turn's body (its phases stay in `TurnGate_box`, `Primitives.turnBody_cert`). -/
tile_file TurnGate "bits/TurnGate.txt"

def BoundingBox.translate (b : BoundingBox) (d : ℤ × ℤ) : BoundingBox :=
  ⟨b.xMin + d.1, b.xMax + d.1, b.yMin + d.2, b.yMax + d.2⟩

def BoundingBox.rotate90 (b : BoundingBox) : BoundingBox := ⟨-b.yMax, -b.yMin, b.xMin, b.xMax⟩

def BoundingBox.union (b1 b2 : BoundingBox) : BoundingBox :=
  { xMin := min b1.xMin b2.xMin
    xMax := max b1.xMax b2.xMax
    yMin := min b1.yMin b2.yMin
    yMax := max b1.yMax b2.yMax }

lemma shipDir_travels (d : Direction) (phase : ℤ × ℤ) (n : ℕ) :
    step^[4*n] ((LWSSDir d).image (· + phase))
      = (LWSSDir d).image (· + (phase + (n:ℤ) • d.delta)) := by
  rw [iterate_step_translate, iterate_glide (lwss_propagates_dir d), Finset.image_image]
  congr 1; funext x; simp only [Function.comp_apply]; abel

def ShipBox (d : Direction) (phase : ℤ × ℤ) (n : ℤ) : BoundingBox :=
  match d with
  | .east  => { xMin := phase.1 - 1, xMax := phase.1 + 4,
                yMin := phase.2,     yMax := phase.2 + 7 + 2*n }
  | .west  => { xMin := phase.1 - 4, xMax := phase.1 + 1,
                yMin := phase.2 - 7 - 2*n, yMax := phase.2 }
  | .north => { xMin := phase.1 - 7 - 2*n, xMax := phase.1,
                yMin := phase.2 - 1, yMax := phase.2 + 4 }
  | .south => { xMin := phase.1, xMax := phase.1 + 7 + 2*n,
                yMin := phase.2 - 4, yMax := phase.2 + 1 }

lemma ship_in_shipBox (d : Direction) (phase : ℤ × ℤ) (n : ℕ) (k : ℕ) (hk : k ≤ 4 * n) :
    ∀ p ∈ step^[k] ((LWSSDir d).image (· + phase)),
      (ShipBox d phase n).xMin ≤ p.1 ∧ p.1 ≤ (ShipBox d phase n).xMax
      ∧ (ShipBox d phase n).yMin ≤ p.2 ∧ p.2 ≤ (ShipBox d phase n).yMax := by
  intro p hp
  rw [show k = k % 4 + 4 * (k / 4) by omega, Function.iterate_add_apply, shipDir_travels,
    iterate_step_translate, LWSSDir, iterate_step_dir, Finset.mem_image] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
  have := lwss_phase_bounds _ (Nat.mod_lt _ (by norm_num)) q hq
  have hkn : (k/4:ℕ) ≤ n := by omega
  cases d <;> simp [ShipBox, Direction.rot, Direction.delta] <;> omega

def BoxSep (b1 b2 : BoundingBox) : Prop :=
  b1.xMax + 2 < b2.xMin ∨ b2.xMax + 2 < b1.xMin ∨ b1.yMax + 2 < b2.yMin ∨ b2.yMax + 2 < b1.yMin

/-- `p` lies in the closed box `b`. Unfolds (by `rfl`) to the four inequalities
    used in the `Gate` fields. -/
def InBox (b : BoundingBox) (p : ℤ × ℤ) : Prop :=
  b.xMin ≤ p.1 ∧ p.1 ≤ b.xMax ∧ b.yMin ≤ p.2 ∧ p.2 ≤ b.yMax

/-- Box `b` is contained in box `c`. -/
def BoundingBox.Sub (b c : BoundingBox) : Prop :=
  c.xMin ≤ b.xMin ∧ b.xMax ≤ c.xMax ∧ c.yMin ≤ b.yMin ∧ b.yMax ≤ c.yMax

lemma InBox.mono {b c : BoundingBox} {p : ℤ × ℤ} (hp : InBox b p) (h : b.Sub c) : InBox c p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨h5, h6, h7, h8⟩ := h
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma BoundingBox.Sub.trans {a b c : BoundingBox} (hab : a.Sub b) (hbc : b.Sub c) : a.Sub c := by
  obtain ⟨h1, h2, h3, h4⟩ := hab
  obtain ⟨h5, h6, h7, h8⟩ := hbc
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- A box containing `b0` and every box of the list. -/
def BoundingBox.hull (b0 : BoundingBox) : List BoundingBox → BoundingBox
  | [] => b0
  | b :: bs => b.union (BoundingBox.hull b0 bs)

lemma BoxSep.symm {a b : BoundingBox} (h : BoxSep a b) : BoxSep b a := by
  unfold BoxSep at *
  omega

lemma far_of_boxes {a b : BoundingBox} (h : BoxSep a b) {p q : ℤ × ℤ} (hp : InBox a p)
    (hq : InBox b q) : LifeSet.Far p q := by
  unfold BoxSep at h; unfold InBox at hp hq; unfold LifeSet.Far; omega

/-- Generations `0..N` of `s` lie in the union of the boxes `bs`. -/
def StaysIn (s : GameState) (bs : List BoundingBox) (N : ℕ) : Prop :=
  ∀ k ≤ N, ∀ p ∈ step^[k] s, ∃ b ∈ bs, InBox b p

/-- Every box of `as` is `BoxSep`-separated from every box of `bs`. -/
def BoxesSep (as bs : List BoundingBox) : Prop := ∀ a ∈ as, ∀ b ∈ bs, BoxSep a b

lemma BoxesSep.symm {as bs : List BoundingBox} (h : BoxesSep as bs) : BoxesSep bs as :=
  fun b hb a ha => BoxSep.symm (h a ha b hb)

@[layout] lemma BoxesSep.append_left {as bs cs : List BoundingBox} :
    BoxesSep (as ++ bs) cs ↔ BoxesSep as cs ∧ BoxesSep bs cs := by
  simp only [BoxesSep, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

@[layout] lemma BoxesSep.append_right {as bs cs : List BoundingBox} :
    BoxesSep as (bs ++ cs) ↔ BoxesSep as bs ∧ BoxesSep as cs := by
  simp only [BoxesSep, List.mem_append]
  exact ⟨fun h => ⟨fun a ha b hb => h a ha b (Or.inl hb), fun a ha b hb => h a ha b (Or.inr hb)⟩,
    fun h a ha b hb => hb.elim (h.1 a ha b) (h.2 a ha b)⟩

/-- **Placement by spacing.** Modules `E i` placed in order along an axis (`ax b` is the
    extent of a box on it, `hax` says a gap of 3 separates), module `i` inside `[lo i, hi i]`:
    if each *consecutive* gap is at least 3, every pair is separated. Only the `n - 1`
    consecutive gaps are checked; the others follow because the offsets add up. -/
theorem BoxesSep.of_chain {n : ℕ} (ax : BoundingBox → ℤ × ℤ)
    (hax : ∀ a b, (ax a).2 + 3 ≤ (ax b).1 → BoxSep a b) (E : Fin n → List BoundingBox)
    (lo hi : Fin n → ℤ) (hE : ∀ i, ∀ b ∈ E i, lo i ≤ (ax b).1 ∧ (ax b).2 ≤ hi i)
    (hle : ∀ i, lo i ≤ hi i) (hgap : ∀ i j : Fin n, (i : ℕ) + 1 = j → hi i + 3 ≤ lo j) :
    ∀ i j, i < j → BoxesSep (E i) (E j) := by
  have key : ∀ (i : Fin n) (d : ℕ) (j : Fin n), (j : ℕ) = i + d + 1 → hi i + 3 ≤ lo j := by
    intro i d
    induction d with
    | zero => exact fun j hj => hgap i j hj.symm
    | succ d ih =>
      intro j hj
      have hk : (i : ℕ) + d + 1 < n := by omega
      have := ih ⟨_, hk⟩ rfl; have := hle ⟨_, hk⟩; have := hgap ⟨_, hk⟩ j (by simp; omega)
      omega
  intro i j hij a ha b hb
  have : (i : ℕ) < j := hij
  have := key i (j - i - 1) j (by omega)
  exact hax a b (by have := (hE i a ha).2; have := (hE j b hb).1; omega)

/-- Two confined, box-separated patterns evolve independently. -/
lemma StaysIn.split {A B : GameState} {as bs : List BoundingBox} {N : ℕ}
    (hA : StaysIn A as N) (hB : StaysIn B bs N) (hsep : BoxesSep as bs) :
    ∀ k ≤ N, step^[k] (A ∪ B) = step^[k] A ∪ step^[k] B := fun k hk =>
  LifeSet.step_iterate_union fun j hj p hp q hq =>
    let ⟨a, ha, hpa⟩ := hA j (by omega) p hp; let ⟨b, hb, hqb⟩ := hB j (by omega) q hq
    far_of_boxes (hsep a ha b hb) hpa hqb

lemma StaysIn.union {A B : GameState} {as bs : List BoundingBox} {N : ℕ} (hA : StaysIn A as N)
    (hB : StaysIn B bs N) (hsep : BoxesSep as bs) : StaysIn (A ∪ B) (as ++ bs) N := by
  intro k hk p hp
  rw [StaysIn.split hA hB hsep k hk, Finset.mem_union] at hp
  rcases hp with hp | hp
  · obtain ⟨b, hb, h⟩ := hA k hk p hp
    exact ⟨b, List.mem_append_left _ hb, h⟩
  · obtain ⟨b, hb, h⟩ := hB k hk p hp
    exact ⟨b, List.mem_append_right _ hb, h⟩

lemma StaysIn.mono_time {s : GameState} {bs : List BoundingBox} {N M : ℕ}
    (h : StaysIn s bs N) (hMN : M ≤ N) : StaysIn s bs M :=
  fun k hk => h k (by omega)

lemma StaysIn.mono {s : GameState} {as bs : List BoundingBox} {N : ℕ}
    (h : StaysIn s as N) (hsub : ∀ b ∈ as, b ∈ bs) : StaysIn s bs N := by
  intro k hk p hp
  obtain ⟨b, hb, h'⟩ := h k hk p hp
  exact ⟨b, hsub b hb, h'⟩

lemma StaysIn.shift {s : GameState} {bs : List BoundingBox} {a N : ℕ}
    (h : StaysIn s bs (a + N)) : StaysIn (step^[a] s) bs N := by
  intro k hk p hp
  rw [← Function.iterate_add_apply] at hp
  exact h (k + a) (by omega) p hp

lemma StaysIn.append {s : GameState} {bs : List BoundingBox} {N1 N2 : ℕ}
    (h1 : StaysIn s bs N1) (h2 : StaysIn (step^[N1] s) bs N2) : StaysIn s bs (N1 + N2) := by
  intro k hk p hp
  by_cases hk1 : k ≤ N1
  · exact h1 k hk1 p hp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N1 ≤ k by omega)
    rw [show N1 + j = j + N1 by ring, Function.iterate_add_apply] at hp
    exact h2 j (by omega) p hp

lemma StaysIn.empty {bs : List BoundingBox} {N : ℕ} : StaysIn ∅ bs N := by
  intro k _ p hp
  rw [dead_stays_dead ∅ k rfl] at hp
  simp at hp

lemma StaysIn.of_box {s : GameState} {b : BoundingBox} {N : ℕ}
    (h : ∀ k ≤ N, ∀ p ∈ step^[k] s, InBox b p) : StaysIn s [b] N :=
  fun k hk p hp => ⟨b, List.mem_singleton_self b, h k hk p hp⟩

lemma StaysIn.to_box {s : GameState} {bs : List BoundingBox} {N : ℕ} {c : BoundingBox}
    (h : StaysIn s bs N) (hsub : ∀ b ∈ bs, b.Sub c) : ∀ k ≤ N, ∀ p ∈ step^[k] s, InBox c p := by
  intro k hk p hp
  obtain ⟨b, hb, h'⟩ := h k hk p hp
  exact h'.mono (hsub b hb)

lemma ship_staysIn (d : Direction) (phase : ℤ × ℤ) (n N : ℕ) (hN : N ≤ 4 * n) :
    StaysIn ((LWSSDir d).image (· + phase)) [ShipBox d phase n] N :=
  StaysIn.of_box (fun k hk p hp => ship_in_shipBox d phase n k (by omega) p hp)

namespace LifeSet

end LifeSet
