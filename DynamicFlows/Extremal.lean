/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Solver

/-! Least and greatest minimum cuts. A small extra weight counts the vertices
on one side, so one minimum cut computation returns an extreme minimizer. -/

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- Total weight of the arcs leaving a side. -/
def crossing (S : ℕ → Bool) (E : List Arc) : ℕ :=
  (E.map fun e => if S e.1 = true ∧ S e.2.1 = false then e.2.2.1 else 0).sum

/-- Number of vertices counted against a side. -/
def tally (n : ℕ) (least : Bool) (S : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range n, if S i = least then 1 else 0

/-- Weights for an extreme minimum cut. -/
def extremeTable (n s t : ℕ) (least : Bool) (E : List Arc) : List (List ℕ) :=
  table n fun i j => (n + 1) * (E.map fun e => if e.1 = i ∧ e.2.1 = j then e.2.2.1 else 0).sum +
    if least = true then (if j = t then 1 else 0) else (if i = s then 1 else 0)

/-- The least or the greatest minimum cut. -/
def extreme (n s t : ℕ) (least : Bool) (E : List Arc) : List Bool :=
  minCut n (Nat.size ((n + 1) * (E.map fun e => e.2.2.1).sum + 1)) (extremeTable n s t least E) s t

theorem singleCross {n : ℕ} (S : ℕ → Bool) (e : Arc) (h1 : e.1 < n) (h2 : e.2.1 < n) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if S i = true ∧ S j = false then
      (if e.1 = i ∧ e.2.1 = j then e.2.2.1 else 0) else 0) =
      if S e.1 = true ∧ S e.2.1 = false then e.2.2.1 else 0 := by
  rw [Finset.sum_eq_single e.1, Finset.sum_eq_single e.2.1]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr h2) h
  · intro i _ hi
    simp [hi.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr h1) h

theorem listCross {n : ℕ} (S : ℕ → Bool) {E : List Arc} (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if S i = true ∧ S j = false then
      (E.map fun e => if e.1 = i ∧ e.2.1 = j then e.2.2.1 else 0).sum else 0) = crossing S E := by
  induction E with
  | nil => simp [crossing]
  | cons e E ih =>
    have h := hE e (by simp)
    have := ih fun x hx => hE x (List.mem_cons_of_mem _ hx)
    unfold crossing at this ⊢
    rw [List.map_cons, List.sum_cons, ← singleCross S e h.1 h.2, ← this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases c : S i = true ∧ S j = false
    · simp [c]
    · simp only [c, ite_false, add_zero]

theorem countCross {n s t : ℕ} (hs : s < n) (ht : t < n) (least : Bool) {S : ℕ → Bool}
    (h1 : S s = true) (h2 : S t = false) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if S i = true ∧ S j = false then
      (if least = true then (if j = t then 1 else 0) else (if i = s then 1 else 0)) else 0) =
      tally n least S := by
  unfold tally
  cases least
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single s]
    · simp [h1]
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_range.mpr hs) h
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single t]
    · simp [h2]
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_range.mpr ht) h

theorem extremeCut {n s t : ℕ} (hs : s < n) (ht : t < n) (least : Bool) {S : ℕ → Bool}
    (h1 : S s = true) (h2 : S t = false) {E : List Arc} (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) :
    cut n (extremeTable n s t least E) S = (n + 1) * crossing S E + tally n least S := by
  rw [← countCross hs ht least h1 h2, ← listCross S hE]
  simp only [cut, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [extremeTable, at2_table _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
  by_cases c : S i = true ∧ S j = false
  · simp only [c, and_self, ite_true]
  · simp only [c, ite_false, mul_zero, add_zero]

theorem tallyLe (n : ℕ) (least : Bool) (S : ℕ → Bool) : tally n least S ≤ n := by
  unfold tally
  refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  split <;> omega

theorem sumPick (E : List Arc) (c : Arc → Prop) [DecidablePred c] :
    (E.map fun e => if c e then e.2.2.1 else 0).sum ≤ (E.map fun e => e.2.2.1).sum :=
  List.sum_le_sum fun e _ => by split <;> omega

/-- The computed side is a minimum cut, and among minimum cuts it has the
fewest counted vertices. -/
theorem extremeSpec {n s t : ℕ} (hs : s < n) (ht : t < n) (hst : s ≠ t) (least : Bool)
    {E : List Arc} (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) :
    let X := fun v => (extreme n s t least E).getD v false
    X s = true ∧ X t = false ∧ ∀ S : ℕ → Bool, S s = true → S t = false →
      crossing X E ≤ crossing S E ∧
        (crossing S E = crossing X E → tally n least X ≤ tally n least S) := by
  intro X
  obtain ⟨x1, x2, best⟩ := minCut_spec (K := Nat.size ((n + 1) * (E.map fun e => e.2.2.1).sum + 1))
    (w := extremeTable n s t least E) hs ht hst (by
      intro i hi j hj
      refine lt_of_le_of_lt ?_ (Nat.lt_size_self _)
      rw [extremeTable, at2_table _ hi hj]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (sumPick E _)) ?_
      split_ifs <;> omega)
  refine ⟨x1, x2, fun S h1 h2 => ?_⟩
  have h := best S h1 h2
  rw [extremeCut hs ht least h1 h2 hE] at h
  have e := extremeCut hs ht least (S := X) x1 x2 hE
  change cut n (extremeTable n s t least E) X ≤ _ at h
  rw [e] at h
  have a := tallyLe n least S
  constructor
  · by_contra bad
    have : (n + 1) * (crossing S E + 1) ≤ (n + 1) * crossing X E :=
      Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at this
    omega
  · intro q
    rw [q] at h
    omega

end DynamicFlows
end
end
