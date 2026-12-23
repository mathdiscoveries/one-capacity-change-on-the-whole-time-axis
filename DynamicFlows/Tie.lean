/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Spec
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace DynamicFlows

abbrev SourceSide (N : Net) := Finset (Fin N.n)

def Net.admissible (N : Net) (S : SourceSide N) : Prop := N.s ∈ S ∧ N.t ∉ S

/-- Static cost when only the distinguished arc is assigned rate p. -/
def Net.atRate (N : Net) (p : ℚ) (S : SourceSide N) : ℚ :=
  ∑ e, if N.src e ∈ S ∧ N.dst e ∉ S then
    (if e = N.changed then p else N.cap e) else 0

theorem originalRate (N : Net) (S : SourceSide N) :
    N.atRate (N.cap N.changed) S = N.staticCost false S := by
  unfold Net.atRate Net.staticCost
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = N.changed
  · subst e; simp
  · simp [he]

theorem finalRate (N : Net) (S : SourceSide N) :
    N.atRate N.newCap S = N.staticCost true S := by
  simp [Net.atRate, Net.staticCost]

theorem rateDifference (N : Net) (S : SourceSide N) (p r : ℚ) :
    N.atRate p S - N.atRate r S =
      if N.src N.changed ∈ S ∧ N.dst N.changed ∉ S then p-r else 0 := by
  unfold Net.atRate
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single N.changed]
  · by_cases h : N.src N.changed ∈ S ∧ N.dst N.changed ∉ S <;> simp [h]
  · intro e _ he
    simp [he]
  · simp

theorem staticExists (N : Net) (after : Bool) :
    ∃ m, N.staticMin after m := by
  classical
  let D := Finset.univ.filter (N.admissible ·)
  have ne : D.Nonempty := by
    refine ⟨{N.s}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [Net.admissible, N.distinct.symm]
  obtain ⟨S, hS, h⟩ := Finset.exists_min_image D (N.staticCost after) ne
  obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hS).2
  exact ⟨_, ⟨S,hs,ht,rfl⟩, fun T ts tt =>
    h T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ts,tt⟩)⟩

/-- For a nondecreasing change the increase in static value lies
between zero and the increase in the single arc rate. -/
theorem staticGap (N : Net) (inc : N.cap N.changed ≤ N.newCap)
    (l h : ℚ) (lo : N.staticMin false l) (hi : N.staticMin true h) :
    l ≤ h ∧ h-l ≤ N.newCap - N.cap N.changed := by
  have slope (S : SourceSide N) : 0 ≤ N.staticCost true S - N.staticCost false S ∧
      N.staticCost true S - N.staticCost false S ≤ N.newCap - N.cap N.changed := by
    rw [← finalRate, ← originalRate, rateDifference]
    split <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨H, hs, ht, eqH⟩ := hi.1
  obtain ⟨L, ls, lt, eqL⟩ := lo.1
  constructor
  · linarith only [eqH, lo.2 H hs ht, (slope H).1]
  · linarith only [eqL, hi.2 L ls lt, (slope L).2]

/-- For a nondecreasing change, at the old rate plus the increase in minimum
value, every low minimizer and every high minimizer is a minimizer. No crossing
class is required to be inhabited. This includes a changed loop. -/
theorem staticTie (N : Net) (inc : N.cap N.changed ≤ N.newCap)
    (l h : ℚ) (lo : N.staticMin false l) (hi : N.staticMin true h) :
    let p := N.cap N.changed + (h-l)
    N.cap N.changed ≤ p ∧ p ≤ N.newCap ∧
    ∀ S : SourceSide N, N.admissible S →
      h ≤ N.atRate p S ∧
      (N.staticCost false S = l ∨ N.staticCost true S = h → N.atRate p S = h) := by
  intro p
  obtain ⟨hl, hu⟩ := staticGap N inc l h lo hi
  have hp : N.cap N.changed ≤ p := by unfold p; linarith
  have hq : p ≤ N.newCap := by unfold p; linarith
  refine ⟨hp,hq,?_⟩
  intro S ok
  have a := rateDifference N S p (N.cap N.changed)
  have b := rateDifference N S p N.newCap
  rw [originalRate] at a
  rw [finalRate] at b
  have low := lo.2 S ok.1 ok.2
  have high := hi.2 S ok.1 ok.2
  have ep : p = N.cap N.changed + (h-l) := rfl
  have lb : h ≤ N.atRate p S := by
    by_cases hc : N.src N.changed ∈ S ∧ N.dst N.changed ∉ S
    · rw [ite_eq_left hc] at a
      linarith only [a, ep, low]
    · rw [ite_eq_right hc] at b
      linarith only [b, high]
  refine ⟨lb, ?_⟩
  intro ht
  apply le_antisymm _ lb
  rcases ht with ht | ht
  · split at a <;> linarith only [a, ep, ht, hl]
  · split at b <;> linarith only [b, ht, hq]

end DynamicFlows
end
end
