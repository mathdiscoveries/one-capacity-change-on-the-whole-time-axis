/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Tie
public import Mathlib.Data.Finset.Lattice.Basic

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- Sorting the two departure bits and the two arrival bits cannot
increase the sum of the two directed crossing indicators. -/
theorem bitSort (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] (r : ℚ) (hr : 0 ≤ r) :
    (if (a ∧ b) ∧ ¬(c ∧ d) then r else 0) +
    (if (a ∨ b) ∧ ¬(c ∨ d) then r else 0) ≤
    (if a ∧ ¬c then r else 0) + (if b ∧ ¬d then r else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha,hb,hc,hd,hr]

/-- Static directed cut costs are submodular for every nonnegative
choice of the changed rate. -/
theorem staticSubmodular (N : Net) (p : ℚ) (hp : 0 ≤ p) (S T : SourceSide N) :
    N.atRate p (S ∩ T) + N.atRate p (S ∪ T) ≤ N.atRate p S + N.atRate p T := by
  unfold Net.atRate
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simp only [Finset.mem_inter, Finset.mem_union]
  apply bitSort
  split
  · exact hp
  · exact N.capNonneg e

def Net.opt (N : Net) (p : ℚ) (S : SourceSide N) : Prop :=
  N.admissible S ∧ ∀ T, N.admissible T → N.atRate p S ≤ N.atRate p T

theorem admissibleMeet (N : Net) {S T : SourceSide N}
    (s : N.admissible S) (t : N.admissible T) : N.admissible (S ∩ T) :=
  ⟨Finset.mem_inter.mpr ⟨s.1,t.1⟩, fun h => s.2 (Finset.mem_inter.mp h).1⟩

theorem admissibleJoin (N : Net) {S T : SourceSide N}
    (s : N.admissible S) (t : N.admissible T) : N.admissible (S ∪ T) :=
  ⟨Finset.mem_union.mpr (.inl s.1), fun h =>
    (Finset.mem_union.mp h).elim s.2 t.2⟩

/-- At a nonnegative rate, the intersection and union of any two minimizing
sides also minimize. -/
theorem closedMinima (N : Net) (p : ℚ) (hp : 0 ≤ p) (S T : SourceSide N)
    (s : N.opt p S) (t : N.opt p T) :
    N.opt p (S ∩ T) ∧ N.opt p (S ∪ T) := by
  have meet := admissibleMeet N s.1 t.1
  have join := admissibleJoin N s.1 t.1
  have sub := staticSubmodular N p hp S T
  constructor
  · refine ⟨meet, fun U hu => le_trans ?_ (s.2 U hu)⟩
    linarith only [sub,t.2 _ join]
  · refine ⟨join, fun U hu => le_trans ?_ (t.2 U hu)⟩
    linarith only [sub,s.2 _ meet]

/-- Every nonnegative rate admits an inclusion-smallest and an
inclusion-largest minimizing source side, including when ties occur. -/
theorem extremeMinima (N : Net) (p : ℚ) (hp : 0 ≤ p) :
    ∃ L H : SourceSide N, N.opt p L ∧ N.opt p H ∧
      ∀ S : SourceSide N, N.opt p S → L ⊆ S ∧ S ⊆ H := by
  classical
  let D := Finset.univ.filter (N.admissible ·)
  have ne : D.Nonempty := by
    refine ⟨{N.s}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [Net.admissible, N.distinct.symm]
  obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image D (N.atRate p) ne
  let M := Finset.univ.filter (N.opt p ·)
  have mem (T : SourceSide N) : T ∈ M ↔ N.opt p T := by simp [M]
  have someMin : M.Nonempty := by
    refine ⟨S,(mem S).mpr ⟨(Finset.mem_filter.mp hs).2,?_⟩⟩
    exact fun T ht => hmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
  obtain ⟨L,hl,ls⟩ := Finset.exists_min_image M Finset.card someMin
  obtain ⟨H,hh,hs'⟩ := Finset.exists_max_image M Finset.card someMin
  have lo := (mem L).mp hl
  have hi := (mem H).mp hh
  refine ⟨L,H,lo,hi,?_⟩
  intro U hu
  have meet := (closedMinima N p hp L U lo hu).1
  have join := (closedMinima N p hp H U hi hu).2
  have eqL := Finset.eq_of_subset_of_card_le (show L ∩ U ⊆ L from Finset.inter_subset_left)
    (ls _ ((mem _).mpr meet))
  have eqH := Finset.eq_of_subset_of_card_le (show H ⊆ H ∪ U from fun _ h => Finset.mem_union.mpr (.inl h))
    (hs' _ ((mem _).mpr join))
  constructor
  · exact fun i h => (Finset.mem_inter.mp (eqL.symm ▸ h : i ∈ L ∩ U)).2
  · intro i h
    have h' : i ∈ H ∪ U := Finset.mem_union.mpr (.inr h)
    rwa [← eqH] at h'

end DynamicFlows
end
end
