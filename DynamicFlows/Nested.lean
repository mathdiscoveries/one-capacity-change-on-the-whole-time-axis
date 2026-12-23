/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Stability

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- For rates `0 ≤ p ≤ q`, keep an optimum at `p` fixed and uncross an optimum
at `q` against it. If the high side avoids the changed arc, at least one of
meet and join avoids it. -/
theorem nestedIncrease (N : Net) (p q : ℚ) (hp : 0 ≤ p) (inc : p ≤ q) :
    ∃ L H, N.opt p L ∧ N.opt q H ∧ (L ⊆ H ∨ H ⊆ L) := by
  obtain ⟨L,_,lo,_,_⟩ := extremeMinima N p hp
  obtain ⟨H,_,hi,_,_⟩ := extremeMinima N q (hp.trans inc)
  have change := rateDifference N H q p
  by_cases h : N.src N.changed ∈ H ∧ N.dst N.changed ∉ H
  · rw [ite_eq_left h] at change
    refine ⟨L,L,lo,⟨lo.1,fun T ht => le_trans ?_ (hi.2 T ht)⟩,.inl (fun _ x => x)⟩
    have d := rateDifference N L q p
    split at d <;> linarith only [inc,d,change,lo.2 H hi.1]
  rw [ite_eq_right h] at change
  have meet := admissibleMeet N lo.1 hi.1
  have join := admissibleJoin N lo.1 hi.1
  have sub := staticSubmodular N p hp L H
  by_cases hm : N.src N.changed ∈ L ∩ H ∧ N.dst N.changed ∉ L ∩ H
  · have avoid : ¬ (N.src N.changed ∈ L ∪ H ∧ N.dst N.changed ∉ L ∪ H) :=
      fun z => h ⟨(Finset.mem_inter.mp hm.1).2, fun y => z.2 (Finset.mem_union.mpr (.inr y))⟩
    have d := rateDifference N (L ∪ H) q p
    rw [ite_eq_right avoid] at d
    refine ⟨L,L ∪ H,lo,⟨join,fun T ht => le_trans ?_ (hi.2 T ht)⟩,
      .inl (fun _ x => Finset.mem_union.mpr (.inl x))⟩
    linarith only [d,change,sub,lo.2 _ meet]
  · have d := rateDifference N (L ∩ H) q p
    rw [ite_eq_right hm] at d
    refine ⟨L,L ∩ H,lo,⟨meet,fun T ht => le_trans ?_ (hi.2 T ht)⟩,
      .inr Finset.inter_subset_left⟩
    linarith only [d,change,sub,lo.2 _ join]

theorem nestedSides (N : Net) :
    ∃ L H, N.opt (N.cap N.changed) L ∧ N.opt N.newCap H ∧ (L ⊆ H ∨ H ⊆ L) := by
  rcases le_total (N.cap N.changed) N.newCap with h | h
  · exact nestedIncrease N _ _ (N.capNonneg _) h
  obtain ⟨H,L,hi,lo,sub⟩ := nestedIncrease N _ _ N.newNonneg h
  exact ⟨L,H,lo,hi,sub.symm⟩

def schedule (N : Net) (L H : SourceSide N) (v : Fin N.n) : Side :=
  if v ∈ L then (if v ∈ H then .always else .leaves N.z)
  else (if v ∈ H then .joins N.z else .never)

theorem scheduleDirection (N : Net) (L H : SourceSide N) (sub : L ⊆ H ∨ H ⊆ L) :
    uniformDirection (schedule N L H) := by
  rcases sub with sub | sub
  · right
    intro v r
    by_cases hv : v ∈ L
    · simp [schedule,hv,sub hv]
    · by_cases hh : v ∈ H <;> simp [schedule,hv,hh]
  · left
    intro v r
    by_cases hv : v ∈ H
    · simp [schedule,hv,sub hv]
    · by_cases hl : v ∈ L <;> simp [schedule,hv,hl]

def instant (N : Net) (L H : SourceSide N) : Cut N := fun v => (schedule N L H v).times

theorem instantMem (N : Net) (L H : SourceSide N) (r : ℝ) (v : Fin N.n) :
    r ∈ instant N L H v ↔ v ∈ (if (N.z : ℝ) ≤ r then H else L) := by
  by_cases hl : v ∈ L <;> by_cases hh : v ∈ H <;> by_cases h : (N.z : ℝ) ≤ r <;>
    simp [instant,schedule,Side.times,hl,hh,h,← not_le]

theorem instantValid (N : Net) (L H : SourceSide N) (lo : N.admissible L)
    (hi : N.admissible H) :
    N.valid (instant N L H) ∧
      N.tails (instant N L H) ((N.z : ℝ) - 1) (N.z : ℝ) := by
  constructor
  · refine ⟨fun v => ?_,?_,?_⟩
    · unfold instant
      cases schedule N L H v <;> simp only [Side.times]
      · exact MeasurableSet.univ
      · exact MeasurableSet.empty
      · exact measurableSet_Ici
      · exact measurableSet_Iio
    · simp [instant,schedule,lo.1,hi.1,Side.times]
    · simp [instant,schedule,lo.2,hi.2,Side.times]
  · intro v
    constructor
    · intro r hr u hu
      simp [instantMem, show ¬(N.z : ℝ) ≤ r by linarith, show ¬(N.z : ℝ) ≤ u by linarith]
    · intro r hr u hu
      simp [instantMem,hr,hu]

end DynamicFlows
end
end
