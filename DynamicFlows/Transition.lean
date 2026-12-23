/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Lattice

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- For a nondecreasing change, if the least old minimizer is not contained in
the greatest new one, the changed arc leaves the old side. Neither endpoint
belongs to the new side. -/
theorem incomparableEnds (N : Net) (inc : N.cap N.changed ≤ N.newCap)
    (l h : ℚ) (lo : N.staticMin false l) (hi : N.staticMin true h)
    (L H : SourceSide N) (ls : N.admissible L) (hs : N.admissible H)
    (leq : N.staticCost false L = l) (heq : N.staticCost true H = h)
    (least : ∀ S, N.admissible S → N.staticCost false S = l → L ⊆ S)
    (greatest : ∀ S, N.admissible S → N.staticCost true S = h → S ⊆ H)
    (bad : ¬ L ⊆ H) :
    N.src N.changed ∈ L ∧ N.dst N.changed ∉ L ∧
      N.src N.changed ∉ H ∧ N.dst N.changed ∉ H := by
  let p := N.cap N.changed + (h-l)
  have tie := staticTie N inc l h lo hi
  have mp (S : SourceSide N) (s : N.admissible S) := tie.2.2 S s
  have el : N.atRate p L = h := (mp L ls).2 (.inl leq)
  have eh : N.atRate p H = h := (mp H hs).2 (.inr heq)
  have pl : N.cap N.changed < p := by
    refine (show N.cap N.changed ≤ p from tie.1).lt_of_ne ?_
    intro eq
    apply bad
    apply least H hs
    rw [← originalRate, eq, eh]
    unfold p at eq
    linarith
  have ph : p < N.newCap := by
    refine (show p ≤ N.newCap from tie.2.1).lt_of_ne ?_
    intro eq
    apply bad
    apply greatest L ls
    rw [← finalRate, ← eq, el]
  have cross : N.src N.changed ∈ L ∧ N.dst N.changed ∉ L := by
    by_contra missing
    have diff := rateDifference N L p (N.cap N.changed)
    rw [el, originalRate, leq, ite_eq_right missing] at diff
    unfold p at pl
    linarith
  have noH : ¬ (N.src N.changed ∈ H ∧ N.dst N.changed ∉ H) := by
    intro yes
    have diff := rateDifference N H p N.newCap
    rw [eh, finalRate, heq, ite_eq_left yes] at diff
    linarith
  have noDst : N.dst N.changed ∉ H := by
    intro yes
    have both := admissibleJoin N ls hs
    have meet := admissibleMeet N ls hs
    have hpos : 0 ≤ p := (N.capNonneg _).trans pl.le
    have sb := staticSubmodular N p hpos L H
    have lb : h ≤ N.atRate p (L ∩ H) := (mp _ meet).1
    have avoid : ¬ (N.src N.changed ∈ L ∪ H ∧ N.dst N.changed ∉ L ∪ H) :=
      fun ht => ht.2 (Finset.mem_union.mpr (.inr yes))
    have diff := rateDifference N (L ∪ H) p N.newCap
    rw [finalRate, ite_eq_right avoid] at diff
    have val : N.staticCost true (L ∪ H) = h := by
      linarith only [diff,lb,sb,el,eh,hi.2 _ both.1 both.2]
    apply bad
    exact fun i hi' => greatest _ both val (Finset.mem_union.mpr (.inl hi'))
  exact ⟨cross.1,cross.2,fun hm => noH ⟨hm,noDst⟩,noDst⟩

/-- Static preparation of the two middle transitions for a nondecreasing
change. This uses the smallest old minimizer and the largest new one. All four
endpoint partitions minimize simultaneously at one nonnegative rate. -/
theorem transitionSides (N : Net) (inc : N.cap N.changed ≤ N.newCap) :
    ∃ (l h p : ℚ) (L H : SourceSide N),
      N.staticMin false l ∧ N.staticMin true h ∧
      N.cap N.changed ≤ p ∧ p ≤ N.newCap ∧ p = N.cap N.changed + (h-l) ∧
      N.opt (N.cap N.changed) L ∧ N.opt N.newCap H ∧
      (∀ S, N.opt (N.cap N.changed) S → L ⊆ S) ∧
      (∀ S, N.opt N.newCap S → S ⊆ H) ∧
      N.opt p L ∧ N.opt p H ∧ N.opt p (L ∩ H) ∧ N.opt p (L ∪ H) ∧
      N.atRate p L = h ∧ N.atRate p H = h ∧
      (L ⊆ H ∨ (N.src N.changed ∈ L ∧ N.dst N.changed ∉ L ∧
        N.src N.changed ∉ H ∧ N.dst N.changed ∉ H)) := by
  obtain ⟨L,_,ol,_,hl⟩ := extremeMinima N _ (N.capNonneg N.changed)
  obtain ⟨_,H,_,oh,hh⟩ := extremeMinima N _ N.newNonneg
  let l := N.staticCost false L
  let h := N.staticCost true H
  let p := N.cap N.changed + (h-l)
  have lo : N.staticMin false l := by
    refine ⟨⟨L,ol.1.1,ol.1.2,rfl⟩, fun S a b => ?_⟩
    simpa only [originalRate] using ol.2 S ⟨a,b⟩
  have hi : N.staticMin true h := by
    refine ⟨⟨H,oh.1.1,oh.1.2,rfl⟩, fun S a b => ?_⟩
    simpa only [finalRate] using oh.2 S ⟨a,b⟩
  have tie := staticTie N inc l h lo hi
  have pl : N.atRate p L = h := (tie.2.2 L ol.1).2 (.inl rfl)
  have ph : N.atRate p H = h := (tie.2.2 H oh.1).2 (.inr rfl)
  have minL : N.opt p L :=
    ⟨ol.1,fun S s => pl.le.trans (tie.2.2 S s).1⟩
  have minH : N.opt p H :=
    ⟨oh.1,fun S s => ph.le.trans (tie.2.2 S s).1⟩
  have both := closedMinima N p ((N.capNonneg _).trans tie.1) L H minL minH
  refine ⟨l,h,p,L,H,lo,hi,tie.1,tie.2.1,rfl,ol,oh,fun S s => (hl S s).1,
    fun S s => (hh S s).2,minL,minH,both.1,both.2,pl,ph,?_⟩
  by_cases sub : L ⊆ H
  · exact .inl sub
  right
  refine incomparableEnds N inc l h lo hi L H ol.1 oh.1 rfl rfl ?_ ?_ sub
  · intro S s eq
    refine (hl S ⟨s,fun T t => ?_⟩).1
    rw [originalRate, originalRate, eq]
    exact lo.2 T t.1 t.2
  · intro S s eq
    refine (hh S ⟨s,fun T t => ?_⟩).2
    rw [finalRate, finalRate, eq]
    exact hi.2 T t.1 t.2

end DynamicFlows
end
end
