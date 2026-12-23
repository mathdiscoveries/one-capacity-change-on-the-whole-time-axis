/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Fresh
public import DynamicFlows.Instant

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- Choose 11 on the first path whenever it can avoid paying by
escaping at the boundary, or when the new rate has taken effect. -/
def pathPlan (A B : ℝ) : Cut twoPaths :=
  let U := Ici A ∩ (Ici 0 ∪ Ici (B-6))
  fromGroups U U (Ici A ∩ Ici (B-2))

def pathValue (A B r : ℝ) : ℝ :=
  (if r ∈ Ico A (B-6) then (if 0 ≤ r then 2 else 1) else 0) +
  (if r ∈ Ico A (B-2) then 1 else 0)

theorem bestBill (A B r : ℝ) (i j k : Prop) :
    pathValue A B r ≤ bill A B r i j k := by
  by_cases full : r ∈ Ico A (B-6)
  · have h : r ∈ Ico A (B-2) := ⟨full.1,by linarith [full.2]⟩
    apply le_trans _ (completeBill A B r full.1 full.2 i j k).1
    have a := full.1
    have b := full.2
    by_cases hr : 0 ≤ r <;>
      norm_num [pathValue,full,h,bill,hr,a,show r < B-1 by linarith,
        show A ≤ r+5 by linarith, show r+5 < B-1 by linarith]
  have nn (p : Prop) [Decidable p] (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (if p then x else 0) := by
    split <;> simp [hx]
  have hn : 0 ≤ (if 0 ≤ r then (3 : ℝ) else 1) := by split <;> norm_num
  have first : 0 ≤
      (if A ≤ r ∧ r < B - 1 ∧ ¬ i then (if 0 ≤ r then (3 : ℝ) else 1) else 0) +
      (if A ≤ r + 1 ∧ r + 1 < B - 4 ∧ i ∧ ¬ j then 4 else 0) +
      (if A ≤ r + 5 ∧ r + 5 < B - 1 ∧ j then 2 else 0) :=
    add_nonneg (add_nonneg (nn _ _ hn) (nn _ 4 (by norm_num))) (nn _ 2 (by norm_num))
  unfold pathValue bill
  rw [ite_eq_right full, add_assoc _ (if A ≤ r ∧ r < B - 1 ∧ ¬ k then _ else _)]
  apply add_le_add first
  by_cases h : r ∈ Ico A (B-2)
  · have a := h.1
    have b := h.2
    rw [ite_eq_left h]
    by_cases hk : k <;> norm_num [a,hk, show r < B-1 by linarith,
      show A ≤ r+1 by linarith,show r+1 < B-1 by linarith]
  · rw [ite_eq_right h]
    exact add_nonneg (nn _ 1 (by norm_num)) (nn _ 2 (by norm_num))

theorem planGroups (A B r : ℝ) :
    twoPaths.grouped A B (pathPlan A B) offsets r = pathValue A B r := by
  have valid : twoPaths.valid (pathPlan A B) :=
    groupsValid _ _ _ (measurableSet_Ici.inter (measurableSet_Ici.union measurableSet_Ici))
      (measurableSet_Ici.inter (measurableSet_Ici.union measurableSet_Ici))
      (measurableSet_Ici.inter measurableSet_Ici)
  rw [pathBill _ _ _ _ valid]
  change bill A B r (A ≤ r+1-1 ∧ (0 ≤ r+1-1 ∨ B-6 ≤ r+1-1))
    (A ≤ r+5-5 ∧ (0 ≤ r+5-5 ∨ B-6 ≤ r+5-5))
    (A ≤ r+1-1 ∧ B-2 ≤ r+1-1) = _
  simp only [bill,pathValue,mem_Ico,add_sub_cancel_right]
  by_cases a : A ≤ r
  · have h : A ≤ r+5 := by linarith
    have g : A ≤ r+1 := by linarith
    have u : r+5 < B-1 ↔ r < B-6 := by constructor <;> intro <;> linarith
    have v : r+1 < B-1 ↔ r < B-2 := by constructor <;> intro <;> linarith
    by_cases b : r < B-6
    · by_cases t : 0 ≤ r <;> simp [a,b,t,h,g,u,v,not_le.mpr b,
        show r < B-1 by linarith,show r < B-2 by linarith,show ¬ B-2 ≤ r by linarith]
    · by_cases c : r < B-2
      · simp [a,h,g,u,v,b,le_of_not_gt b,c,not_le.mpr c,show r < B-1 by linarith]
      · simp [a,h,g,u,v,b,le_of_not_gt b,c,le_of_not_gt c]
  · simp [a]

theorem pathMinimum (A B : ℝ) :
    twoPaths.minimum A B (pathPlan A B) ∧
      twoPaths.cost A B (pathPlan A B) = ∫ r, pathValue A B r := by
  have valid : twoPaths.valid (pathPlan A B) :=
    groupsValid _ _ _ (measurableSet_Ici.inter (measurableSet_Ici.union measurableSet_Ici))
      (measurableSet_Ici.inter (measurableSet_Ici.union measurableSet_Ici))
      (measurableSet_Ici.inter measurableSet_Ici)
  obtain ⟨ix,ex⟩ := groupCost _ A B _ valid offsets
  refine ⟨⟨valid,fun Y hy => ?_⟩,?_⟩
  · obtain ⟨iy,ey⟩ := groupCost _ A B Y hy offsets
    rw [← ex,← ey]
    apply integral_mono ix iy
    intro r
    rw [planGroups,pathBill _ _ _ _ hy]
    exact bestBill _ _ _ _ _ _
  · rw [← ex]
    simp_rw [planGroups]

end DynamicFlows
end
end
