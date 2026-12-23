/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Window
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- Group the five arcs by path departure from the source. -/
def offsets : Fin twoPaths.m → ℝ := ![0,1,5,0,1]

def bill (A B r : ℝ) (i j k : Prop) : ℝ :=
  (if A ≤ r ∧ r < B - 1 ∧ ¬ i then (if 0 ≤ r then 3 else 1) else 0) +
  (if A ≤ r + 1 ∧ r + 1 < B - 4 ∧ i ∧ ¬ j then 4 else 0) +
  (if A ≤ r + 5 ∧ r + 5 < B - 1 ∧ j then 2 else 0) +
  (if A ≤ r ∧ r < B - 1 ∧ ¬ k then 1 else 0) +
  (if A ≤ r + 1 ∧ r + 1 < B - 1 ∧ k then 2 else 0)

set_option maxHeartbeats 800000 in
theorem pathBill (A B r : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.valid X) :
    twoPaths.grouped A B X offsets r =
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3) := by
  have hs : X 0 = univ := hx.2.1
  have ht : X 4 = ∅ := hx.2.2
  have h5 : (1 : ℝ) + 4 = 5 := by linarith
  change (∑ e : Fin 5, twoPaths.window A B X e (r + offsets e)) = _
  simp [Fin.sum_univ_succ, Net.window, Net.charge, Net.rate, offsets, twoPaths,
    indicator, hs, ht, h5, bill, ← ite_and, and_assoc, add_assoc]

/-- Reconstruct a cut from three measurable sets in source departure coordinates. -/
def fromGroups (U V W : Set ℝ) : Cut twoPaths :=
  ![univ, {t | t - 1 ∈ U}, {t | t - 5 ∈ V}, {t | t - 1 ∈ W}, ∅]

/-- At source departures `r ≥ A`, choose 11 on the first path if `0 ≤ r`, when
the new rate applies, or if `B - 6 ≤ r`, when its last arc no longer fits, and
choose 1 on the second path if `B - 2 ≤ r`. All other bits are 0. -/
def pathPlan (A B : ℝ) : Cut twoPaths :=
  let U := Ici A ∩ (Ici 0 ∪ Ici (B-6))
  fromGroups U U (Ici A ∩ Ici (B-2))

def pathValue (A B r : ℝ) : ℝ :=
  (if r ∈ Ico A (B-6) then (if 0 ≤ r then 2 else 1) else 0) +
  (if r ∈ Ico A (B-2) then 1 else 0)

theorem groupsValid (U V W : Set ℝ) (hu : MeasurableSet U)
    (hv : MeasurableSet V) (hw : MeasurableSet W) :
    twoPaths.valid (fromGroups U V W) := by
  refine ⟨?_,rfl,rfl⟩
  intro e
  change Fin 5 at e
  fin_cases e
  · exact MeasurableSet.univ
  · exact (measurable_id.sub_const (1 : ℝ)) hu
  · exact (measurable_id.sub_const (5 : ℝ)) hv
  · exact (measurable_id.sub_const (1 : ℝ)) hw
  · exact MeasurableSet.empty

theorem billComparison (A B : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.minimum A B X)
    (U V W : Set ℝ) (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W)
    (le : ∀ r, bill A B r (r ∈ U) (r ∈ V) (r ∈ W) ≤
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3)) :
    ∀ᵐ r : ℝ, bill A B r (r ∈ U) (r ∈ V) (r ∈ W) =
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3) := by
  have hy := groupsValid U V W hu hv hw
  have eq (r : ℝ) : twoPaths.grouped A B (fromGroups U V W) offsets r =
      bill A B r (r ∈ U) (r ∈ V) (r ∈ W) := by
    rw [pathBill _ _ _ _ hy]
    simp [fromGroups]
  have aux (r : ℝ) : twoPaths.grouped A B (fromGroups U V W) offsets r ≤
      twoPaths.grouped A B X offsets r := by
    rw [eq, pathBill _ _ _ _ hx.1]
    exact le r
  filter_upwards [optimalGroups _ _ _ _ _ hx hy offsets aux] with r hr
  rwa [eq, pathBill _ _ _ _ hx.1] at hr

/-- On the two-path network all complete groups have a unique cheapest
triple. -/
theorem completeBill (A B r : ℝ) (ha : A ≤ r) (hb : r < B - 6) (i j k : Prop) :
    bill A B r (0 ≤ r) (0 ≤ r) False ≤ bill A B r i j k ∧
    (bill A B r (0 ≤ r) (0 ≤ r) False = bill A B r i j k →
      (i ↔ 0 ≤ r) ∧ (j ↔ 0 ≤ r) ∧ ¬ k) := by
  have h1 : r < B - 1 := by linarith
  have h2 : A ≤ r + 1 := by linarith
  have h3 : r + 1 < B - 4 := by linarith
  have h4 : A ≤ r + 5 := by linarith
  have h5 : r + 5 < B - 1 := by linarith
  have h6 : r + 1 < B - 1 := by linarith
  simp only [bill, ha, h1, h2, h3, h4, h5, h6, true_and]
  by_cases hi : i <;> by_cases hj : j <;> by_cases hk : k <;> by_cases hr : 0 ≤ r <;>
    norm_num [hi, hj, hk, hr]

end DynamicFlows
end
end
