/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Paths

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

theorem completeGroups (A B : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.minimum A B X) :
    ∀ᵐ r : ℝ, r ∈ Ico A (B-6) →
      (r+1 ∈ X 1 ↔ 0 ≤ r) ∧ (r+5 ∈ X 2 ↔ 0 ≤ r) ∧ r+1 ∉ X 3 := by
  let D := Ico A (B-6)
  let U := (D ∩ Ici 0) ∪ ({r | r+1 ∈ X 1} \ D)
  let V := (D ∩ Ici 0) ∪ ({r | r+5 ∈ X 2} \ D)
  let W := {r | r+1 ∈ X 3} \ D
  have md : MeasurableSet D := measurableSet_Ico
  have step (r : ℝ) : bill A B r (r ∈ U) (r ∈ V) (r ∈ W) ≤
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3) := by
    by_cases h : r ∈ D
    · simpa [U,V,W,h] using
        (completeBill A B r h.1 h.2 (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3)).1
    · simp [U,V,W,h]
  have meas (d : ℝ) (v : Fin 5) : MeasurableSet {r | r+d ∈ X v} :=
    (measurable_id.add_const d) (hx.1.1 v)
  have eq := billComparison A B X hx U V W
    ((md.inter measurableSet_Ici).union ((meas 1 1).diff md))
    ((md.inter measurableSet_Ici).union ((meas 5 2).diff md)) ((meas 1 3).diff md) step
  filter_upwards [eq] with r hr h
  have hd : r ∈ D := h
  apply (completeBill A B r h.1 h.2 _ _ _).2
  simpa [U,V,W,hd] using hr

/-- On the two-path network and a window of length at least two, every optimum
has the intermediate vertex of the second path inside at almost every time of
the final unit. There that vertex has an incoming arc but no outgoing arc. -/
theorem lastGroups (A B : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.minimum A B X)
    (len : A ≤ B - 2) :
    ∀ᵐ r : ℝ, r ∈ Ico (B-2) (B-1) → r+1 ∈ X 3 := by
  let D := Ico (B-2) (B-1)
  let W := D ∪ {r | r+1 ∈ X 3}
  have last (r : ℝ) (h : r ∈ D) (i j k : Prop) :
      bill A B r i j True ≤ bill A B r i j k ∧
      (bill A B r i j True = bill A B r i j k → k) := by
    have ha := len.trans h.1
    have hb := h.2
    have hc : ¬ r + 1 < B - 1 := by linarith [h.1]
    by_cases hk : k <;> simp [bill, ha, hb, hc, hk]
  have step (r : ℝ) : bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r ∈ W) ≤
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3) := by
    by_cases h : r ∈ D
    · simpa [W,h] using (last r h (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3)).1
    · simp [W,h]
  have meas (d : ℝ) (v : Fin 5) : MeasurableSet {r | r+d ∈ X v} :=
    (measurable_id.add_const d) (hx.1.1 v)
  have eq := billComparison A B X hx _ _ W (meas 1 1) (meas 5 2)
    (measurableSet_Ico.union (meas 1 3)) step
  filter_upwards [eq] with r hr h
  have hd : r ∈ D := h
  apply (last r hd (r+1 ∈ X 1) (r+5 ∈ X 2) _).2
  simpa [W,hd] using hr

theorem sampleInterval (a b : ℝ) (lt : a < b) (P : ℝ → Prop) (hp : ∀ᵐ r, P r) :
    ∃ r ∈ Ico a b, P r := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
  · rw [Real.volume_Ico]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne'
  · exact ae_restrict_of_ae hp

/-- On the two-path network, agreement with just one sufficiently extended
optimum already rules out fresh boundaries. The same samples witness the two
tail constraints. -/
theorem noFreshWindow (a b l u A B : ℝ) (X Y : Fin 5 → Set ℝ)
    (left : l ≤ min a (-10)) (right : max b 10 + 6 ≤ u)
    (ha : A ≤ l) (hb : u ≤ B) (tails : twoPaths.tails X a b)
    : ¬ (twoPaths.minimum a b X ∧ twoPaths.minimum A B Y ∧ twoPaths.agree X Y l u) := by
  rintro ⟨small,large,eq⟩
  have hl := left.trans (min_le_right _ _)
  have hu : 16 ≤ u := by linarith [le_max_right b (10 : ℝ)]
  have hub : b + 6 ≤ u := by linarith [le_max_left b (10 : ℝ)]
  have good := completeGroups A B Y large
  obtain ⟨p,⟨pl,pu⟩,ph⟩ := sampleInterval (-1) 0 (by norm_num) _ good
  obtain ⟨q,⟨ql,qu⟩,qh⟩ := sampleInterval 0 1 (by norm_num) _ good
  obtain ⟨pi,pj,_⟩ := ph ⟨by linarith, by linarith⟩
  obtain ⟨qi,qj,_⟩ := qh ⟨by linarith, by linarith⟩
  have ea (v : Fin 5) (d : ℝ) (dl : 1 ≤ d) (du : d ≤ 5) :
      (p+d ∈ X v ↔ p+d ∈ Y v) ∧ (q+d ∈ X v ↔ q+d ∈ Y v) :=
    ⟨eq v _ ⟨by linarith, by linarith⟩, eq v _ ⟨by linarith, by linarith⟩⟩
  have ax : a ≤ q + 1 := by
    by_contra! bad
    obtain ⟨ep,eq'⟩ := ea 1 1 le_rfl (by norm_num)
    have e := (tails (1 : Fin 5)).1 (p+1) (by linarith) (q+1) bad
    exact pu.not_ge (pi.mp (ep.mp (e.mpr (eq'.mpr (qi.mpr ql)))))
  have bx : p + 5 < b := by
    by_contra! bad
    obtain ⟨ep,eq'⟩ := ea 2 5 (by norm_num) le_rfl
    have e := (tails (2 : Fin 5)).2 (p+5) bad (q+5) (by linarith)
    exact pu.not_ge (pj.mp (ep.mp (e.mpr (eq'.mpr (qj.mpr ql)))))
  have last := lastGroups a b X small (by linarith)
  obtain ⟨r,hr,hrg,hrl⟩ := sampleInterval (b-2) (b-1) (by linarith) _ (good.and last)
  have rr := hr.1
  have ru := hr.2
  have out := (hrg ⟨by linarith, by linarith⟩).2.2
  exact out ((eq (3 : Fin 5) _ ⟨by linarith, by linarith⟩).mp (hrl hr))

/-- The two internally vertex-disjoint paths refute existence with fresh finite boundaries. -/
theorem freshImpossible : freshClaim := by
  rintro ⟨X,a,b,_,tails,small,extend⟩
  obtain ⟨A,B,ha,hb,_,Y,large,eq⟩ :=
    extend (min a (-10)) (max b 10 + 6) (min_le_left _ _) (by linarith [le_max_left b (10 : ℝ)])
  exact noFreshWindow a b _ _ A B X Y le_rfl le_rfl ha hb tails ⟨small,large,eq⟩

end DynamicFlows
end
end
