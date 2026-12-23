/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Nested

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

def slice (N : Net) (X : Cut N) (r : ℝ) : SourceSide N :=
  Finset.univ.filter (fun v => r ∈ X v)

theorem instantDensity (N : Net) (hd : ∀ e, N.delay e = 0) (A B r : ℝ)
    (X : Cut N) : N.grouped A B X (fun _ => 0) r =
      if r ∈ Ico A B then
        (N.staticCost (decide ((N.z : ℝ) ≤ r)) (slice N X r) : ℝ) else 0 := by
  by_cases h : r ∈ Ico A B
  · simp only [h,ite_true,Net.grouped,Net.staticCost,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp [Net.window,Net.charge,hd,indicator,Net.rate,h,slice,ite_and]
    split_ifs <;> simp_all
  · simp [Net.grouped, Net.window, hd, indicator, h]

theorem instantMinimum (N : Net) (hd : ∀ e, N.delay e = 0) (L H : SourceSide N)
    (lo : N.opt (N.cap N.changed) L) (hi : N.opt N.newCap H) (A B : ℝ) :
    N.minimum A B (instant N L H) := by
  have hx := (instantValid N L H lo.1 hi.1).1
  refine ⟨hx, fun Y hy => ?_⟩
  obtain ⟨ix,ex⟩ := groupCost N A B _ hx (fun _ => 0)
  obtain ⟨iy,ey⟩ := groupCost N A B Y hy (fun _ => 0)
  rw [← ex,← ey]
  apply integral_mono ix iy
  intro r
  have sy : N.admissible (slice N Y r) := by simp [Net.admissible,slice,hy.2.1,hy.2.2]
  have sx : slice N (instant N L H) r = if (N.z : ℝ) ≤ r then H else L := by
    ext v
    simp [slice,instantMem]
  rw [instantDensity N hd, instantDensity N hd, sx]
  split
  · by_cases h : (N.z : ℝ) ≤ r
    · have v := hi.2 _ sy
      rw [finalRate, finalRate] at v
      simpa [h] using v
    · have v := lo.2 _ sy
      rw [originalRate, originalRate] at v
      simpa [h] using v
  · exact le_rfl

theorem instantCost (N : Net) (hd : ∀ e, N.delay e = 0) (L H : SourceSide N)
    (lo : N.admissible L) (hi : N.admissible H) (A B : ℝ)
    (ha : A ≤ (N.z : ℝ)) (hb : (N.z : ℝ) ≤ B) :
    N.cost A B (instant N L H) =
      ((N.z : ℝ) - A) * N.staticCost false L + (B - N.z) * N.staticCost true H := by
  let f := (Ico A (N.z : ℝ)).indicator (fun _ => (N.staticCost false L : ℝ))
  let g := (Ico (N.z : ℝ) B).indicator (fun _ => (N.staticCost true H : ℝ))
  have fi : Integrable f := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have gi : Integrable g := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have eq : N.grouped A B (instant N L H) (fun _ => 0) = fun r => f r + g r := by
    funext r
    have sx : slice N (instant N L H) r = if (N.z : ℝ) ≤ r then H else L := by
      ext v
      simp [slice,instantMem]
    rw [instantDensity N hd, sx]
    by_cases h : (N.z : ℝ) ≤ r
    · simp [f,g,indicator,h,ha.trans h,not_lt.mpr h]
    · simp [f,g,indicator,h,lt_of_not_ge h,(lt_of_not_ge h).trans_le hb]
  rw [← (groupCost N A B _ (instantValid N L H lo hi).1 (fun _ => 0)).2,
    eq, integral_add fi gi]
  unfold f g
  rw [integral_indicator_const _ measurableSet_Ico,integral_indicator_const _ measurableSet_Ico]
  simp [Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr ha),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hb)]

theorem instantExtension (N : Net) (hd : ∀ e, N.delay e = 0) (L H : SourceSide N)
    (lo : N.opt (N.cap N.changed) L) (hi : N.opt N.newCap H) :
    N.extension (instant N L H) 0 := by
  refine ⟨N.staticCost false L,N.staticCost true H,
    ⟨⟨L,lo.1.1,lo.1.2,rfl⟩,fun T ts tt => ?_⟩,
    ⟨⟨H,hi.1.1,hi.1.2,rfl⟩,fun T ts tt => ?_⟩,?_⟩
  · simpa only [originalRate] using lo.2 T ⟨ts,tt⟩
  · simpa only [finalRate] using hi.2 T ⟨ts,tt⟩
  intro a b _
  let R := |a| + |b| + |(N.z : ℝ)| + 1
  have aux : 0 < R ∧ -R < a ∧ b < R ∧ -R ≤ (N.z : ℝ) ∧ (N.z : ℝ) ≤ R := by
    unfold R
    have := abs_nonneg a
    have := abs_nonneg b
    have := abs_nonneg (N.z : ℝ)
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith [neg_le_abs a,le_abs_self b,neg_le_abs (N.z : ℝ),le_abs_self (N.z : ℝ)]
  obtain ⟨pos,left,right,l,u⟩ := aux
  refine ⟨R,pos,left,right,fun A B ha hb => ⟨_,instantMinimum N hd L H lo hi A B,
    fun _ _ _ => Iff.rfl,?_⟩⟩
  simpa using instantCost N hd L H lo.1 hi.1 A B (ha.trans l) (u.trans hb)

/-- Zero delays, either sign of the capacity change. The rational intercept
is zero and the same assignment optimizes every finite window. -/
theorem zeroDelaySolution (N : Net) (hd : ∀ e, N.delay e = 0) :
    ∃ σ : Fin N.n → Side, uniformDirection σ ∧
      let X := fun v => (σ v).times
      N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧
        N.stable X ∧ N.extension X 0 ∧ ∀ A B : ℝ, N.minimum A B X := by
  obtain ⟨L,H,lo,hi,sub⟩ := nestedSides N
  obtain ⟨ok,tails⟩ := instantValid N L H lo.1 hi.1
  have ext := instantExtension N hd L H lo hi
  exact ⟨schedule N L H,scheduleDirection N L H sub,ok,
    ⟨_,_,sub_lt_self _ zero_lt_one,tails⟩,extensionStable N _ _ ext,ext,
    instantMinimum N hd L H lo hi⟩

end DynamicFlows
end
end
