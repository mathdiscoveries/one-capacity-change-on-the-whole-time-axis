/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Window

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

def splice (N : Net) (Y W : Cut N) (a b : ℝ) : Cut N :=
  fun v => (Y v ∩ Ico a b) ∪ (W v \ Ico a b)

theorem spliceValid (N : Net) (Y W : Cut N) (a b : ℝ)
    (hy : N.valid Y) (hw : N.valid W) : N.valid (splice N Y W a b) := by
  refine ⟨fun v => ((hy.1 v).inter measurableSet_Ico).union
    ((hw.1 v).diff measurableSet_Ico),?_,?_⟩
  · ext r
    simp [splice,hy.2.1,hw.2.1]
  · simp [splice,hy.2.2,hw.2.2]

theorem chargeCongr (N : Net) (X Y : Cut N) (e : Fin N.m) (r : ℝ)
    (hs : r ∈ X (N.src e) ↔ r ∈ Y (N.src e))
    (ht : r + N.delay e ∈ X (N.dst e) ↔ r + N.delay e ∈ Y (N.dst e)) :
    N.charge X e r = N.charge Y e r := by
  simp [Net.charge, indicator,hs,ht]

/-- For an arc of delay at most M, an edit on [a,b) affects departures back to
a-M. Both ends of every affected arc lie in the agreement interval [a-M,b+M),
including for zero delays. That interval lies inside the window. -/
theorem spliceCharge (N : Net) (X Y W : Cut N) (a b M A B : ℝ)
    (outside : ∀ v, ∀ r ∉ Ico a b, (r ∈ Y v ↔ r ∈ X v))
    (eq : N.agree X W (a-M) (b+M)) (left : A ≤ a-M) (right : b+M ≤ B)
    (e : Fin N.m) (bound : (N.delay e : ℝ) ≤ M) (r : ℝ) :
    N.window A B (splice N Y W a b) e r - N.window A B W e r =
      N.charge Y e r - N.charge X e r := by
  have hd : (0 : ℝ) ≤ N.delay e := by exact_mod_cast N.delayNonneg e
  have keep (v : Fin N.n) (u : ℝ) (hu : u ∉ Ico a b) :
      u ∈ splice N Y W a b v ↔ u ∈ W v := by simp [splice,hu]
  have edit (v : Fin N.n) (u : ℝ) (hu : u ∈ Ico (a-M) (b+M)) :
      u ∈ splice N Y W a b v ↔ u ∈ Y v := by
    by_cases h : u ∈ Ico a b
    · simp [splice,h]
    · exact (keep v u h).trans ((eq v u hu).symm.trans (outside v u h).symm)
  unfold Net.window
  by_cases h : r ∈ Ico (a-M) b
  · obtain ⟨hl,hr⟩ := h
    have good : r ∈ Ico A (B - N.delay e) := ⟨by linarith, by linarith⟩
    have hs : r ∈ Ico (a-M) (b+M) := ⟨hl,by linarith⟩
    have ht : r + N.delay e ∈ Ico (a-M) (b+M) := ⟨by linarith,by linarith⟩
    rw [indicator_of_mem good, indicator_of_mem good,
      chargeCongr N _ Y e r (edit _ _ hs) (edit _ _ ht),
      chargeCongr N X W e r (eq _ _ hs) (eq _ _ ht)]
  · have hs : r ∉ Ico a b := fun g => h ⟨by linarith [g.1],g.2⟩
    have ht : r + N.delay e ∉ Ico a b :=
      fun g => h ⟨by linarith [g.1],by linarith [g.2]⟩
    simp only [indicator, chargeCongr N _ W e r (keep _ _ hs) (keep _ _ ht),
      chargeCongr N Y X e r (outside _ _ hs) (outside _ _ ht), sub_self]
    split <;> exact sub_self _

/-- Forget the affine value. An interval with reversed or equal endpoints
is empty, so agreement follows by restricting a larger interval. -/
theorem extensionPadded (N : Net) (X : Cut N) (c : ℚ) (ext : N.extension X c) :
    N.padded X := by
  obtain ⟨_,_,_,_,extend⟩ := ext
  intro a b
  obtain ⟨R,_,_,_,pad⟩ := extend a (max a b + 1) (by linarith [le_max_left a b])
  refine ⟨R, fun A B ha hb => ?_⟩
  obtain ⟨Y,hy,eq,_⟩ := pad A B ha hb
  exact ⟨Y,hy,fun v t ht => eq v t ⟨ht.1, by linarith [ht.2,le_max_right a b]⟩⟩

/-- The agreement guarantee alone suffices for stability. -/
theorem paddedStable (N : Net) (X : Cut N) (ext : N.padded X) :
    N.stable X := by
  intro Y hy edit
  obtain ⟨a,b,ab,outside⟩ := edit
  let M := ∑ e, (N.delay e : ℝ)
  have nn (e : Fin N.m) (_ : e ∈ Finset.univ) : (0 : ℝ) ≤ N.delay e :=
    by exact_mod_cast N.delayNonneg e
  have m : 0 ≤ M := Finset.sum_nonneg nn
  obtain ⟨r,pad⟩ := ext (a-M) (b+M)
  let R := max r (max (M-a) (b+M))
  have rr : r ≤ R := le_max_left _ _
  have le : max (M-a) (b+M) ≤ R := le_max_right _ _
  have hr : -R ≤ a-M := by linarith [(le_max_left (M-a) (b+M)).trans le]
  have hb : b+M ≤ R := (le_max_right _ _).trans le
  obtain ⟨W,hw,eq⟩ := pad (-R) R (neg_le_neg rr) rr
  let Z := splice N Y W a b
  have hz := spliceValid N Y W a b hy hw.1
  let zero : Fin N.m → ℝ := fun _ => 0
  obtain ⟨iz,ez⟩ := groupCost N (-R) R Z hz zero
  obtain ⟨iw,ew⟩ := groupCost N (-R) R W hw.1 zero
  have same : (fun r => ∑ e, (N.charge Y e r - N.charge X e r)) =
      (fun r => N.grouped (-R) R Z zero r - N.grouped (-R) R W zero r) := by
    funext r
    simp only [Net.grouped,zero,add_zero,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    exact (spliceCharge N X Y W a b M (-R) R outside eq hr hb e
      (Finset.single_le_sum nn he) r).symm
  dsimp only
  rw [same]
  refine ⟨iz.sub iw, ?_⟩
  rw [integral_sub iz iw, ez, ew]
  exact sub_nonneg.mpr (hw.2 Z hz)

/-- Every cut admitting the stated finite extensions is stable
under every bounded measurable edit, with the full departure cost counted. -/
theorem extensionStable (N : Net) (X : Cut N) (c : ℚ) (ext : N.extension X c) :
    N.stable X := by
  exact paddedStable N X (extensionPadded N X c ext)

end DynamicFlows
end
end
