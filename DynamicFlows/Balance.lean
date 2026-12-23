/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Transition
public import Mathlib.Algebra.Order.Group.MinMax

/-! One intermediate rate balances both static problems, whether the changed
rate rises or falls. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net}

/-- The changed arc leaves the source side S. -/
def Net.cut (N : Net) (S : SourceSide N) : Prop :=
  N.src N.changed ∈ S ∧ N.dst N.changed ∉ S

theorem rateCut (p r : ℚ) (S : SourceSide N) :
    N.atRate p S = N.atRate r S + if N.cut S then p - r else 0 := by
  have h := rateDifference N S p r
  unfold Net.cut
  by_cases c : N.src N.changed ∈ S ∧ N.dst N.changed ∉ S
  · rw [ite_eq_left c] at h ⊢
    linarith
  · rw [ite_eq_right c] at h ⊢
    linarith

theorem minOpt {r v : ℚ} : ((∃ S, N.admissible S ∧ N.atRate r S = v) ∧
    ∀ S, N.admissible S → v ≤ N.atRate r S) ↔ ∃ S, N.opt r S ∧ N.atRate r S = v := by
  constructor
  · rintro ⟨⟨S, a, rfl⟩, h⟩
    exact ⟨S, ⟨a, h⟩, rfl⟩
  · rintro ⟨S, o, rfl⟩
    exact ⟨⟨S, o.1, rfl⟩, o.2⟩

/-- The balancing rate, for either sign of the change. Both static optima
are the common value m corrected by the forced use of the changed arc. -/
theorem balance (N : Net) {lo hi : ℚ}
    (hl : ∃ S, N.opt (N.cap N.changed) S ∧ N.atRate (N.cap N.changed) S = lo)
    (hh : ∃ S, N.opt N.newCap S ∧ N.atRate N.newCap S = hi) :
    let q := min (N.cap N.changed) N.newCap + |hi - lo|
    let m := max lo hi
    min (N.cap N.changed) N.newCap ≤ q ∧ q ≤ max (N.cap N.changed) N.newCap ∧
      (∀ S, N.admissible S → m ≤ N.atRate q S) ∧
      lo = m + min 0 (N.cap N.changed - q) ∧ hi = m + min 0 (N.newCap - q) := by
  obtain ⟨A, ⟨aa, al⟩, ea⟩ := hl
  obtain ⟨B, ⟨ab, bh⟩, eb⟩ := hh
  intro q m
  rcases le_total (N.cap N.changed) N.newCap with c | c
  · have g : lo ≤ hi := by
      have := al B ab
      have := rateCut (N.cap N.changed) N.newCap B
      split at this <;> linarith
    have g' : hi - lo ≤ N.newCap - N.cap N.changed := by
      have := bh A aa
      have := rateCut N.newCap (N.cap N.changed) A
      split at this <;> linarith
    have eq : q = N.cap N.changed + (hi - lo) := by
      unfold q; rw [min_eq_left c, abs_of_nonneg (by linarith)]
    have em : m = hi := max_eq_right g
    rw [eq, em, min_eq_left c, max_eq_right c, min_eq_right (by linarith : _ ≤ (0 : ℚ)),
      min_eq_left (by linarith : (0 : ℚ) ≤ _)]
    refine ⟨by linarith, by linarith, fun S a => ?_, by ring, by ring⟩
    have := al S a
    have := bh S a
    have x := rateCut (N.cap N.changed + (hi - lo)) (N.cap N.changed) S
    have y := rateCut (N.cap N.changed + (hi - lo)) N.newCap S
    split at x <;> split at y <;> first | contradiction | linarith
  · have g : hi ≤ lo := by
      have := bh A aa
      have := rateCut N.newCap (N.cap N.changed) A
      split at this <;> linarith
    have g' : lo - hi ≤ N.cap N.changed - N.newCap := by
      have := al B ab
      have := rateCut (N.cap N.changed) N.newCap B
      split at this <;> linarith
    have eq : q = N.newCap + (lo - hi) := by
      unfold q; rw [min_eq_right c, abs_of_nonpos (by linarith)]; ring
    have em : m = lo := max_eq_left g
    rw [eq, em, min_eq_right c, max_eq_left c, min_eq_left (by linarith : (0 : ℚ) ≤ _),
      min_eq_right (by linarith : _ ≤ (0 : ℚ))]
    refine ⟨by linarith, by linarith, fun S a => ?_, by ring, by ring⟩
    have := al S a
    have := bh S a
    have x := rateCut (N.newCap + (lo - hi)) (N.cap N.changed) S
    have y := rateCut (N.newCap + (lo - hi)) N.newCap S
    split at x <;> split at y <;> first | contradiction | linarith

/-- Use of the changed arc is forced when its rate is on the cheap side. -/
def fits (q r : ℚ) (c : Prop) : Prop := (r < q → c) ∧ (q < r → ¬ c)

theorem fitsSum {q r : ℚ} (c : Prop) :
    min 0 (r - q) ≤ (if c then r - q else 0) ∧
      ((if c then r - q else 0) = min 0 (r - q) ↔ fits q r c) := by
  unfold fits
  rcases lt_trichotomy r q with h | h | h
  · rw [min_eq_right (by linarith)]
    by_cases hc : c
    · simp [hc, h.le]
    · simp only [hc, ite_false, h, not_false_iff, implies_true, and_true]
      exact ⟨by linarith, fun e => by linarith, fun f => by simp at f⟩
  · subst h
    simp
  · rw [min_eq_left (by linarith)]
    by_cases hc : c
    · simp only [hc, ite_true, h, implies_true, true_and, not_true, imp_false]
      exact ⟨by linarith, fun e => by linarith, fun f => by simp at f⟩
    · simp [hc, h.le]

/-- The rates, values and extreme sides used by the middle interval. -/
structure Balanced (N : Net) (q m lo hi : ℚ) (L H : SourceSide N) : Prop where
  nonneg : 0 ≤ q
  below : min (N.cap N.changed) N.newCap ≤ q
  above : q ≤ max (N.cap N.changed) N.newCap
  bound : ∀ S, N.admissible S → m ≤ N.atRate q S
  loEq : lo = m + min 0 (N.cap N.changed - q)
  hiEq : hi = m + min 0 (N.newCap - q)
  optL : N.opt (N.cap N.changed) L
  optH : N.opt N.newCap H
  valL : N.atRate (N.cap N.changed) L = lo
  valH : N.atRate N.newCap H = hi
  least : ∀ S, N.opt (N.cap N.changed) S → L ⊆ S
  greatest : ∀ S, N.opt N.newCap S → S ⊆ H

/-- Every network has balanced data for its two static problems. -/
theorem balancedExists (N : Net) : ∃ q m lo hi L H, Balanced N q m lo hi L H := by
  obtain ⟨L, _, ol, _, hl⟩ := extremeMinima N _ (N.capNonneg N.changed)
  obtain ⟨_, H, _, oh, hh⟩ := extremeMinima N _ N.newNonneg
  obtain ⟨a, b, c, d, e⟩ := balance N ⟨L, ol, rfl⟩ ⟨H, oh, rfl⟩
  exact ⟨_, _, _, _, L, H, ⟨(le_min (N.capNonneg _) N.newNonneg).trans a, a, b, c, d, e, ol, oh,
    rfl, rfl, fun S s => (hl S s).1, fun S s => (hh S s).2⟩⟩

theorem optFits {q m r v : ℚ} (bound : ∀ S, N.admissible S → m ≤ N.atRate q S)
    (eq : v = m + min 0 (r - q)) (hv : ∃ S, N.opt r S ∧ N.atRate r S = v)
    (S : SourceSide N) :
    N.opt r S ↔ N.admissible S ∧ N.atRate q S = m ∧ fits q r (N.cut S) := by
  obtain ⟨T, ot, et⟩ := hv
  have key := rateCut r q S
  have f := fitsSum (q := q) (r := r) (N.cut S)
  constructor
  · intro o
    have b := bound S o.1
    have e : N.atRate r S ≤ v := et ▸ o.2 T ot.1
    exact ⟨o.1, by linarith [f.1], f.2.mp (by linarith [f.1])⟩
  · rintro ⟨a, e, g⟩
    refine ⟨a, fun U hu => ?_⟩
    have := ot.2 U hu
    have := f.2.mpr g
    linarith

namespace Balanced

variable {q m lo hi : ℚ} {L H : SourceSide N}

theorem low (b : Balanced N q m lo hi L H) (S : SourceSide N) :
    N.opt (N.cap N.changed) S ↔
      N.admissible S ∧ N.atRate q S = m ∧ fits q (N.cap N.changed) (N.cut S) :=
  optFits b.bound b.loEq ⟨L, b.optL, b.valL⟩ S

theorem high (b : Balanced N q m lo hi L H) (S : SourceSide N) :
    N.opt N.newCap S ↔ N.admissible S ∧ N.atRate q S = m ∧ fits q N.newCap (N.cut S) :=
  optFits b.bound b.hiEq ⟨H, b.optH, b.valH⟩ S

theorem atL (b : Balanced N q m lo hi L H) : N.atRate q L = m := ((b.low L).mp b.optL).2.1
theorem atH (b : Balanced N q m lo hi L H) : N.atRate q H = m := ((b.high H).mp b.optH).2.1

theorem optAt (b : Balanced N q m lo hi L H) {S : SourceSide N} (a : N.admissible S)
    (e : N.atRate q S = m) : N.opt q S := ⟨a, fun T t => e ▸ b.bound T t⟩

theorem meetJoin (b : Balanced N q m lo hi L H) :
    N.admissible (L ∩ H) ∧ N.atRate q (L ∩ H) = m ∧
      N.admissible (L ∪ H) ∧ N.atRate q (L ∪ H) = m := by
  have x := closedMinima N q b.nonneg L H (b.optAt b.optL.1 b.atL) (b.optAt b.optH.1 b.atH)
  refine ⟨x.1.1, le_antisymm ?_ (b.bound _ x.1.1), x.2.1, le_antisymm ?_ (b.bound _ x.2.1)⟩
  · exact (x.1.2 L b.optL.1).trans b.atL.le
  · exact (x.2.2 L b.optL.1).trans b.atL.le

/-- When the low side is not contained in the high side, the balancing rate is
strictly between the two rates and the changed arc has one moving end. -/
theorem ends (b : Balanced N q m lo hi L H) (bad : ¬ L ⊆ H) :
    (N.cap N.changed < q ∧ q < N.newCap ∧ N.src N.changed ∈ L ∧ N.dst N.changed ∉ L ∧
      N.src N.changed ∉ H ∧ N.dst N.changed ∉ H) ∨
    (N.newCap < q ∧ q < N.cap N.changed ∧ N.src N.changed ∈ L ∧ N.src N.changed ∈ H ∧
      N.dst N.changed ∈ L ∧ N.dst N.changed ∉ H) := by
  obtain ⟨am, em, aj, ej⟩ := b.meetJoin
  have no : ¬ fits q (N.cap N.changed) (N.cut (L ∩ H)) := fun f =>
    bad ((b.least _ ((b.low _).mpr ⟨am, em, f⟩)).trans Finset.inter_subset_right)
  have no' : ¬ fits q N.newCap (N.cut (L ∪ H)) := fun f =>
    bad (Finset.subset_union_left.trans (b.greatest _ ((b.high _).mpr ⟨aj, ej, f⟩)))
  have fl := ((b.low L).mp b.optL).2.2
  have fh := ((b.high H).mp b.optH).2.2
  have b1 := b.below
  have b2 := b.above
  unfold fits Net.cut at *
  simp only [Finset.mem_inter, Finset.mem_union] at no no'
  rcases lt_trichotomy (N.cap N.changed) q with x | x | x <;>
    rcases lt_trichotomy N.newCap q with y | y | y
  · exact absurd (max_lt x y) (not_lt.mpr b2)
  · exact (no' ⟨fun z => absurd z (by linarith), fun z => absurd z (by linarith)⟩).elim
  · left
    have x' := x.not_gt
    have y' := y.not_gt
    simp only [x, y, x', y', true_implies, false_implies, true_and, and_true] at no no' fl fh ⊢
    tauto
  · exact (no ⟨fun z => absurd z (by linarith), fun z => absurd z (by linarith)⟩).elim
  · exact (no ⟨fun z => absurd z (by linarith), fun z => absurd z (by linarith)⟩).elim
  · exact (no ⟨fun z => absurd z (by linarith), fun z => absurd z (by linarith)⟩).elim
  · right
    have x' := x.not_gt
    have y' := y.not_gt
    simp only [x, y, x', y', true_implies, false_implies, true_and, and_true] at no no' fl fh ⊢
    tauto
  · exact (no' ⟨fun z => absurd z (by linarith), fun z => absurd z (by linarith)⟩).elim
  · exact absurd (lt_min x y) (not_lt.mpr b1)

end Balanced

end DynamicFlows
end
end
