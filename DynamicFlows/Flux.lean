/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Transition
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Int.Interval

/-! Integer-time cuts. A path assigns a set of vertices to every integer time.
An arc with nonnegative integer delay is charged when its tail is in at the
departure and its head is out at the arrival. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

/-- A source side at every integer time. -/
abbrev Path (N : Net) := ℤ → SourceSide N

/-- Static weight of an arc when the distinguished arc has rate p. -/
def Net.weight (N : Net) (p : ℚ) (e : Fin N.m) : ℚ :=
  if e = N.changed then p else N.cap e

/-- Delayed crossing cost at departure time k with the changed rate fixed at p. -/
def Net.flux (N : Net) (D : Fin N.m → ℕ) (p : ℚ) (X : Path N) (k : ℤ) : ℚ :=
  ∑ e, if N.src e ∈ X k ∧ N.dst e ∉ X (k + D e) then N.weight p e else 0

variable {N : Net} {D : Fin N.m → ℕ}

theorem weightNonneg {p : ℚ} (hp : 0 ≤ p) (e : Fin N.m) : 0 ≤ N.weight p e := by
  unfold Net.weight
  split
  · exact hp
  · exact N.capNonneg e

theorem fluxNonneg {p : ℚ} (hp : 0 ≤ p) (X : Path N) (k : ℤ) : 0 ≤ N.flux D p X k := by
  refine Finset.sum_nonneg fun e _ => ?_
  split
  · exact weightNonneg hp e
  · exact le_rfl

theorem fluxConst (p : ℚ) (S : SourceSide N) (k : ℤ) :
    N.flux D p (fun _ => S) k = N.atRate p S := by
  unfold Net.flux Net.atRate Net.weight
  exact Finset.sum_congr rfl fun e _ => by congr

theorem fluxCongr (p : ℚ) {X Y : Path N} {k : ℤ} (h : X k = Y k)
    (h' : ∀ e, X (k + D e) = Y (k + D e)) : N.flux D p X k = N.flux D p Y k := by
  unfold Net.flux
  simp only [h, h']

/-- A path that is constant from k to the last relevant arrival has static flux. -/
theorem fluxStatic (p : ℚ) {X : Path N} {k : ℤ} {S : SourceSide N} (h : X k = S)
    (h' : ∀ e, X (k + D e) = S) : N.flux D p X k = N.atRate p S :=
  (fluxCongr p (Y := fun _ => S) h h').trans (fluxConst p S k)

theorem fluxShift (p : ℚ) (X : Path N) (a k : ℤ) :
    N.flux D p (fun j => X (j - a)) k = N.flux D p X (k - a) := by
  unfold Net.flux
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [show k + (D e : ℤ) - a = k - a + D e by ring]

theorem fluxSubmodular {p : ℚ} (hp : 0 ≤ p) (X Y : Path N) (k : ℤ) :
    N.flux D p (fun j => X j ∩ Y j) k + N.flux D p (fun j => X j ∪ Y j) k ≤
      N.flux D p X k + N.flux D p Y k := by
  unfold Net.flux
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [Finset.mem_inter, Finset.mem_union]
  exact bitSort _ _ _ _ _ (weightNonneg hp e)

/-- The changed arc is crossed at departure k. -/
def Net.crosses (N : Net) (D : Fin N.m → ℕ) (X : Path N) (k : ℤ) : Prop :=
  N.src N.changed ∈ X k ∧ N.dst N.changed ∉ X (k + D N.changed)

theorem fluxRate (p r : ℚ) (X : Path N) (k : ℤ) :
    N.flux D p X k = N.flux D r X k + if N.crosses D X k then p - r else 0 := by
  rw [← sub_eq_iff_eq_add']
  unfold Net.flux
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single N.changed]
  · unfold Net.crosses
    split <;> simp [Net.weight]
  · intro e _ he
    simp [Net.weight, he]
  · simp

/-- The path is R far to the left and S far to the right. -/
def goes (X : Path N) (R S : SourceSide N) : Prop :=
  ∃ lo hi : ℤ, (∀ k < lo, X k = R) ∧ ∀ k ≥ hi, X k = S

theorem goesConst (S : SourceSide N) : goes (fun _ => S) S S :=
  ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl⟩

theorem goesMeet {X Y : Path N} {R S R' S' : SourceSide N} (h : goes X R S)
    (h' : goes Y R' S') : goes (fun k => X k ∩ Y k) (R ∩ R') (S ∩ S') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨a', b', ha', hb'⟩ := h'
  refine ⟨min a a', max b b', fun k hk => ?_, fun k hk => ?_⟩
  · simp only [ha k (hk.trans_le (min_le_left _ _)), ha' k (hk.trans_le (min_le_right _ _))]
  · simp only [hb k ((le_max_left _ _).trans hk), hb' k ((le_max_right _ _).trans hk)]

theorem goesJoin {X Y : Path N} {R S R' S' : SourceSide N} (h : goes X R S)
    (h' : goes Y R' S') : goes (fun k => X k ∪ Y k) (R ∪ R') (S ∪ S') := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨a', b', ha', hb'⟩ := h'
  refine ⟨min a a', max b b', fun k hk => ?_, fun k hk => ?_⟩
  · simp only [ha k (hk.trans_le (min_le_left _ _)), ha' k (hk.trans_le (min_le_right _ _))]
  · simp only [hb k ((le_max_left _ _).trans hk), hb' k ((le_max_right _ _).trans hk)]

theorem goesShift {X : Path N} {R S : SourceSide N} (h : goes X R S) (a : ℤ) :
    goes (fun k => X (k - a)) R S := by
  obtain ⟨lo, hi, hl, hh⟩ := h
  exact ⟨lo + a, hi + a, fun k hk => hl _ (by omega), fun k hk => hh _ (by omega)⟩

/-- A function vanishing outside an integer interval is summable. -/
theorem summableOut {f : ℤ → ℚ} (lo hi : ℤ) (h : ∀ k, k < lo ∨ hi ≤ k → f k = 0) :
    Summable f := by
  refine summable_of_ne_finset_zero (s := Finset.Ico lo hi) fun k hk => h k ?_
  rw [Finset.mem_Ico] at hk
  omega

theorem sumOut {f : ℤ → ℚ} (lo hi : ℤ) (h : ∀ k, k < lo ∨ hi ≤ k → f k = 0) :
    ∑' k, f k = ∑ k ∈ Finset.Ico lo hi, f k := by
  refine tsum_eq_sum fun k hk => h k ?_
  rw [Finset.mem_Ico] at hk
  omega

theorem delayBound (D : Fin N.m → ℕ) : ∃ M : ℕ, 0 < M ∧ ∀ e, D e ≤ M :=
  ⟨Finset.univ.sup D + 1, Nat.succ_pos _, fun e =>
    (Finset.le_sup (Finset.mem_univ e)).trans (Nat.le_succ _)⟩

/-- The static reference with a step at time zero. -/
def Net.base (N : Net) (p : ℚ) (R S : SourceSide N) (k : ℤ) : ℚ :=
  if k < 0 then N.atRate p R else N.atRate p S

/-- Total excess of a transition over its two static costs. -/
def Net.excess (N : Net) (D : Fin N.m → ℕ) (p : ℚ) (R S : SourceSide N) (X : Path N) : ℚ :=
  ∑' k, (N.flux D p X k - N.base p R S k)

theorem fluxTails (p : ℚ) {X : Path N} {R S : SourceSide N} (h : goes X R S) :
    ∃ lo hi : ℤ, lo ≤ 0 ∧ 0 ≤ hi ∧ (∀ k < lo, N.flux D p X k = N.atRate p R) ∧
      ∀ k ≥ hi, N.flux D p X k = N.atRate p S := by
  obtain ⟨lo, hi, hl, hh⟩ := h
  obtain ⟨M, _, hM⟩ := delayBound D
  refine ⟨min lo 0 - M, max hi 0, by omega, by omega, fun k hk => ?_, fun k hk => ?_⟩
  · refine fluxStatic p (hl k (by omega)) fun e => hl _ ?_
    have := hM e
    omega
  · exact fluxStatic p (hh k (by omega)) fun e => hh _ (by omega)

theorem excessSummable (p : ℚ) {X : Path N} {R S : SourceSide N} (h : goes X R S) :
    Summable fun k => N.flux D p X k - N.base p R S k := by
  obtain ⟨lo, hi, l0, h0, hl, hh⟩ := fluxTails (D := D) p h
  refine summableOut lo hi fun k hk => ?_
  unfold Net.base
  rcases hk with hk | hk
  · rw [hl k hk, ite_eq_left (by omega), sub_self]
  · rw [hh k hk, ite_eq_right (by omega), sub_self]

/-- When both ends have equal static cost the excess is translation invariant. -/
theorem excessShift (p : ℚ) (X : Path N) {R S : SourceSide N}
    (eq : N.atRate p R = N.atRate p S) (a : ℤ) :
    N.excess D p R S (fun k => X (k - a)) = N.excess D p R S X := by
  unfold Net.excess Net.base
  simp only [fluxShift, eq, ite_self]
  exact (Equiv.subRight a).tsum_eq (fun k => N.flux D p X k - N.atRate p S)

/-- Uncrossing two transitions cannot increase their combined excess. -/
theorem excessUncross {p : ℚ} (hp : 0 ≤ p) {X Y : Path N} {R S R' S' : SourceSide N}
    (h : goes X R S) (h' : goes Y R' S')
    (left : N.atRate p (R ∩ R') + N.atRate p (R ∪ R') = N.atRate p R + N.atRate p R')
    (right : N.atRate p (S ∩ S') + N.atRate p (S ∪ S') = N.atRate p S + N.atRate p S') :
    N.excess D p (R ∩ R') (S ∩ S') (fun k => X k ∩ Y k) +
      N.excess D p (R ∪ R') (S ∪ S') (fun k => X k ∪ Y k) ≤
    N.excess D p R S X + N.excess D p R' S' Y := by
  unfold Net.excess
  rw [← (excessSummable p (goesMeet h h')).tsum_add (excessSummable p (goesJoin h h')),
    ← (excessSummable p h).tsum_add (excessSummable p h')]
  refine Summable.tsum_le_tsum (fun k => ?_)
    ((excessSummable p (goesMeet h h')).add (excessSummable p (goesJoin h h')))
    ((excessSummable p h).add (excessSummable p h'))
  have sub := fluxSubmodular (D := D) hp X Y k
  unfold Net.base
  split <;> linarith

theorem excessConst (p : ℚ) (S : SourceSide N) : N.excess D p S S (fun _ => S) = 0 := by
  unfold Net.excess Net.base
  simp [fluxConst]

end DynamicFlows
end
end
