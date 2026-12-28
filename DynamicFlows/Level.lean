/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Sorting
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Level sets of the occupation counts. On any time interval the delayed cost
of a path is at least the static cost of its level sets, up to the delays that
leave the interval. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

theorem rateBits (p : ℚ) (S : SourceSide N) : N.atRate p S =
    ∑ e, N.weight p e * bit (N.src e ∈ S ∧ N.dst e ∉ S) := by
  rw [← fluxConst (D := fun _ => 0) p S 0, fluxBits]

/-- Number of departures in the interval at which the vertex is on the source side. -/
def held (X : Path N) (c c' : ℤ) (v : Fin N.n) : ℕ :=
  ((Finset.Ico c c').filter fun k => v ∈ X k).card

def level (z : Fin N.n → ℕ) (y : ℕ) : SourceSide N := Finset.univ.filter fun v => y < z v

theorem memLevel {z : Fin N.n → ℕ} {y : ℕ} {v : Fin N.n} : v ∈ level z y ↔ y < z v := by
  simp [level]

theorem heldLe (X : Path N) (c c' : ℤ) (v : Fin N.n) : held X c c' v ≤ (c' - c).toNat := by
  rw [← Int.card_Ico]
  exact Finset.card_filter_le _ _

/-- For one occupation count `z`, the number of levels below `T` missing that
vertex is the truncated difference `T − z`. -/
theorem levelCount (z T : ℕ) :
    ((Finset.range T).filter fun y => ¬ y < z).card = T - z := by
  rw [show (Finset.range T).filter (fun y => ¬ y < z) = Finset.Ico z T by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega, Nat.card_Ico]

theorem missCount (X : Path N) (c c' : ℤ) (v : Fin N.n) :
    ((Finset.Ico c c').filter fun k => v ∉ X k).card = (c' - c).toNat - held X c c' v := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.Ico c c') (fun k => v ∈ X k)
  rw [Int.card_Ico] at this
  unfold held
  omega

theorem levelSum {p : ℚ} (hp : 0 ≤ p) (X : Path N) (c c' : ℤ) (u : Fin N.m → ℕ)
    (h : ∀ e, ((Finset.Ico c c').filter fun k => N.dst e ∈ X (k + D e)).card ≤
      held X c c' (N.dst e) + u e) :
    ∑ y ∈ Finset.range (c' - c).toNat, N.atRate p (level (held X c c') y) -
      ∑ e, N.weight p e * u e ≤ ∑ k ∈ Finset.Ico c c', N.flux D p X k := by
  rw [sub_le_iff_le_add]
  simp only [rateBits, fluxBits]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Ico c c'), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (weightNonneg hp e)
  rw [bitSum, bitSum]
  have one : ((Finset.range (c' - c).toNat).filter fun y =>
      N.src e ∈ level (held X c c') y ∧ N.dst e ∉ level (held X c c') y).card ≤
      held X c c' (N.src e) - held X c c' (N.dst e) := by
    rw [← Nat.card_Ico]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, memLevel] at hy
    rw [Finset.mem_Ico]
    omega
  have two : held X c c' (N.src e) ≤ ((Finset.Ico c c').filter fun k =>
      N.src e ∈ X k ∧ N.dst e ∉ X (k + D e)).card +
      ((Finset.Ico c c').filter fun k => N.dst e ∈ X (k + D e)).card := by
    refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    by_cases g : N.dst e ∈ X (k + D e)
    · exact .inr ⟨hk.1, g⟩
    · exact .inl ⟨hk.1, hk.2, g⟩
  have := h e
  rw [← Nat.cast_add, Nat.cast_le]
  omega

theorem levelAdmissible {X : Path N} {c c' : ℤ}
    (ok : ∀ k ∈ Finset.Ico c c', N.admissible (X k)) {y : ℕ} (hy : y < (c' - c).toNat) :
    N.admissible (level (held X c c') y) := by
  constructor
  · rw [memLevel]
    unfold held
    rwa [Finset.filter_true_of_mem fun k hk => (ok k hk).1, Int.card_Ico]
  · rw [memLevel]
    unfold held
    rw [Finset.filter_false_of_mem fun k hk => (ok k hk).2]
    simp

/-- Sum of weight times delay over the arcs. At a nonnegative rate it bounds the
cost hidden by one interval end from above. -/
def Net.slack (N : Net) (D : Fin N.m → ℕ) (p : ℚ) : ℚ := ∑ e, N.weight p e * D e

theorem heldShift (X : Path N) (c c' : ℤ) (v : Fin N.n) (d : ℕ) :
    ((Finset.Ico c c').filter fun k => v ∈ X (k + d)).card ≤ held X c c' v + d := by
  have : (((Finset.Ico c c').filter fun k => v ∈ X (k + d)).image fun k => k + (d : ℤ)) ⊆
      ((Finset.Ico c c').filter fun k => v ∈ X k) ∪ Finset.Ico c' (c' + d) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hk ⊢
    obtain ⟨j, ⟨hj, hv⟩, rfl⟩ := hk
    by_cases g : j + (d : ℤ) < c'
    · exact .inl ⟨⟨by omega, g⟩, hv⟩
    · exact .inr ⟨by omega, by omega⟩
  have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ fun a b (h : a + (d : ℤ) = b + d) => by omega,
    Int.card_Ico] at this
  unfold held
  omega

/-- Interval bound with a gain for each level set outside a good class. -/
theorem gapSum {p b g : ℚ} (hp : 0 ≤ p) (P : SourceSide N → Prop)
    (lb : ∀ S, N.admissible S → b ≤ N.atRate p S)
    (gap : ∀ S, N.admissible S → ¬ P S → b + g ≤ N.atRate p S)
    {X : Path N} {c c' : ℤ} (cc : c ≤ c')
    (ok : ∀ k ∈ Finset.Ico c c', N.admissible (X k)) :
    ((c' : ℚ) - c) * b + g * ((Finset.range (c' - c).toNat).filter fun y =>
      ¬ P (level (held X c c') y)).card - N.slack D p ≤
      ∑ k ∈ Finset.Ico c c', N.flux D p X k := by
  refine le_trans (sub_le_sub_right ?_ _)
    (levelSum hp X c c' (fun e => D e) fun e => heldShift X c c' _ _)
  have len : ((c' : ℚ) - c) = ((c' - c).toNat : ℚ) := by
    have : ((c' - c).toNat : ℤ) = c' - c := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  rw [len, ← bitSum, Finset.mul_sum]
  have : (((c' - c).toNat : ℚ)) * b = ∑ _y ∈ Finset.range (c' - c).toNat, b := by simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy => ?_
  have a := levelAdmissible ok (Finset.mem_range.mp hy)
  unfold bit
  split
  · rw [mul_one]; exact gap _ a ‹_›
  · rw [mul_zero, add_zero]; exact lb _ a

theorem intervalSum {p b : ℚ} (hp : 0 ≤ p) (lb : ∀ S, N.admissible S → b ≤ N.atRate p S)
    {X : Path N} {c c' : ℤ} (cc : c ≤ c')
    (ok : ∀ k ∈ Finset.Ico c c', N.admissible (X k)) :
    ((c' : ℚ) - c) * b - N.slack D p ≤ ∑ k ∈ Finset.Ico c c', N.flux D p X k := by
  have := gapSum (D := D) (g := 0) hp (fun _ => True) lb (fun _ _ h => (h trivial).elim) cc ok
  simpa using this

/-- A closed excursion from a static minimizer never gains. -/
theorem excessLoop {p : ℚ} (hp : 0 ≤ p) {X : Path N} {R : SourceSide N} (h : goes X R R)
    (ok : ∀ k, N.admissible (X k)) (lb : ∀ S, N.admissible S → N.atRate p R ≤ N.atRate p S) :
    0 ≤ N.excess D p R R X := by
  have ⟨lo, hi, hl, hh⟩ := h
  obtain ⟨M, _, hM⟩ := delayBound D
  let c := min lo 0 - 2 * M
  let c' := max hi 0
  have cc : c ≤ c' := by omega
  have bound := levelSum (D := D) hp X c c' (fun _ => 0) fun e => by
    have hD := hM e
    rw [add_zero]
    by_cases g : N.dst e ∈ R
    · have a : ((Finset.Ico c c').filter fun k => N.dst e ∈ X (k + D e)).card =
          (c' - c).toNat - ((Finset.Ico c c').filter fun k => N.dst e ∉ X (k + D e)).card := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.Ico c c')
          (fun k => N.dst e ∈ X (k + D e))
        rw [Int.card_Ico] at this
        omega
      have b := missCount X c c' (N.dst e)
      have le := heldLe X c c' (N.dst e)
      have : ((Finset.Ico c c').filter fun k => N.dst e ∉ X k).card ≤
          ((Finset.Ico c c').filter fun k => N.dst e ∉ X (k + D e)).card := by
        refine Finset.card_le_card_of_injOn (fun k => k - D e) (fun k hk => ?_)
          fun a _ b _ (h : a - (D e : ℤ) = b - D e) => by omega
        simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hk ⊢
        have : c + D e ≤ k := by
          by_contra neg
          exact hk.2 (by rw [hl k (by omega)]; exact g)
        exact ⟨by omega, by simpa using hk.2⟩
      omega
    · refine Finset.card_le_card_of_injOn (fun k => k + D e) (fun k hk => ?_)
          fun a _ b _ (h : a + (D e : ℤ) = b + D e) => by omega
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hk ⊢
      have : k + D e < c' := by
        by_contra neg
        exact g (by rw [← hh (k + D e) (by omega)]; exact hk.2)
      exact ⟨by omega, hk.2⟩
  unfold Net.excess
  rw [sumOut c c']
  · have eq : ∀ k, N.base p R R k = N.atRate p R := fun k => by unfold Net.base; simp
    simp only [eq]
    rw [Finset.sum_sub_distrib, sub_nonneg]
    simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero] at bound
    refine le_trans ?_ bound
    rw [Finset.sum_const, Int.card_Ico, ← Finset.card_range (c' - c).toNat, ← Finset.sum_const,
      Finset.card_range]
    exact Finset.sum_le_sum fun y hy =>
      lb _ (levelAdmissible (fun k _ => ok k) (Finset.mem_range.mp hy))
  · intro k hk
    unfold Net.base
    rw [ite_self, sub_eq_zero]
    rcases hk with hk | hk
    · exact fluxStatic p (hl k (by omega)) fun e => hl _ (by have := hM e; omega)
    · exact fluxStatic p (hh k (by omega)) fun e => hh _ (by omega)

/-- Failures of an inclusion below are counted by levels. -/
theorem badLower (X : Path N) (c c' : ℤ) (L : SourceSide N) :
    ((Finset.Ico c c').filter fun k => ¬ L ⊆ X k).card ≤ N.n *
      ((Finset.range (c' - c).toNat).filter fun y => ¬ L ⊆ level (held X c c') y).card := by
  have : ((Finset.Ico c c').filter fun k => ¬ L ⊆ X k) ⊆
      (Finset.univ : Finset (Fin N.n)).biUnion fun v =>
        if v ∈ L then (Finset.Ico c c').filter fun k => v ∉ X k else ∅ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨v, hv, no⟩ := Finset.not_subset.mp hk.2
    rw [Finset.mem_biUnion]
    exact ⟨v, Finset.mem_univ _, by rw [ite_eq_left hv, Finset.mem_filter]; exact ⟨hk.1, no⟩⟩
  refine (Finset.card_le_card this).trans ?_
  have all := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin N.n))
    (fun v => if v ∈ L then (Finset.Ico c c').filter fun k => v ∉ X k else ∅)
    ((Finset.range (c' - c).toNat).filter fun y => ¬ L ⊆ level (held X c c') y).card
    fun v _ => ?_
  · simpa using all
  · split
    · rename_i hv
      rw [missCount, ← levelCount]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, fun sub => hy.2 (memLevel.mp (sub hv))⟩
    · simp

/-- Failures of an inclusion above are counted by levels. -/
theorem badUpper (X : Path N) (c c' : ℤ) (H : SourceSide N) :
    ((Finset.Ico c c').filter fun k => ¬ X k ⊆ H).card ≤ N.n *
      ((Finset.range (c' - c).toNat).filter fun y => ¬ level (held X c c') y ⊆ H).card := by
  have : ((Finset.Ico c c').filter fun k => ¬ X k ⊆ H) ⊆
      (Finset.univ : Finset (Fin N.n)).biUnion fun v =>
        if v ∈ H then ∅ else (Finset.Ico c c').filter fun k => v ∈ X k := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨v, hv, no⟩ := Finset.not_subset.mp hk.2
    rw [Finset.mem_biUnion]
    exact ⟨v, Finset.mem_univ _, by rw [ite_eq_right no, Finset.mem_filter]; exact ⟨hk.1, hv⟩⟩
  refine (Finset.card_le_card this).trans ?_
  have all := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin N.n))
    (fun v => if v ∈ H then ∅ else (Finset.Ico c c').filter fun k => v ∈ X k)
    ((Finset.range (c' - c).toNat).filter fun y => ¬ level (held X c c') y ⊆ H).card
    fun v _ => ?_
  · simpa using all
  · split
    · simp
    · rename_i hv
      change held X c c' v ≤ _
      rw [← Finset.card_range (held X c c' v)]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_range] at hy
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hy.trans_le (heldLe X c c' v), fun sub => hv (sub (memLevel.mpr hy))⟩

/-- Few bad cells leave a clean block of any prescribed length. -/
theorem cleanBlock (P : ℤ → Prop) (M K : ℕ) (hM : 0 < M) (c c' : ℤ)
    (few : ((Finset.Ico c c').filter fun k => ¬ P k).card ≤ K) (long : c + M * (K + 1) ≤ c') :
    ∃ u : ℤ, c ≤ u ∧ u + M ≤ c' ∧ ∀ k, u ≤ k → k < u + M → P k := by
  by_contra none
  push Not at none
  have pick (i : ℕ) (hi : i < K + 1) :
      ∃ k : ℤ, c + M * i ≤ k ∧ k < c + M * i + M ∧ k < c' ∧ ¬ P k := by
    have a : (M : ℤ) * (i + 1) ≤ M * (K + 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have b : (0 : ℤ) ≤ M * i := by positivity
    rw [mul_add, mul_one] at a
    obtain ⟨k, h1, h2, h3⟩ := none (c + M * i) (by omega) (by omega)
    exact ⟨k, h1, h2, by omega, h3⟩
  choose! f hf using pick
  have inj : Set.InjOn f (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj eq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have a := hf i hi
    have b := hf j hj
    rw [← eq] at b
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have : (M : ℤ) * (i + 1) ≤ M * j := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add, mul_one] at this
      omega
    · have : (M : ℤ) * (j + 1) ≤ M * i := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add, mul_one] at this
      omega
  have := Finset.card_le_card_of_injOn f (s := Finset.range (K + 1))
    (t := (Finset.Ico c c').filter fun k => ¬ P k) (fun i hi => ?_) inj
  · rw [Finset.card_range] at this
    omega
  · simp only [Finset.coe_range, Set.mem_Iio] at hi
    have a := hf i hi
    have b : (0 : ℤ) ≤ M * i := by positivity
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨by omega, a.2.2.1⟩, a.2.2.2⟩

/-- Strict separation of the finitely many sides outside a good class. -/
theorem sideGap (p b : ℚ) (P : SourceSide N → Prop)
    (h : ∀ S, N.admissible S → ¬ P S → b < N.atRate p S) :
    ∃ g : ℚ, 0 < g ∧ ∀ S, N.admissible S → ¬ P S → b + g ≤ N.atRate p S := by
  let I := (Finset.univ : Finset (SourceSide N)).filter fun S => N.admissible S ∧ ¬ P S
  by_cases ne : I.Nonempty
  · obtain ⟨S, hS, low⟩ := Finset.exists_min_image I (N.atRate p) ne
    have hS := (Finset.mem_filter.mp hS).2
    refine ⟨N.atRate p S - b, sub_pos.mpr (h S hS.1 hS.2), fun T a c => ?_⟩
    have := low T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, c⟩)
    linarith
  · refine ⟨1, one_pos, fun S a c => (ne ⟨S, ?_⟩).elim⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, c⟩

/-- Near-optimal cost on a long interval forces a clean block. The two
classes used are sides above a fixed set and sides below a fixed set. -/
theorem quiet {p b : ℚ} (hp : 0 ≤ p) (P : SourceSide N → Prop)
    (lb : ∀ S, N.admissible S → b ≤ N.atRate p S)
    (strict : ∀ S, N.admissible S → ¬ P S → b < N.atRate p S)
    (count : ∀ (X : Path N) (c c' : ℤ), ((Finset.Ico c c').filter fun k => ¬ P (X k)).card ≤
      N.n * ((Finset.range (c' - c).toNat).filter fun y => ¬ P (level (held X c c') y)).card)
    (C : ℚ) (M : ℕ) (hM : 0 < M) :
    ∃ T : ℕ, ∀ (X : Path N) (c c' : ℤ), c + T ≤ c' →
      (∀ k ∈ Finset.Ico c c', N.admissible (X k)) →
      ∑ k ∈ Finset.Ico c c', N.flux D p X k ≤ ((c' : ℚ) - c) * b + C →
      ∃ u : ℤ, c ≤ u ∧ u + M ≤ c' ∧ ∀ k, u ≤ k → k < u + M → P (X k) := by
  obtain ⟨g, pos, gap⟩ := sideGap p b P strict
  obtain ⟨B, hB⟩ := exists_nat_ge ((C + N.slack D p) / g)
  refine ⟨M * (N.n * B + 1), fun X c c' long ok cheap => ?_⟩
  have cc : c ≤ c' := by omega
  have bound := gapSum (D := D) hp P lb gap cc ok
  refine cleanBlock (fun k => P (X k)) M (N.n * B) hM c c' ((count X c c').trans ?_)
    (by push_cast at long ⊢; exact long)
  refine Nat.mul_le_mul_left _ ?_
  rw [← Nat.cast_le (α := ℚ)]
  refine le_trans ?_ hB
  rw [le_div_iff₀ pos]
  linarith

end DynamicFlows
end
end
