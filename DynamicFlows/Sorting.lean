/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Flux

/-! At a nonnegative rate, take a transition that always stays between its two
nested ends. Sorting each moving vertex into one switch cannot increase its
excess. The four boundary and middle problems then have one integer variable per
moving vertex. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

def bit (p : Prop) : ℚ := if p then 1 else 0

theorem bitNonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bitSum {α : Type*} (I : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ k ∈ I, bit (p k) = (I.filter p).card := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : p k <;> simp [bit, h]
theorem bitLe (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bitMono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  by_cases hp : p
  · simp [hp, h hp]
  · by_cases hq : q <;> simp [hp, hq]

variable {N : Net} {D : Fin N.m → ℕ}

theorem fluxBits (p : ℚ) (X : Path N) (k : ℤ) :
    N.flux D p X k = ∑ e, N.weight p e *
      bit (N.src e ∈ X k ∧ N.dst e ∉ X (k + D e)) := by
  unfold Net.flux bit
  exact Finset.sum_congr rfl fun e _ => by split <;> simp

/-- Replacing two membership sequences by nested ones with equal occupation sums
does not increase the total crossing. -/
theorem arcSort (d : ℕ) (x y x' y' : ℤ → Prop)
    (sx : Summable fun k => bit (x k) - bit (x' k))
    (sy : Summable fun k => bit (y k) - bit (y' k))
    (ex : ∑' k, (bit (x k) - bit (x' k)) = 0) (ey : ∑' k, (bit (y k) - bit (y' k)) = 0)
    (sc : Summable fun k => bit (x k ∧ ¬ y (k + d)) - bit (x' k ∧ ¬ y' (k + d)))
    (nested : (∀ k, x' k → y' (k + d)) ∨ ∀ k, y' (k + d) → x' k) :
    0 ≤ ∑' k, (bit (x k ∧ ¬ y (k + d)) - bit (x' k ∧ ¬ y' (k + d))) := by
  rcases nested with h | h
  · refine tsum_nonneg fun k => ?_
    have : bit (x' k ∧ ¬ y' (k + d)) = 0 := by
      unfold bit
      rw [ite_eq_right]
      exact fun z => z.2 (h k z.1)
    rw [this, sub_zero]
    exact bitNonneg _
  · have sy' : Summable fun k : ℤ => bit (y (k + d)) - bit (y' (k + d)) :=
      (Equiv.addRight (d : ℤ)).summable_iff.mpr sy
    have ey' : ∑' k : ℤ, (bit (y (k + d)) - bit (y' (k + d))) = 0 :=
      ((Equiv.addRight (d : ℤ)).tsum_eq fun k => bit (y k) - bit (y' k)).trans ey
    calc (0 : ℚ) = ∑' k, ((bit (x k) - bit (x' k)) - (bit (y (k + d)) - bit (y' (k + d)))) := by
          rw [sx.tsum_sub sy', ex, ey', sub_zero]
      _ ≤ _ := by
          refine Summable.tsum_le_tsum (fun k => ?_) (sx.sub sy') sc
          have hk := h k
          unfold bit
          by_cases h1 : x k <;> by_cases h2 : y (k + d) <;> by_cases h3 : x' k <;>
            by_cases h4 : y' (k + d) <;> simp_all

theorem bitSummable {X Y : Path N} {R S : SourceSide N} (h : goes X R S) (h' : goes Y R S)
    (v : Fin N.n) : Summable fun k => bit (v ∈ X k) - bit (v ∈ Y k) := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨a', b', ha', hb'⟩ := h'
  refine summableOut (min a a') (max b b') fun k hk => ?_
  rcases hk with hk | hk
  · rw [ha k (by omega), ha' k (by omega), sub_self]
  · rw [hb k (by omega), hb' k (by omega), sub_self]

theorem crossSummable {X Y : Path N} {R S : SourceSide N} (h : goes X R S) (h' : goes Y R S)
    (v w : Fin N.n) (d : ℕ) :
    Summable fun k => bit (v ∈ X k ∧ ¬ w ∈ X (k + d)) - bit (v ∈ Y k ∧ ¬ w ∈ Y (k + d)) := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨a', b', ha', hb'⟩ := h'
  refine summableOut (min a a' - d) (max b b') fun k hk => ?_
  rcases hk with hk | hk
  · rw [ha k (by omega), ha' k (by omega), ha _ (by omega), ha' _ (by omega), sub_self]
  · rw [hb k (by omega), hb' k (by omega), hb _ (by omega), hb' _ (by omega), sub_self]

/-- A transition with nested occupation sets and the same occupation sums
costs no more. The competing transition is arbitrary. -/
theorem excessSort {p : ℚ} (hp : 0 ≤ p) {X Y : Path N} {R S : SourceSide N}
    (h : goes X R S) (h' : goes Y R S)
    (sums : ∀ v, ∑' k, (bit (v ∈ X k) - bit (v ∈ Y k)) = 0)
    (nested : ∀ (v w : Fin N.n) (d : ℕ), (∀ k, v ∈ Y k → w ∈ Y (k + d)) ∨
      ∀ k, w ∈ Y (k + d) → v ∈ Y k) :
    N.excess D p R S Y ≤ N.excess D p R S X := by
  let g (e : Fin N.m) (k : ℤ) : ℚ := bit (N.src e ∈ X k ∧ ¬ N.dst e ∈ X (k + D e)) -
    bit (N.src e ∈ Y k ∧ ¬ N.dst e ∈ Y (k + D e))
  have sg (e : Fin N.m) : Summable (g e) := crossSummable h h' _ _ _
  have pos (e : Fin N.m) : 0 ≤ ∑' k, g e k :=
    arcSort (D e) (fun k => N.src e ∈ X k) (fun k => N.dst e ∈ X k)
      (fun k => N.src e ∈ Y k) (fun k => N.dst e ∈ Y k) (bitSummable h h' _)
      (bitSummable h h' _) (sums _) (sums _) (sg e) (nested _ _ _)
  have eq (k : ℤ) : (N.flux D p X k - N.base p R S k) - (N.flux D p Y k - N.base p R S k) =
      ∑ e, N.weight p e * g e k := by
    rw [sub_sub_sub_cancel_right, fluxBits, fluxBits, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => (mul_sub _ _ _).symm
  have total : N.excess D p R S X - N.excess D p R S Y = ∑ e, N.weight p e * ∑' k, g e k := by
    unfold Net.excess
    rw [← (excessSummable p h).tsum_sub (excessSummable p h'), tsum_congr eq,
      Summable.tsum_finsetSum fun e _ => (sg e).mul_left _]
    exact Finset.sum_congr rfl fun e _ => tsum_mul_left
  rw [← sub_nonneg, total]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (weightNonneg hp e) (pos e)

/-- Vertices of S outside R enter at their own time. -/
def rise (R S : SourceSide N) (t : Fin N.n → ℤ) : Path N := fun k =>
  Finset.univ.filter fun v => v ∈ R ∨ v ∈ S ∧ t v ≤ k

/-- Vertices of R outside S leave at their own time. -/
def fall (R S : SourceSide N) (t : Fin N.n → ℤ) : Path N := fun k =>
  Finset.univ.filter fun v => v ∈ S ∨ v ∈ R ∧ k < t v

theorem memRise {R S : SourceSide N} {t : Fin N.n → ℤ} {k : ℤ} {v : Fin N.n} :
    v ∈ rise R S t k ↔ v ∈ R ∨ v ∈ S ∧ t v ≤ k := by simp [rise]

theorem memFall {R S : SourceSide N} {t : Fin N.n → ℤ} {k : ℤ} {v : Fin N.n} :
    v ∈ fall R S t k ↔ v ∈ S ∨ v ∈ R ∧ k < t v := by simp [fall]

theorem timesBound (t : Fin N.n → ℤ) : ∃ K : ℕ, 0 < K ∧ ∀ v, -(K : ℤ) < t v ∧ t v < K := by
  refine ⟨Finset.univ.sup (fun v => (t v).natAbs) + 1, Nat.succ_pos _, fun v => ?_⟩
  have := Finset.le_sup (f := fun v => (t v).natAbs) (Finset.mem_univ v)
  have e : (t v).natAbs ≤ Finset.univ.sup (fun v => (t v).natAbs) := this
  omega

theorem riseGoes {R S : SourceSide N} (sub : R ⊆ S) (t : Fin N.n → ℤ) :
    goes (rise R S t) R S := by
  obtain ⟨K, _, hK⟩ := timesBound t
  refine ⟨-K, K, fun k hk => ?_, fun k hk => ?_⟩ <;> ext v <;> have := hK v <;> rw [memRise]
  · exact ⟨fun h => h.elim id fun z => by omega, Or.inl⟩
  · exact ⟨fun h => h.elim (@sub v) fun z => z.1, fun h => .inr ⟨h, by omega⟩⟩

theorem fallGoes {R S : SourceSide N} (sub : S ⊆ R) (t : Fin N.n → ℤ) :
    goes (fall R S t) R S := by
  obtain ⟨K, _, hK⟩ := timesBound t
  refine ⟨-K, K, fun k hk => ?_, fun k hk => ?_⟩ <;> ext v <;> have := hK v <;> rw [memFall]
  · exact ⟨fun h => h.elim (@sub v) fun z => z.1, fun h => .inr ⟨h, by omega⟩⟩
  · exact ⟨fun h => h.elim id fun z => by omega, Or.inl⟩

theorem riseNested (R S : SourceSide N) (t : Fin N.n → ℤ) (v w : Fin N.n) (d : ℕ) :
    (∀ k, v ∈ rise R S t k → w ∈ rise R S t (k + d)) ∨
      ∀ k, w ∈ rise R S t (k + d) → v ∈ rise R S t k := by
  simp only [memRise]
  rcases le_total (t w - d) (t v) with h | h <;>
  by_cases a : v ∈ R <;> by_cases b : w ∈ R <;> by_cases c : v ∈ S <;> by_cases f : w ∈ S <;>
    simp only [a, b, c, f, true_or, false_or, true_and, false_and, imp_true_iff,
      or_true, true_or, false_implies, imp_self]
  · exact .inl fun k hk => by omega
  · exact .inr fun k hk => by omega

theorem fallNested (R S : SourceSide N) (t : Fin N.n → ℤ) (v w : Fin N.n) (d : ℕ) :
    (∀ k, v ∈ fall R S t k → w ∈ fall R S t (k + d)) ∨
      ∀ k, w ∈ fall R S t (k + d) → v ∈ fall R S t k := by
  simp only [memFall]
  rcases le_total (t v) (t w - d) with h | h <;>
  by_cases a : v ∈ R <;> by_cases b : w ∈ R <;> by_cases c : v ∈ S <;> by_cases f : w ∈ S <;>
    simp only [a, b, c, f, true_or, false_or, true_and, false_and, imp_true_iff,
      or_true, true_or, false_implies, imp_self]
  · exact .inl fun k hk => by omega
  · exact .inr fun k hk => by omega

/-- Choose a switch time preserving the occupation sum of a rising bit. -/
theorem riseCount (x : ℤ → Prop) (lo hi : ℤ) (hl : ∀ k < lo, ¬ x k) (hh : ∀ k ≥ hi, x k) :
    ∃ t : ℤ, ∑' k, (bit (x k) - bit (t ≤ k)) = 0 ∧
      ((∀ k < 0, ¬ x k) → 0 ≤ t) ∧ ((∀ k ≥ 0, x k) → t ≤ 0) := by
  have le : lo ≤ hi := by
    by_contra neg
    exact hl hi (by omega) (hh hi le_rfl)
  let I := Finset.Ico lo hi
  let c := (I.filter x).card
  have cI : I.card = (hi - lo).toNat := Int.card_Ico lo hi
  have cle : c ≤ (hi - lo).toNat := cI ▸ Finset.card_filter_le I x
  refine ⟨hi - c, ?_, fun h => ?_, fun h => ?_⟩
  · rw [sumOut lo hi, Finset.sum_sub_distrib]
    · have e1 : ∑ k ∈ I, bit (x k) = c := bitSum I x
      have e2 : ∑ k ∈ I, bit (hi - c ≤ k) = c := by
        rw [bitSum]
        refine Nat.cast_inj.mpr (Eq.trans (congrArg Finset.card (Finset.ext fun k => ?_))
          (?_ : (Finset.Ico (hi - (c : ℤ)) hi).card = c))
        · simp only [I, Finset.mem_filter, Finset.mem_Ico]
          omega
        · rw [Int.card_Ico]
          omega
      rw [show Finset.Ico lo hi = I from rfl, e1, e2, sub_self]
    · intro k hk
      unfold bit
      rcases hk with hk | hk
      · rw [ite_eq_right (hl k hk), ite_eq_right (by omega), sub_self]
      · rw [ite_eq_left (hh k hk), ite_eq_left (by omega), sub_self]
  · have h0 : 0 ≤ hi := by
      by_contra neg
      exact h hi (by omega) (hh hi le_rfl)
    have : I.filter x ⊆ Finset.Ico 0 hi := by
      intro k hk
      simp only [I, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      refine ⟨?_, hk.1.2⟩
      by_contra neg
      exact h k (by omega) hk.2
    have := Finset.card_le_card this
    rw [Int.card_Ico] at this
    change c ≤ _ at this
    omega
  · have h0 : lo ≤ 0 := by
      by_contra neg
      exact hl 0 (by omega) (h 0 le_rfl)
    by_cases neg : hi ≤ 0
    · omega
    have : Finset.Ico 0 hi ⊆ I.filter x := by
      intro k hk
      simp only [I, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      exact ⟨⟨by omega, hk.2⟩, h k hk.1⟩
    have := Finset.card_le_card this
    rw [Int.card_Ico] at this
    change _ ≤ c at this
    omega

/-- Sorting a transition squeezed between its two ends at a nonnegative rate,
rising case. -/
theorem riseSort {p : ℚ} (hp : 0 ≤ p) {X : Path N} {R S : SourceSide N} (h : goes X R S)
    (lower : ∀ k, R ⊆ X k) (upper : ∀ k, X k ⊆ S) :
    ∃ t : Fin N.n → ℤ, N.excess D p R S (rise R S t) ≤ N.excess D p R S X ∧
      ∀ v ∈ S, v ∉ R → ((∀ k < 0, v ∉ X k) → 0 ≤ t v) ∧ ((∀ k ≥ 0, v ∈ X k) → t v ≤ 0) := by
  have ⟨lo, hi, hl, hh⟩ := h
  have pick (v : Fin N.n) : ∃ t : ℤ, v ∈ S → v ∉ R →
      ∑' k, (bit (v ∈ X k) - bit (t ≤ k)) = 0 ∧
      ((∀ k < 0, v ∉ X k) → 0 ≤ t) ∧ ((∀ k ≥ 0, v ∈ X k) → t ≤ 0) := by
    by_cases a : v ∈ S
    · by_cases b : v ∈ R
      · exact ⟨0, fun _ z => (z b).elim⟩
      · obtain ⟨t, ht⟩ := riseCount (fun k => v ∈ X k) lo hi
          (fun k hk => by rw [hl k hk]; exact b) (fun k hk => by rw [hh k hk]; exact a)
        exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun z => (a z).elim⟩
  choose t ht using pick
  have sub : R ⊆ S := (lower 0).trans (upper 0)
  refine ⟨t, excessSort hp h (riseGoes sub t) (fun v => ?_) (riseNested R S t),
    fun v a b => (ht v a b).2⟩
  by_cases a : v ∈ S
  · by_cases b : v ∈ R
    · simp [memRise, b, lower _ b]
    · simpa [memRise, a, b] using (ht v a b).1
  · have b : v ∉ R := fun z => a (sub z)
    simp [memRise, a, b, fun k => show v ∉ X k from fun z => a (upper k z)]

/-- Sorting a transition squeezed between its two ends at a nonnegative rate,
falling case. -/
theorem fallSort {p : ℚ} (hp : 0 ≤ p) {X : Path N} {R S : SourceSide N} (h : goes X R S)
    (lower : ∀ k, S ⊆ X k) (upper : ∀ k, X k ⊆ R) :
    ∃ t : Fin N.n → ℤ, N.excess D p R S (fall R S t) ≤ N.excess D p R S X := by
  have ⟨lo, hi, hl, hh⟩ := h
  have pick (v : Fin N.n) : ∃ t : ℤ, v ∈ R → v ∉ S →
      ∑' k, (bit (v ∈ X k) - bit (k < t)) = 0 := by
    by_cases a : v ∈ R
    · by_cases b : v ∈ S
      · exact ⟨0, fun _ z => (z b).elim⟩
      · obtain ⟨t, ht, _⟩ := riseCount (fun k => v ∉ X k) lo hi
          (fun k hk => by rw [hl k hk]; simpa using a) (fun k hk => by rw [hh k hk]; exact b)
        refine ⟨t, fun _ _ => ?_⟩
        rw [← neg_eq_zero, ← tsum_neg, ← ht]
        congr 1
        funext k
        unfold bit
        rcases lt_or_ge k t with f | f <;> by_cases c : v ∈ X k <;>
          simp [c, f, show (t ≤ k) = ¬ k < t from propext not_lt.symm]
    · exact ⟨0, fun z => (a z).elim⟩
  choose t ht using pick
  have sub : S ⊆ R := (lower 0).trans (upper 0)
  refine ⟨t, excessSort hp h (fallGoes sub t) (fun v => ?_) (fallNested R S t)⟩
  by_cases a : v ∈ R
  · by_cases b : v ∈ S
    · simp [memFall, b, lower _ b]
    · simpa [memFall, a, b] using ht v a b
  · have b : v ∉ S := fun z => a (sub z)
    simp [memFall, a, b, fun k => show v ∉ X k from fun z => a (upper k z)]

end DynamicFlows
end
end
