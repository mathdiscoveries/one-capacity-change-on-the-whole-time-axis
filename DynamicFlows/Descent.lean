/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Residual
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Positivity

/-!
# Steepest descent for piecewise linear costs of integer potentials

The energy of a potential `t` is the sum of `c * max 0 (t j - t i - d)` over
arcs `(i, j, c, d)`. Let all arcs join vertices below `n`, and let the minimum
cuts use `B` bits, where `2 ^ B` exceeds `2 ^ (K + 1)` times the sum of the unit
costs `c`. For each scale `2 ^ k` with `k < K` one minimum cut then finds the
best set of vertices to raise by `2 ^ k`; a step takes the best scale. When
`2 ^ K` exceeds twice the spread of all potentials no worse than the start,
convexity makes the possible gain at most `n * K` times the gain of one step, so
`n * K` steps at least halve the distance to the least energy, and `n * K * R`
steps reach it when the starting energy is below `2 ^ R`. -/

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- An arc `(i, j, c, d)`: endpoints, unit cost and offset. -/
abbrev Arc := ℕ × ℕ × ℕ × ℤ

/-- Cost of an arc with unit cost `c`, offset `d` and potential difference `x`. -/
def hinge (c : ℕ) (d x : ℤ) : ℤ := c * max 0 (x - d)

/-- Total cost of the potential `t`. -/
def energy (E : List Arc) (t : ℕ → ℤ) : ℤ :=
  (E.map fun e => (e.2.2.1 : ℤ) * max 0 (t e.2.1 - t e.1 - e.2.2.2)).sum

/-- The potential stored in a list, zero by default. -/
def pot (t : List ℤ) (i : ℕ) : ℤ := t.getD i 0

/-- The nonnegative part of the cost decrease when `m` is subtracted from the
potential difference. For `m ≥ 0` this is the exact decrease. -/
def dip (e : Arc) (t : List ℤ) (m : ℤ) : ℕ :=
  (hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1) -
    hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 - m)).toNat

/-- Second difference of the cost of `e` with spacing `m`. -/
def bend (e : Arc) (t : List ℤ) (m : ℤ) : ℕ :=
  (hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 + m) +
    hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 - m) -
    2 * hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1)).toNat

/-- Contribution of the arc `e` to entry `(u, v)` of the cut matrix. -/
def share (n : ℕ) (t : List ℤ) (m : ℤ) (e : Arc) (u v : ℕ) : ℕ :=
  (if u = e.2.1 ∧ v = e.1 then bend e t m else 0) +
  (if u = e.2.1 ∧ v = n + 1 then dip e t m else 0) +
  (if u = n ∧ v = e.1 then dip e t m else 0)

/-- Cut matrix for raising a set by `m`, with source `n` and sink `n + 1`. -/
def weight (n : ℕ) (E : List Arc) (t : List ℤ) (m : ℤ) : List (List ℕ) :=
  table (n + 2) fun u v => (E.map fun e => share n t m e u v).sum

/-- The potential after raising by `2 ^ k` the set that the minimum cut routine
returns. By `cand_le` no set is better if all arcs join vertices below `n` and
`2 ^ B` exceeds `2 ^ (K + 1)` times the sum of the unit costs for some `K > k`. -/
def cand (n B : ℕ) (E : List Arc) (t : List ℤ) (k : ℕ) : List ℤ :=
  (List.range n).map fun i => pot t i +
    if (minCut (n + 2) B (weight n E t (2 ^ k)) n (n + 1)).getD i false = true
    then 2 ^ k else 0

/-- Keep the better of `b` and the candidate at scale `2 ^ k`. -/
def better (n B : ℕ) (E : List Arc) (t b : List ℤ) (k : ℕ) : List ℤ :=
  if energy E (pot (cand n B E t k)) < energy E (pot b) then cand n B E t k
  else b

/-- One descent step: the best candidate over the scales `k < K`. -/
def improve (n K B : ℕ) (E : List Arc) (t : List ℤ) : List ℤ :=
  (List.range K).foldl (better n B E t) t

/-- `n * K * R` descent steps from `t0`; the minimum cuts use `B` bits. -/
def descend (n K B R : ℕ) (E : List Arc) (t0 : List ℤ) : List ℤ :=
  (List.range (n * K * R)).foldl (fun t _ => improve n K B E t)
    ((List.range n).map (pot t0))

/-! ### The energy -/

theorem energy_nonneg (E : List Arc) (t : ℕ → ℤ) : 0 ≤ energy E t := by
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨e, _, rfl⟩
  positivity

/-- The energy depends only on the potential differences below `n`. -/
theorem energy_congr {n : ℕ} {E : List Arc} (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n)
    {t t' : ℕ → ℤ} (h : ∀ i < n, ∀ j < n, t j - t i = t' j - t' i) :
    energy E t = energy E t' := by
  unfold energy
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [h _ (hE e he).1 _ (hE e he).2]

theorem energy_split (E : List Arc) (t : ℕ → ℤ) (y : ℕ → ℕ) (h : ℕ) :
    energy E (fun i => t i + (min (y i) h : ℕ)) +
      energy E (fun i => t i + (y i - h : ℕ)) ≤
    energy E (fun i => t i + (y i : ℕ)) + energy E t := by
  unfold energy
  rw [← List.sum_map_add, ← List.sum_map_add]
  refine List.sum_le_sum fun e _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  beta_reduce
  omega

/-! ### One minimum cut finds the best set to raise -/

theorem hinge_mono (c : ℕ) (d : ℤ) {x y : ℤ} (h : x ≤ y) :
    hinge c d x ≤ hinge c d y :=
  mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

theorem hinge_add_le (c : ℕ) (d x : ℤ) {m : ℤ} (h : 0 ≤ m) :
    hinge c d (x + m) ≤ hinge c d x + c * m := by
  unfold hinge
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

theorem hinge_convex (c : ℕ) (d x : ℤ) {m : ℤ} (h : 0 ≤ m) :
    2 * hinge c d x ≤ hinge c d (x + m) + hinge c d (x - m) := by
  unfold hinge
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)

theorem dip_cast (e : Arc) (t : List ℤ) {m : ℤ} (h : 0 ≤ m) :
    (dip e t m : ℤ) = hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1) -
      hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 - m) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (hinge_mono _ _ (by omega)))

theorem bend_cast (e : Arc) (t : List ℤ) {m : ℤ} (h : 0 ≤ m) :
    (bend e t m : ℤ) = hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 + m) +
      hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 - m) -
      2 * hinge e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (hinge_convex _ _ _ h))

theorem share_le (n : ℕ) (t : List ℤ) (m : ℕ) (e : Arc) (u v : ℕ) :
    share n t m e u v ≤ 3 * m * e.2.2.1 := by
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  have h1 : dip e t m ≤ e.2.2.1 * m := by
    have := hinge_add_le e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1 - m) h0
    rw [sub_add_cancel] at this
    zify; rw [dip_cast e t h0]; linarith
  have h2 : bend e t m ≤ e.2.2.1 * m := by
    have h3 := hinge_add_le e.2.2.1 e.2.2.2 (pot t e.2.1 - pot t e.1) h0
    have h4 := hinge_mono e.2.2.1 e.2.2.2
      (show pot t e.2.1 - pot t e.1 - m ≤ pot t e.2.1 - pot t e.1 by omega)
    zify; rw [bend_cast e t h0]; linarith
  have e1 : 3 * m * e.2.2.1 = e.2.2.1 * m + e.2.2.1 * m + e.2.2.1 * m := by ring
  rw [e1, share]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;> split <;> first
    | assumption
    | exact Nat.zero_le _

theorem weight_lt {n B : ℕ} {E : List Arc} (t : List ℤ) {k K : ℕ} (hk : k < K)
    (hB : 2 * (E.map fun e => e.2.2.1).sum * 2 ^ K < 2 ^ B) :
    ∀ u < n + 2, ∀ v < n + 2, at2 (weight n E t (2 ^ k)) u v < 2 ^ B := by
  intro u hu v hv
  rw [weight, at2_table _ hu hv]
  refine lt_of_le_of_lt ?_ hB
  have h1 : (E.map fun e => share n t (2 ^ k) e u v).sum ≤
      (E.map fun e => 3 * 2 ^ k * e.2.2.1).sum :=
    List.sum_le_sum fun e _ => by
      have := share_le n t (2 ^ k) e u v
      push_cast at this
      exact this
  refine h1.trans ?_
  rw [List.sum_map_mul_left]
  have h2 : 2 * 2 ^ k ≤ 2 ^ K := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hk
  generalize (E.map fun e => e.2.2.1).sum = c
  have h3 := Nat.mul_le_mul_left (2 * c) h2
  have h4 := Nat.zero_le (c * 2 ^ k)
  nlinarith

theorem cut_table (N : ℕ) (f : ℕ → ℕ → ℕ) (S : ℕ → Bool) :
    cut N (table N f) S = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      if S i = true ∧ S j = false then f i j else 0 := by
  unfold cut
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [at2_table _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

theorem cut_table_sum (N : ℕ) (F : Arc → ℕ → ℕ → ℕ) (S : ℕ → Bool)
    (E : List Arc) :
    cut N (table N fun u v => (E.map fun e => F e u v).sum) S =
      (E.map fun e => cut N (table N (F e)) S).sum := by
  induction E with
  | nil => simp [cut_table]
  | cons e E ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [cut_table, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> simp

theorem sum_entry {n u v : ℕ} (hu : u < n) (hv : v < n) (S : ℕ → Bool) (x : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (if S i = true ∧ S j = false then (if i = u ∧ j = v then x else 0) else 0)
      = if S u = true ∧ S v = false then x else 0 := by
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp [hv] at h
  · intro b _ hb; simp [hb]
  · intro h; simp [hu] at h

theorem cut_share {n : ℕ} {t : List ℤ} {m : ℤ} (hm : 0 ≤ m) {e : Arc}
    (he : e.1 < n ∧ e.2.1 < n) {S : ℕ → Bool} (h1 : S n = true)
    (h2 : S (n + 1) = false) :
    (cut (n + 2) (table (n + 2) (share n t m e)) S : ℤ) =
      e.2.2.1 * max 0 ((pot t e.2.1 + if S e.2.1 = true then m else 0) -
        (pot t e.1 + if S e.1 = true then m else 0) - e.2.2.2) -
      e.2.2.1 * max 0 (pot t e.2.1 - pot t e.1 - e.2.2.2) + dip e t m := by
  have h3 : cut (n + 2) (table (n + 2) (share n t m e)) S =
      (if S e.2.1 = true ∧ S e.1 = false then bend e t m else 0) +
      (if S e.2.1 = true ∧ S (n + 1) = false then dip e t m else 0) +
      (if S n = true ∧ S e.1 = false then dip e t m else 0) := by
    rw [cut_table, ← sum_entry (n := n + 2) (u := e.2.1) (v := e.1) (by omega) (by omega),
      ← sum_entry (n := n + 2) (u := e.2.1) (v := n + 1) (by omega) (by omega),
      ← sum_entry (n := n + 2) (u := n) (v := e.1) (by omega) (by omega)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold share
    split <;> simp
  have h4 := dip_cast e t hm
  have h5 := bend_cast e t hm
  unfold hinge at h4 h5
  have e1 : pot t e.2.1 - (pot t e.1 + m) = pot t e.2.1 - pot t e.1 - m := by ring
  have e2 : pot t e.2.1 + m - pot t e.1 = pot t e.2.1 - pot t e.1 + m := by ring
  have e3 : pot t e.2.1 + m - (pot t e.1 + m) = pot t e.2.1 - pot t e.1 := by ring
  rw [h3]
  cases hi : S e.1 <;> cases hj : S e.2.1 <;>
    simp only [h1, h2, ite_true, ite_false, and_true, and_false,
      reduceCtorEq, add_zero, zero_add, Nat.cast_add, Nat.cast_zero, e1, e2, e3] <;>
    linarith

theorem cut_weight {n : ℕ} {E : List Arc} (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n)
    {t : List ℤ} {m : ℤ} (hm : 0 ≤ m) {S : ℕ → Bool} (h1 : S n = true)
    (h2 : S (n + 1) = false) :
    (cut (n + 2) (weight n E t m) S : ℤ) =
      energy E (fun i => pot t i + if S i = true then m else 0) -
        energy E (pot t) + (E.map fun e => (dip e t m : ℤ)).sum := by
  rw [weight, cut_table_sum]
  unfold energy
  induction E with
  | nil => simp
  | cons e E ih =>
    have := ih fun x hx => hE x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [this, cut_share hm (hE e List.mem_cons_self) h1 h2]
    ring

/-- The candidate at scale `2 ^ k` is at least as good as raising any set. -/
theorem cand_le {n B K k : ℕ} {E : List Arc} (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n)
    (hk : k < K) (hB : 2 * (E.map fun e => e.2.2.1).sum * 2 ^ K < 2 ^ B)
    (t : List ℤ) (S : ℕ → Bool) :
    energy E (pot (cand n B E t k)) ≤
      energy E (fun i => pot t i + if S i = true then 2 ^ k else 0) := by
  have hm : (0 : ℤ) ≤ 2 ^ k := by positivity
  obtain ⟨h1, h2, h3⟩ := minCut_spec (n := n + 2) (s := n) (t := n + 1) (by omega)
    (by omega) (by omega) (weight_lt (n := n) t hk hB)
  have h4 := h3 (fun i => if i < n then S i else decide (i = n)) (by simp) (by simp)
  have h5 : (cut (n + 2) (weight n E t (2 ^ k)) (fun v =>
      (minCut (n + 2) B (weight n E t (2 ^ k)) n (n + 1)).getD v false) : ℤ) ≤
      cut (n + 2) (weight n E t (2 ^ k))
        (fun i => if i < n then S i else decide (i = n)) := by exact_mod_cast h4
  rw [cut_weight hE hm h1 h2, cut_weight hE hm (by simp) (by simp)] at h5
  have e1 : energy E (pot (cand n B E t k)) = energy E (fun i => pot t i +
      if (minCut (n + 2) B (weight n E t (2 ^ k)) n (n + 1)).getD i false = true
      then 2 ^ k else 0) := by
    have : ∀ i < n, pot (cand n B E t k) i = pot t i +
      if (minCut (n + 2) B (weight n E t (2 ^ k)) n (n + 1)).getD i false = true
      then 2 ^ k else 0 := by
      intro i hi
      rw [pot, cand, List.getD_eq_getElem?_getD]
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
    exact energy_congr hE fun i hi j hj => by rw [this i hi, this j hj]
  have e2 : energy E (fun i => pot t i +
      if (if i < n then S i else decide (i = n)) = true then 2 ^ k else 0) =
      energy E (fun i => pot t i + if S i = true then 2 ^ k else 0) :=
    energy_congr hE fun i hi j hj => by simp only [hi, hj, ite_true]
  rw [e1, ← e2]
  linarith

/-! ### One step -/

theorem foldl_better (n B : ℕ) (E : List Arc) (t : List ℤ) (l : List ℕ) :
    ∀ b, energy E (pot (l.foldl (better n B E t) b)) ≤ energy E (pot b) ∧
      ∀ k ∈ l, energy E (pot (l.foldl (better n B E t) b)) ≤
        energy E (pot (cand n B E t k)) := by
  induction l with
  | nil => exact fun b => ⟨le_rfl, fun k hk => by simp at hk⟩
  | cons x l ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (better n B E t b x)
    have h3 : energy E (pot (better n B E t b x)) ≤ energy E (pot b) ∧
        energy E (pot (better n B E t b x)) ≤ energy E (pot (cand n B E t x)) := by
      unfold better
      split
      · next h => exact ⟨h.le, le_rfl⟩
      · next h => exact ⟨le_rfl, not_lt.mp h⟩
    refine ⟨h1.trans h3.1, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h1.trans h3.2
    · exact h2 k hk

theorem improve_length {n K B : ℕ} {E : List Arc} {t : List ℤ} (h : t.length = n) :
    (improve n K B E t).length = n := by
  have : ∀ (l : List ℕ) (b : List ℤ), b.length = n →
      (l.foldl (better n B E t) b).length = n := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih =>
      intro b hb
      refine ih _ ?_
      unfold better
      split
      · simp [cand]
      · exact hb
  exact this _ _ h

/-! ### The gain of one step bounds the possible gain -/

section gain
variable {n K : ℕ} {E : List Arc} {t : ℕ → ℤ} {δ : ℤ}

/-- Raising one set by `c < 2 ^ K` gains at most `K` times the best gain. -/
theorem gain_level (hδ : 0 ≤ δ) (S : ℕ → Bool) : ∀ K : ℕ, (∀ k < K, energy E t ≤
      energy E (fun i => t i + if S i = true then 2 ^ k else 0) + δ) →
    ∀ c < 2 ^ K, energy E t ≤
      energy E (fun i => t i + ((if S i = true then c else 0 : ℕ) : ℤ)) + K * δ := by
  intro K
  induction K with
  | zero =>
    intro _ c hc
    have : c = 0 := by simpa using hc
    subst this
    simp
  | succ K ih =>
    intro h c hc
    have ih' := ih fun k hk => h k (by omega)
    by_cases h1 : c < 2 ^ K
    · have := ih' c h1
      push_cast at this ⊢
      linarith
    · have h2 := energy_split E t (fun i => if S i = true then c else 0) (2 ^ K)
      have e1 : (fun i => t i + ((min (if S i = true then c else 0) (2 ^ K) : ℕ) : ℤ)) =
          fun i => t i + if S i = true then 2 ^ K else 0 := by
        funext i
        split
        · rw [min_eq_right (by omega)]; push_cast; rfl
        · simp
      have e2 : (fun i => t i + (((if S i = true then c else 0) - 2 ^ K : ℕ) : ℤ)) =
          fun i => t i + ((if S i = true then c - 2 ^ K else 0 : ℕ) : ℤ) := by
        funext i
        split <;> simp
      rw [e1, e2] at h2
      have h3 := ih' (c - 2 ^ K) (by rw [pow_succ] at hc; omega)
      have h4 := h K (by omega)
      push_cast at h2 h3 ⊢
      linarith

/-- Let all arcs join vertices below `n`, and let `δ ≥ 0` bound the gain of
raising any one set by `2 ^ k` with `k < K`. If the entries of `y` below `n` are
less than `2 ^ K` and have at most `m` distinct nonzero values, then raising by
`y` gains at most `m * K` times `δ`. -/
theorem gain_levels (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (hδ : 0 ≤ δ)
    (h : ∀ k < K, ∀ S : ℕ → Bool, energy E t ≤
      energy E (fun i => t i + if S i = true then 2 ^ k else 0) + δ) :
    ∀ (m : ℕ) (y : ℕ → ℕ), (∀ i < n, y i < 2 ^ K) →
      (((Finset.range n).image y).erase 0).card ≤ m →
      energy E t ≤ energy E (fun i => t i + (y i : ℤ)) + m * (K * δ) := by
  have hKδ : 0 ≤ (K : ℤ) * δ := by positivity
  intro m
  induction m with
  | zero =>
    intro y _ hc
    have h0 : ∀ i < n, y i = 0 := by
      intro i hi
      by_contra hne
      have : y i ∈ ((Finset.range n).image y).erase 0 :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)⟩
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)] at this
      simp at this
    rw [energy_congr hE (t := fun i => t i + (y i : ℤ)) (t' := t)
      fun i hi j hj => by simp [h0 i hi, h0 j hj]]
    simp
  | succ m ih =>
    intro y hy hc
    by_cases hem : (((Finset.range n).image y).erase 0).Nonempty
    · obtain ⟨c, hcm, hmin⟩ := Finset.exists_min_image _ id hem
      obtain ⟨hc0, hc1⟩ := Finset.mem_erase.mp hcm
      obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hc1
      have hmin' : ∀ i < n, y i ≠ 0 → y i0 ≤ y i := fun i hi hne =>
        hmin _ (Finset.mem_erase.mpr
          ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)⟩)
      have h1 := energy_split E t y (y i0)
      have h2 := gain_level (E := E) (t := t) hδ (fun i => decide (y i ≠ 0)) K
        (fun k hk => h k hk _) (y i0) (hy i0 (Finset.mem_range.mp hi0))
      have h3 := ih (fun i => y i - y i0) (fun i hi => by have := hy i hi; omega) (by
        have hsub : ((Finset.range n).image fun i => y i - y i0).erase 0 ⊆
            ((((Finset.range n).image y).erase 0).erase (y i0)).image (· - y i0) := by
          intro x hx
          obtain ⟨hx0, hx1⟩ := Finset.mem_erase.mp hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
          refine Finset.mem_image.mpr ⟨y i, ?_, rfl⟩
          refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_image_of_mem _ hi⟩⟩
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hcm] at this
        omega)
      have e1 : energy E (fun i => t i + ((min (y i) (y i0) : ℕ) : ℤ)) =
          energy E (fun i => t i +
            ((if decide (y i ≠ 0) = true then y i0 else 0 : ℕ) : ℤ)) := by
        have : ∀ i < n, min (y i) (y i0) =
            if decide (y i ≠ 0) = true then y i0 else 0 := by
          intro i hi
          by_cases hz : y i = 0
          · simp [hz]
          · have := hmin' i hi hz
            simp [hz, this]
        exact energy_congr hE fun i hi j hj => by rw [this i hi, this j hj]
      rw [e1] at h1
      push_cast at h1 h2 h3 ⊢
      linarith
    · have := ih y hy (by rw [Finset.not_nonempty_iff_eq_empty.mp hem]; simp)
      push_cast
      linarith

/-- A bound on the gain between two potentials of spread at most `T`. -/
theorem gain_le (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (hδ : 0 ≤ δ)
    (h : ∀ k < K, ∀ S : ℕ → Bool, energy E t ≤
      energy E (fun i => t i + if S i = true then 2 ^ k else 0) + δ)
    {t' : ℕ → ℤ} {T : ℤ} (hK : 2 * T < 2 ^ K)
    (h1 : ∀ i < n, ∀ j < n, |t i - t j| ≤ T)
    (h2 : ∀ i < n, ∀ j < n, |t' i - t' j| ≤ T) :
    energy E t ≤ energy E t' + (n * K : ℕ) * δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [energy_congr hE (t' := t') fun i hi => absurd hi (Nat.not_lt_zero i)]
    simp
  · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.range n)
      (fun i => t' i - t i) ⟨0, Finset.mem_range.mpr hn⟩
    have hmin' : ∀ i < n, t' i0 - t i0 ≤ t' i - t i := fun i hi =>
      hmin i (Finset.mem_range.mpr hi)
    have hy : ∀ i < n, ((t' i - t i - (t' i0 - t i0)).toNat : ℤ) =
        t' i - t i - (t' i0 - t i0) := fun i hi =>
      Int.toNat_of_nonneg (by have := hmin' i hi; omega)
    have h3 := gain_levels hE hδ h n
      (fun i => (t' i - t i - (t' i0 - t i0)).toNat) (fun i hi => by
        have a1 := abs_le.mp (h1 i hi i0 (Finset.mem_range.mp hi0))
        have a2 := abs_le.mp (h2 i hi i0 (Finset.mem_range.mp hi0))
        have a3 := hy i hi
        zify
        rw [a3]
        linarith [a1.1, a2.2])
      (((Finset.card_erase_le).trans Finset.card_image_le).trans (by simp))
    have h4 : energy E (fun i => t i + ((t' i - t i - (t' i0 - t i0)).toNat : ℤ)) =
        energy E t' :=
      energy_congr hE fun i hi j hj => by rw [hy i hi, hy j hj]; ring
    rw [h4] at h3
    push_cast
    linarith

end gain

/-! ### Convergence -/

/-- A sequence whose decrease is at least a fraction `1 / N` of its excess
over `e` halves that excess in `N` steps. -/
theorem halving {f : ℕ → ℤ} {e : ℤ} {N : ℕ} (h1 : ∀ k, f (k + 1) ≤ f k)
    (h2 : ∀ k, f k ≤ e + N * (f k - f (k + 1))) (hN : 0 < N) (R : ℕ) :
    2 ^ R * (f (N * R) - e) ≤ f 0 - e := by
  have hanti : Antitone f := antitone_nat_of_succ_le h1
  induction R with
  | zero => simp
  | succ R ih =>
    have h3 : ∀ m ≤ N, (m : ℤ) * (f (N * R + N) - e) ≤
        N * (f (N * R) - f (N * R + m)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have a1 := ihm (by omega)
        have a2 := h2 (N * R + m)
        have a3 : f (N * R + N) ≤ f (N * R + m) := hanti (by omega)
        rw [← add_assoc]
        push_cast
        linarith
    have h4 := h3 N le_rfl
    have h5 : f (N * R + N) - e ≤ f (N * R) - f (N * R + N) :=
      le_of_mul_le_mul_left h4 (by exact_mod_cast hN)
    have h6 : (0 : ℤ) < 2 ^ R := by positivity
    rw [mul_add, mul_one, pow_succ]
    nlinarith

/-- The descent returns `n` values and reaches the least energy. Here all arcs
join vertices below `n`, `T` bounds the spread of all potentials that are no
worse than `t0`, `2 ^ K` exceeds `2 * T`, `2 ^ R` exceeds the starting energy,
and the minimum cuts use `B` bits, where `2 ^ B` exceeds `2 ^ (K + 1)` times the
sum of the unit costs. -/
theorem descend_spec {n K B R : ℕ} {E : List Arc} {t0 : List ℤ} {T : ℤ}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n)
    (hbox : ∀ t : ℕ → ℤ, energy E t ≤ energy E (pot t0) →
      ∀ i < n, ∀ j < n, |t i - t j| ≤ T)
    (hK : 2 * T < 2 ^ K)
    (hB : 2 * (E.map fun e => e.2.2.1).sum * 2 ^ K < 2 ^ B)
    (hR : energy E (pot t0) < 2 ^ R) :
    (descend n K B R E t0).length = n ∧
      ∀ t : ℕ → ℤ, energy E (pot (descend n K B R E t0)) ≤ energy E t := by
  let g : ℕ → List ℤ := fun k => (List.range k).foldl
    (fun t _ => improve n K B E t) ((List.range n).map (pot t0))
  have g0 : energy E (pot (g 0)) = energy E (pot t0) := by
    have : ∀ i < n, pot (g 0) i = pot t0 i := by
      intro i hi
      change ((List.range n).map (pot t0)).getD i 0 = _
      simp [List.getD_eq_getElem?_getD, hi]
    exact energy_congr hE fun i hi j hj => by rw [this i hi, this j hj]
  have gs : ∀ k, g (k + 1) = improve n K B E (g k) := by
    intro k
    change (List.range (k + 1)).foldl _ _ = _
    rw [List.range_succ, List.foldl_append]
    rfl
  have h1 : ∀ k, energy E (pot (g (k + 1))) ≤ energy E (pot (g k)) := by
    intro k; rw [gs]; exact (foldl_better n B E (g k) _ _).1
  have h0 : ∀ k, energy E (pot (g k)) ≤ energy E (pot t0) := by
    intro k
    rw [← g0]
    exact antitone_nat_of_succ_le (f := fun k => energy E (pot (g k))) h1 (Nat.zero_le k)
  refine ⟨?_, fun t => ?_⟩
  · have : ∀ k, (g k).length = n := by
      intro k
      induction k with
      | zero => simp [g]
      | succ k ih => rw [gs]; exact improve_length ih
    exact this _
  · have h2 : ∀ k, energy E (pot (g k)) ≤ energy E t +
        (n * K : ℕ) * (energy E (pot (g k)) - energy E (pot (g (k + 1)))) := by
      intro k
      have hδ := sub_nonneg.mpr (h1 k)
      by_cases ht : energy E t ≤ energy E (pot t0)
      · refine gain_le hE hδ (fun j hj S => ?_) hK (hbox _ (h0 k)) (hbox _ ht)
        have a1 := (foldl_better n B E (g k) (List.range K) (g k)).2 j
          (List.mem_range.mpr hj)
        have a2 := cand_le hE hj hB (g k) S
        have a3 : energy E (pot (g (k + 1))) ≤ energy E (pot (cand n B E (g k) j)) := by
          rw [gs]; exact a1
        linarith
      · have := h0 k
        have : 0 ≤ ((n * K : ℕ) : ℤ) *
          (energy E (pot (g k)) - energy E (pot (g (k + 1)))) := by positivity
        linarith
    change energy E (pot (g (n * K * R))) ≤ _
    rcases Nat.eq_zero_or_pos (n * K) with hN | hN
    · have := h2 (n * K * R)
      rw [hN] at this ⊢
      simpa using this
    · have h3 := halving (f := fun k => energy E (pot (g k))) h1 h2 hN R
      have h4 : energy E (pot (g 0)) - energy E t < 2 ^ R := by
        rw [g0]; linarith [energy_nonneg E t]
      have h5 : (0 : ℤ) < 2 ^ R := by positivity
      by_contra hc
      have h6 : 1 ≤ energy E (pot (g (n * K * R))) - energy E t := by omega
      have := mul_le_mul_of_nonneg_left h6 h5.le
      linarith

end DynamicFlows
