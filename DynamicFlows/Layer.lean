/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Solver

/-! One transition problem on plain lists. The linear terms become positive
parts with large offsets around an anchor, so the integer descent applies. -/

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- Objective of one arc from i to j with sides given by bits. -/
def rawArc (A B : ℕ → Bool) (i j : ℕ) (d : ℤ) (t : ℕ → ℤ) : ℤ :=
  if A i = true then (if B j = true ∧ A j = false then t j - d else 0)
  else if B i = true then
    (if A j = true then 0 else if B j = true then max 0 (t j - t i - d) else -t i)
  else 0

/-- Objective of a transition on a list of arcs. -/
def rawForm (A B : ℕ → Bool) (E : List Arc) (t : ℕ → ℤ) : ℤ :=
  (E.map fun e => (e.2.2.1 : ℤ) * rawArc A B e.1 e.2.1 e.2.2.2 t).sum

/-- Solver arcs of one network arc. -/
def part (A B : ℕ → Bool) (a : ℕ) (K : ℤ) (e : Arc) : List Arc :=
  if A e.1 = true then
    (if B e.2.1 = true ∧ A e.2.1 = false then [(a, e.2.1, e.2.2.1, e.2.2.2 - K)] else [])
  else if B e.1 = true then
    (if A e.2.1 = true then [] else if B e.2.1 = true then [e] else [(e.1, a, e.2.2.1, -K)])
  else []

/-- Arcs that keep every vertex near the anchor. -/
def boxArcs (n a : ℕ) (K : ℤ) : List Arc :=
  (List.range n).flatMap fun v => [(a, v, 1, K), (v, a, 1, K)]

/-- Constant added by the offsets of one arc. -/
def shift (A B : ℕ → Bool) (K : ℤ) (e : Arc) : ℤ :=
  if A e.1 = true then (if B e.2.1 = true ∧ A e.2.1 = false then e.2.2.1 * K else 0)
  else if B e.1 = true then
    (if A e.2.1 = true then 0 else if B e.2.1 = true then 0 else e.2.2.1 * K)
  else 0

theorem energyCons (e : Arc) (E : List Arc) (t : ℕ → ℤ) :
    energy (e :: E) t = e.2.2.1 * max 0 (t e.2.1 - t e.1 - e.2.2.2) + energy E t := by
  simp [energy]

theorem energyAppend (E F : List Arc) (t : ℕ → ℤ) :
    energy (E ++ F) t = energy E t + energy F t := by
  simp [energy]

theorem energyNil (t : ℕ → ℤ) : energy [] t = 0 := by simp [energy]

theorem energyFlat {β : Type*} (l : List β) (f : β → List Arc) (t : ℕ → ℤ) :
    energy (l.flatMap f) t = (l.map fun x => energy (f x) t).sum := by
  induction l with
  | nil => simp [energy]
  | cons x l ih => rw [List.flatMap_cons, energyAppend, ih, List.map_cons, List.sum_cons]

theorem partLower (A B : ℕ → Bool) (a : ℕ) (K : ℤ) (e : Arc) (t : ℕ → ℤ) :
    e.2.2.1 * rawArc A B e.1 e.2.1 e.2.2.2 (fun v => t v - t a) + shift A B K e ≤
      energy (part A B a K e) t := by
  obtain ⟨i, j, w, d⟩ := e
  have hw : (0 : ℤ) ≤ w := Int.natCast_nonneg w
  unfold rawArc shift part
  dsimp only
  split_ifs <;> simp only [energyCons, energyNil, mul_zero, add_zero, le_refl]
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    omega
  · refine mul_le_mul_of_nonneg_left ?_ hw
    omega
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    omega

theorem partEq {A B : ℕ → Bool} {a : ℕ} {K : ℤ} {e : Arc} {t : ℕ → ℤ} {M : ℤ}
    (hd : |e.2.2.2| ≤ M) (h0 : 0 ≤ M) (hi : |t e.1 - t a| ≤ K - M) (hj : |t e.2.1 - t a| ≤ K - M) :
    energy (part A B a K e) t =
      e.2.2.1 * rawArc A B e.1 e.2.1 e.2.2.2 (fun v => t v - t a) + shift A B K e := by
  obtain ⟨i, j, w, d⟩ := e
  have h1 := abs_le.mp hd
  have h2 := abs_le.mp hi
  have h3 := abs_le.mp hj
  unfold rawArc shift part
  dsimp only at *
  split_ifs <;> simp only [energyCons, energyNil, mul_zero, add_zero]
  · rw [← mul_add]
    congr 1
    omega
  · congr 1
    omega
  · rw [← mul_add]
    congr 1
    omega

theorem boxNonneg (n a : ℕ) (K : ℤ) (t : ℕ → ℤ) : 0 ≤ energy (boxArcs n a K) t :=
  energy_nonneg _ _

theorem boxZero {n a : ℕ} {K : ℤ} {t : ℕ → ℤ} (h : ∀ v < n, |t v - t a| ≤ K) :
    energy (boxArcs n a K) t = 0 := by
  unfold boxArcs
  rw [energyFlat]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have := abs_le.mp (h v (List.mem_range.mp hv))
  simp only [energyCons, energyNil]
  rw [max_eq_left (by omega), max_eq_left (by omega)]
  simp

theorem boxBound {n a : ℕ} {K : ℤ} {t : ℕ → ℤ} {v : ℕ} (hv : v < n) :
    |t v - t a| - K ≤ energy (boxArcs n a K) t := by
  unfold boxArcs
  rw [energyFlat]
  have le := List.single_le_sum (l := (List.range n).map fun x =>
    energy [(a, x, 1, K), (x, a, 1, K)] t)
    (fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact energy_nonneg _ _) _
    (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  refine le_trans ?_ le
  simp only [energyCons, energyNil]
  push_cast
  rcases abs_cases (t v - t a) with h | h <;> omega

/-- The solver input of a transition. -/
def netArcs (A B : ℕ → Bool) (n a : ℕ) (K : ℤ) (E : List Arc) : List Arc :=
  E.flatMap (part A B a K) ++ boxArcs n a K

theorem netLower (A B : ℕ → Bool) (n a : ℕ) (K : ℤ) (E : List Arc) (t : ℕ → ℤ) :
    rawForm A B E (fun v => t v - t a) + (E.map (shift A B K)).sum ≤
      energy (netArcs A B n a K E) t := by
  unfold netArcs rawForm
  rw [energyAppend, energyFlat, ← List.sum_map_add]
  have := List.sum_le_sum (l := E) fun e _ => partLower A B a K e t
  linarith [boxNonneg n a K t]

theorem netEq {A B : ℕ → Bool} {n a : ℕ} {K M : ℤ} {E : List Arc} {t : ℕ → ℤ}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ |e.2.2.2| ≤ M) (h0 : 0 ≤ M)
    (ht : ∀ v < n, |t v - t a| ≤ K - M) :
    energy (netArcs A B n a K E) t =
      rawForm A B E (fun v => t v - t a) + (E.map (shift A B K)).sum := by
  unfold netArcs rawForm
  rw [energyAppend, energyFlat, ← List.sum_map_add, boxZero fun v hv => (ht v hv).trans (by omega),
    add_zero]
  exact congrArg List.sum (List.map_congr_left fun e he =>
    partEq (hE e he).2.2 h0 (ht _ (hE e he).1) (ht _ (hE e he).2.1))

/-- Solver call for one arc list with K bounding the box. -/
def drift (n K : ℕ) (F : List Arc) : List ℤ :=
  let t0 := List.replicate n (0 : ℤ)
  let R := (energy F (pot t0)).toNat
  let k := Nat.size (4 * (K + R))
  descend n k (Nat.size (2 * (F.map fun e => e.2.2.1).sum * 2 ^ k)) (Nat.size R) F t0

/-- Times relative to the anchor. -/
def recenter (n a : ℕ) (u : List ℤ) : List ℤ := (List.range n).map fun v => pot u v - pot u a

/-- Solver call for one transition, normalized at the anchor. -/
def solve (A B : ℕ → Bool) (n a K : ℕ) (E : List Arc) : List ℤ :=
  recenter n a (drift n K (netArcs A B n a K E))

theorem potMap (n : ℕ) (f : ℕ → ℤ) {v : ℕ} (hv : v < n) :
    pot ((List.range n).map f) v = f v := by
  simp [pot, List.getD_eq_getElem?_getD, hv]

theorem rawCongr {A B : ℕ → Bool} {n : ℕ} {E : List Arc} {t u : ℕ → ℤ}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n) (h : ∀ v < n, t v = u v) :
    rawForm A B E t = rawForm A B E u := by
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  unfold rawArc
  rw [h _ (hE e he).1, h _ (hE e he).2]

/-- Let the anchor and all arc ends lie below `n`, and let `M ≥ 0` bound the
absolute offsets. The solver call returns optimal times with the anchor at zero
whenever some such optimum has its first `n` entries at most `K - M` in absolute
value. -/
theorem solveSpec {A B : ℕ → Bool} {n a K : ℕ} {M : ℤ} {E : List Arc} (ha : a < n)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ |e.2.2.2| ≤ M) (h0 : 0 ≤ M)
    (opt : ∃ u : ℕ → ℤ, u a = 0 ∧ (∀ v < n, |u v| ≤ K - M) ∧
      ∀ t, t a = 0 → rawForm A B E u ≤ rawForm A B E t) :
    (solve A B n a K E).length = n ∧ pot (solve A B n a K E) a = 0 ∧
      ∀ t, t a = 0 → rawForm A B E (pot (solve A B n a K E)) ≤ rawForm A B E t := by
  set F := netArcs A B n a K E with hF
  set t0 := List.replicate n (0 : ℤ)
  set R := (energy F (pot t0)).toNat with hR
  set k := Nat.size (4 * (K + R)) with hk
  set b := Nat.size (2 * (F.map fun e => e.2.2.1).sum * 2 ^ k) with hb
  have eR : (R : ℤ) = energy F (pot t0) := Int.toNat_of_nonneg (energy_nonneg _ _)
  have mem : ∀ e ∈ F, e.1 < n ∧ e.2.1 < n := by
    intro e he
    rw [hF, netArcs, List.mem_append, List.mem_flatMap] at he
    rcases he with ⟨x, hx, he⟩ | he
    · obtain ⟨h1, h2, _⟩ := hE x hx
      unfold part at he
      split_ifs at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he <;> subst he <;>
        exact ⟨by assumption, by assumption⟩
    · unfold boxArcs at he
      obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
      have := List.mem_range.mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨ha, this⟩
      · exact ⟨this, ha⟩
  obtain ⟨_, best⟩ := descend_spec (n := n) (K := k) (B := b) (R := Nat.size R) (E := F)
    (t0 := t0) (T := 2 * (K + R)) mem (by
      intro t ht i hi j hj
      have low (v : ℕ) (hv : v < n) : |t v - t a| ≤ K + R := by
        have h1 := boxBound (a := a) (K := K) (t := t) hv
        have h2 : energy (boxArcs n a K) t ≤ energy F t := by
          rw [hF, netArcs, energyAppend]
          linarith [energy_nonneg (E.flatMap (part A B a K)) t]
        omega
      have h1 := abs_le.mp (low i hi)
      have h2 := abs_le.mp (low j hj)
      exact abs_le.mpr ⟨by omega, by omega⟩)
    (by
      have := Nat.lt_size_self (4 * (K + R))
      rw [← hk] at this
      have : ((4 * (K + R) : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at this
      linarith)
    (Nat.lt_size_self _)
    (by
      rw [← eR]
      exact_mod_cast Nat.lt_size_self R)
  set u := descend n k b (Nat.size R) F t0 with hu
  have def' : solve A B n a K E = (List.range n).map fun v => pot u v - pot u a := rfl
  rw [def']
  refine ⟨by simp, by rw [potMap _ _ ha, sub_self], fun t ht => ?_⟩
  obtain ⟨w, w0, wb, wm⟩ := opt
  rw [rawCongr (fun e he => ⟨(hE e he).1, (hE e he).2.1⟩) fun v hv =>
    potMap n (fun v => pot u v - pot u a) hv]
  have h1 := netLower A B n a K E (pot u)
  have h2 := netEq (A := A) (B := B) (a := a) (K := K) (t := w) hE h0
    (by simpa only [w0, sub_zero] using wb)
  simp only [w0, sub_zero] at h2
  have h3 := best w
  have h4 := wm t ht
  rw [← hF] at h1 h2
  linarith

end DynamicFlows
end
end
