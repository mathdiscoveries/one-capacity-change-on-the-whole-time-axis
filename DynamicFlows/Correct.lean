/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Algorithm
public import DynamicFlows.Energy
public import DynamicFlows.General

/-! Correctness of the algorithm on the data of a network. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net}

/-! ### Scaling -/

theorem scaledCast {W : ℕ} {r : ℚ} (h0 : 0 ≤ r) (hd : r.den ∣ W) :
    (NetData.scaled W r : ℚ) = r * W := by
  obtain ⟨k, rfl⟩ := hd
  have e : r * ((r.den * k : ℕ) : ℚ) = ((r.num * k : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have p : 0 ≤ r.num * (k : ℤ) := mul_nonneg (Rat.num_nonneg.mpr h0) (Int.natCast_nonneg k)
  unfold NetData.scaled
  rw [e, Rat.num_intCast]
  exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (Int.toNat_of_nonneg p)

/-- Scaling factor of the rates. -/
def Net.unit (N : Net) : ℕ := N.data.capUnit

/-- Scaling factor of the delays. -/
def Net.grid (N : Net) : ℕ := N.data.delayUnit

/-- Integer delays. -/
def Net.steps (N : Net) (e : Fin N.m) : ℕ := NetData.scaled N.grid (N.delay e)

theorem prodPos {β : Type*} (l : List β) (f : β → ℚ) : 0 < (l.map fun a => (f a).den).prod :=
  List.prod_pos fun a h => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    exact (f b).den_pos

theorem unitPos (N : Net) : 0 < N.unit :=
  Nat.mul_pos (prodPos _ _) (Rat.den_pos _)

theorem gridPos (N : Net) : 0 < N.grid := prodPos _ _

theorem capCast (N : Net) (e : Fin N.m) :
    (NetData.scaled N.unit (N.cap e) : ℚ) = N.cap e * N.unit := by
  refine scaledCast (N.capNonneg e) (Dvd.dvd.mul_right (List.dvd_prod ?_) _)
  exact List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨e, rfl⟩, rfl⟩

theorem newCast (N : Net) : (N.data.newRate : ℚ) = N.newCap * N.unit :=
  scaledCast N.newNonneg (Dvd.intro_left _ rfl)

theorem stepsCast (N : Net) (e : Fin N.m) : (N.steps e : ℚ) = N.delay e * N.grid := by
  refine scaledCast (N.delayNonneg e) (List.dvd_prod ?_)
  exact List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨e, rfl⟩, rfl⟩

theorem movedData (N : Net) : N.data.moved = ((N.src N.changed).val, (N.dst N.changed).val,
    N.delay N.changed, N.cap N.changed) := by
  simp [NetData.moved, Net.data, List.getD_eq_getElem?_getD]

theorem oldCast (N : Net) : (N.data.oldRate : ℚ) = N.cap N.changed * N.unit := by
  unfold NetData.oldRate
  rw [movedData]
  exact capCast N N.changed

/-! ### Arcs -/

theorem arcsData (N : Net) (r : ℕ) (c : ℤ) : N.data.arcs r c = List.ofFn fun e =>
    ((N.src e).val, (N.dst e).val,
      if e = N.changed then r else NetData.scaled N.unit (N.cap e), c * (N.steps e : ℤ)) := by
  refine List.ext_getElem (by simp [NetData.arcs, Net.data]) fun i h1 h2 => ?_
  simp [NetData.arcs, Net.data, Fin.ext_iff, Net.steps, Net.grid, Net.unit]

theorem arcsMem {r : ℕ} {c : ℤ} {e : Arc} (h : e ∈ N.data.arcs r c) : ∃ i : Fin N.m,
    e = ((N.src i).val, (N.dst i).val,
      if i = N.changed then r else NetData.scaled N.unit (N.cap i), c * (N.steps i : ℤ)) := by
  rw [arcsData] at h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact ⟨i, rfl⟩

theorem weightCast {r : ℕ} {p : ℚ} (hr : (r : ℚ) = p * N.unit) (e : Fin N.m) :
    ((if e = N.changed then r else NetData.scaled N.unit (N.cap e) : ℕ) : ℚ) =
      N.weight p e * N.unit := by
  unfold Net.weight
  split_ifs
  · exact hr
  · exact capCast N e

/-! ### Vertex sets as bits -/

def sideOf (N : Net) (S : ℕ → Bool) : SourceSide N := Finset.univ.filter fun v => S v.val = true

theorem memSide {S : ℕ → Bool} {v : Fin N.n} : v ∈ sideOf N S ↔ S v.val = true := by
  simp [sideOf]

theorem notMemSide {S : ℕ → Bool} {v : Fin N.n} : v ∉ sideOf N S ↔ S v.val = false := by
  simp [sideOf]

/-- Bits of a vertex set. -/
def bitsOf (T : SourceSide N) (v : ℕ) : Bool := decide (∃ h : v < N.n, (⟨v, h⟩ : Fin N.n) ∈ T)

theorem sideBits (T : SourceSide N) : sideOf N (bitsOf T) = T := by
  ext v
  simp [memSide, bitsOf]

theorem crossingRate {r : ℕ} {p : ℚ} (hr : (r : ℚ) = p * N.unit) (S : ℕ → Bool) (c : ℤ) :
    (crossing S (N.data.arcs r c) : ℚ) = N.atRate p (sideOf N S) * N.unit := by
  unfold crossing Net.atRate
  rw [arcsData, List.map_ofFn, List.sum_ofFn, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have w := weightCast hr e
  unfold Net.weight at w
  simp only [Function.comp, memSide, Bool.not_eq_true]
  by_cases h : S (N.src e).val = true ∧ S (N.dst e).val = false
  · simp only [h, and_self, ite_true]
    exact w
  · simp only [h, ite_false, Nat.cast_zero, zero_mul]

theorem rawNet {r : ℕ} {p : ℚ} (hr : (r : ℚ) = p * N.unit) (A B : ℕ → Bool) {c : ℤ}
    {d : Fin N.m → ℤ} (hd : ∀ e, d e = c * N.steps e) (t : ℕ → ℤ) :
    (rawForm A B (N.data.arcs r c) t : ℚ) =
      N.form p d (sideOf N A) (sideOf N B) (fun v => t v.val) * N.unit := by
  unfold rawForm Net.form
  rw [arcsData, List.map_ofFn, List.sum_ofFn, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have w := weightCast hr e
  have a : rawArc A B (N.src e).val (N.dst e).val (c * N.steps e) t =
      arcForm (sideOf N A) (sideOf N B) (N.src e) (N.dst e) (d e) (fun v => t v.val) := by
    unfold rawArc arcForm
    simp only [memSide, Bool.not_eq_true, hd]
  simp only [Function.comp, a]
  rw [Int.cast_mul, Int.cast_natCast, w]
  ring

/-! ### Extreme cuts -/

theorem tallyCard (S : ℕ → Bool) (least : Bool) :
    tally N.n least S = (Finset.univ.filter fun v : Fin N.n => S v.val = least).card := by
  unfold tally
  rw [Finset.sum_range, Finset.card_filter]

theorem arcsRange {r : ℕ} {c : ℤ} : ∀ e ∈ N.data.arcs r c, e.1 < N.n ∧ e.2.1 < N.n := by
  intro e h
  obtain ⟨i, rfl⟩ := arcsMem h
  exact ⟨(N.src i).isLt, (N.dst i).isLt⟩

theorem extremeOpt {r : ℕ} {p : ℚ} (hr : (r : ℚ) = p * N.unit) (hp : 0 ≤ p) (least : Bool) :
    let X := sideOf N (bitAt (extreme N.n N.s.val N.t.val least (N.data.arcs r 1)))
    N.opt p X ∧ ∀ S, N.opt p S → if least = true then X ⊆ S else S ⊆ X := by
  intro X
  have W : (0 : ℚ) < N.unit := by exact_mod_cast unitPos N
  obtain ⟨hs, ht, best⟩ := extremeSpec (n := N.n) N.s.isLt N.t.isLt
    (fun h => N.distinct (Fin.ext h)) least (arcsRange (N := N) (r := r) (c := 1))
  have adm : N.admissible X := ⟨memSide.mpr hs, notMemSide.mpr ht⟩
  have cmp (T : SourceSide N) (hT : N.admissible T) := best (bitsOf T)
    (memSide.mp ((sideBits T).symm ▸ hT.1)) (notMemSide.mp ((sideBits T).symm ▸ hT.2))
  have cr (T : SourceSide N) : (crossing (bitsOf T) (N.data.arcs r 1) : ℚ) =
      N.atRate p T * N.unit := by rw [crossingRate hr, sideBits]
  have cx : (crossing (bitAt (extreme N.n N.s.val N.t.val least (N.data.arcs r 1)))
      (N.data.arcs r 1) : ℚ) = N.atRate p X * N.unit := crossingRate hr _ 1
  have opt : N.opt p X := ⟨adm, fun T hT => by
    have h := (cmp T hT).1
    have h' : (crossing (bitAt (extreme N.n N.s.val N.t.val least (N.data.arcs r 1)))
      (N.data.arcs r 1) : ℚ) ≤ crossing (bitsOf T) (N.data.arcs r 1) := by exact_mod_cast h
    rw [cx, cr] at h'
    exact le_of_mul_le_mul_right h' W⟩
  have tie (T : SourceSide N) (hT : N.opt p T) :
      tally N.n least (bitAt (extreme N.n N.s.val N.t.val least (N.data.arcs r 1))) ≤
        tally N.n least (bitsOf T) := by
    refine (cmp T hT.1).2 ?_
    have e : N.atRate p T = N.atRate p X := le_antisymm (hT.2 X adm) (opt.2 T hT.1)
    have : (crossing (bitsOf T) (N.data.arcs r 1) : ℚ) =
        crossing (bitAt (extreme N.n N.s.val N.t.val least (N.data.arcs r 1)))
          (N.data.arcs r 1) := by rw [cx, cr, e]
    exact_mod_cast this
  refine ⟨opt, fun S hS => ?_⟩
  obtain ⟨Lo, Hi, oL, oH, ext⟩ := extremeMinima N p hp
  cases least with
  | true =>
    have t := tie Lo oL
    rw [tallyCard, tallyCard] at t
    have e : Lo = X := Finset.eq_of_subset_of_card_le (ext X opt).1
      (t.trans_eq (congrArg Finset.card (sideBits Lo)))
    rw [ite_eq_left rfl, ← e]
    exact (ext S hS).1
  | false =>
    have t := tie Hi oH
    rw [tallyCard, tallyCard] at t
    have cH : (Finset.univ.filter fun v : Fin N.n => bitsOf Hi v.val = false) = Hiᶜ := by
      ext v
      rw [Finset.mem_filter, Finset.mem_compl, ← notMemSide, sideBits]
      simp
    have cX : (Finset.univ.filter fun v : Fin N.n => bitAt (extreme N.n N.s.val N.t.val false
        (N.data.arcs r 1)) v.val = false) = Xᶜ := by
      ext v
      rw [Finset.mem_filter, Finset.mem_compl, ← notMemSide]
      simp [X]
    rw [cH, cX] at t
    have e : Hiᶜ = Xᶜ := Finset.eq_of_subset_of_card_le
      (Finset.compl_subset_compl.mpr (ext X opt).2) t
    rw [ite_eq_right (by decide), ← compl_injective e]
    exact (ext S hS).2

/-! ### Transition problems -/

theorem delaySumData (N : Net) : N.data.delaySum = ∑ e, N.steps e := by
  change ((List.ofFn _).map _).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem stepsLe (e : Fin N.m) : N.steps e ≤ N.data.delaySum := by
  rw [delaySumData]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

theorem solveNet {r : ℕ} {p : ℚ} (hr : (r : ℚ) = p * N.unit) {A B : ℕ → Bool} {a : Fin N.n}
    (tight : Tight N p (sideOf N A) (sideOf N B) a) {c : ℤ} (hc : |c| = 1) {d : Fin N.m → ℤ}
    (hd : ∀ e, d e = c * N.steps e) :
    let u := pot (solve A B N.n a.val N.data.reach (N.data.arcs r c))
    u a.val = 0 ∧ ∀ t : Fin N.n → ℤ, t a = 0 →
      N.form p d (sideOf N A) (sideOf N B) (fun v => u v.val) ≤
        N.form p d (sideOf N A) (sideOf N B) t := by
  intro u
  have W : (0 : ℚ) < N.unit := by exact_mod_cast unitPos N
  have bound (e : Fin N.m) : |c * (N.steps e : ℤ)| ≤ N.data.delaySum := by
    rw [abs_mul, hc, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast stepsLe e
  obtain ⟨w, w0, wb, wm⟩ := formMinimum tight (d := d) (M := N.data.delaySum)
    fun e => (hd e).symm ▸ bound e
  let ex (t : Fin N.n → ℤ) (v : ℕ) : ℤ := if h : v < N.n then t ⟨v, h⟩ else 0
  have exFin (t : Fin N.n → ℤ) : (fun v : Fin N.n => ex t v.val) = t := by
    funext v
    simp [ex]
  have cast (t : ℕ → ℤ) := rawNet (N := N) hr A B hd t
  have le (t t' : ℕ → ℤ) (h : N.form p d (sideOf N A) (sideOf N B) (fun v => t v.val) ≤
      N.form p d (sideOf N A) (sideOf N B) (fun v => t' v.val)) :
      rawForm A B (N.data.arcs r c) t ≤ rawForm A B (N.data.arcs r c) t' := by
    have := mul_le_mul_of_nonneg_right h W.le
    rw [← cast, ← cast] at this
    exact_mod_cast this
  obtain ⟨_, z, best⟩ := solveSpec (A := A) (B := B) (K := N.data.reach)
    (M := N.data.delaySum) (E := N.data.arcs r c) a.isLt
    (fun e he => ⟨(arcsRange e he).1, (arcsRange e he).2, by
      obtain ⟨i, rfl⟩ := arcsMem he
      exact bound i⟩) (Int.natCast_nonneg _)
    ⟨ex w, by simp [ex, w0], fun v hv => by
      have := wb ⟨v, hv⟩
      have e : (N.data.reach : ℤ) - N.data.delaySum = N.n * ((N.data.delaySum : ℤ) + 1) := by
        have : N.data.reach = N.n * (N.data.delaySum + 1) + N.data.delaySum := rfl
        rw [this]; push_cast; ring
      rw [e]
      simpa [ex, hv] using this, fun t ht => le _ _ (by
        rw [exFin]
        exact wm _ ht)⟩
  refine ⟨z, fun t ht => ?_⟩
  have h := best (ex t) (by simp [ex, ht])
  have h' : (rawForm A B (N.data.arcs r c) u : ℚ) ≤ rawForm A B (N.data.arcs r c) (ex t) := by
    exact_mod_cast h
  rw [cast, cast, exFin] at h'
  exact le_of_mul_le_mul_right h' W

/-! ### The balanced rate -/

/-- Lower and upper cuts found by the algorithm. -/
def Net.lowSide (N : Net) : SourceSide N := sideOf N (bitAt N.data.low)
def Net.highSide (N : Net) : SourceSide N := sideOf N (bitAt N.data.high)

/-- Balancing rate found by the algorithm. -/
def Net.middleRate (N : Net) : ℚ := min (N.cap N.changed) N.newCap +
  |N.atRate N.newCap N.highSide - N.atRate (N.cap N.changed) N.lowSide|

theorem balancedData (N : Net) : Balanced N N.middleRate
    (max (N.atRate (N.cap N.changed) N.lowSide) (N.atRate N.newCap N.highSide))
    (N.atRate (N.cap N.changed) N.lowSide) (N.atRate N.newCap N.highSide)
    N.lowSide N.highSide := by
  obtain ⟨ol, hl⟩ := extremeOpt (oldCast N) (N.capNonneg _) true
  obtain ⟨oh, hh⟩ := extremeOpt (newCast N) N.newNonneg false
  obtain ⟨a, b, c, d, e⟩ := balance N ⟨N.lowSide, ol, rfl⟩ ⟨N.highSide, oh, rfl⟩
  exact ⟨(le_min (N.capNonneg _) N.newNonneg).trans a, a, b, c, d, e, ol, oh, rfl, rfl,
    fun S s => hl S s, fun S s => hh S s⟩

theorem midCast (N : Net) : (N.data.midRate : ℚ) = N.middleRate * N.unit := by
  have W : (0 : ℚ) ≤ N.unit := Nat.cast_nonneg _
  have l : (N.data.lowValue : ℚ) = N.atRate (N.cap N.changed) N.lowSide * N.unit :=
    crossingRate (oldCast N) _ 1
  have h : (N.data.highValue : ℚ) = N.atRate N.newCap N.highSide * N.unit :=
    crossingRate (newCast N) _ 1
  unfold NetData.midRate Net.middleRate
  rw [Nat.cast_add, Nat.cast_sub min_le_max, Nat.cast_min, Nat.cast_max, Nat.cast_min,
    max_sub_min_eq_abs, oldCast, newCast, l, h, ← min_mul_of_nonneg _ _ W, ← sub_mul, abs_mul,
    abs_of_nonneg W, abs_sub_comm]
  ring

/-! ### The four layers -/

theorem bitRange {n : ℕ} (f : ℕ → Bool) {v : ℕ} (hv : v < n) :
    bitAt ((List.range n).map f) v = f v := by
  simp [bitAt, List.getD_eq_getElem?_getD, hv]

theorem sideBoth (N : Net) : sideOf N (bitAt N.data.both) = N.lowSide ∩ N.highSide := by
  ext v
  have : bitAt N.data.both v.val = (bitAt N.data.low v.val && bitAt N.data.high v.val) :=
    bitRange _ v.isLt
  rw [memSide, this, Finset.mem_inter, Bool.and_eq_true]
  exact and_congr memSide.symm memSide.symm

theorem sideFull (N : Net) : sideOf N (bitAt N.data.full) = Finset.univ := by
  ext v
  have : bitAt N.data.full v.val = true := by
    simp [bitAt, NetData.full, Net.data, List.getD_eq_getElem?_getD]
  simp [memSide, this]

theorem sideNil (N : Net) : sideOf N (bitAt []) = ∅ := by
  ext v
  simp [memSide, bitAt]

theorem potApply (l : List ℤ) (f : ℤ → ℤ) (h : f 0 = 0) (v : ℕ) :
    pot (l.map f) v = f (pot l v) := by
  unfold pot
  rw [← List.getD_map (f := f), h]

/-- Times read from a list. -/
def Net.read (N : Net) (l : List ℤ) (v : Fin N.n) : ℤ := pot l v.val

theorem layersData (N : Net) : Layers N N.steps N.middleRate N.lowSide N.highSide
    (N.read N.data.opening) (fun v => -N.read N.data.falling v) (N.read N.data.rising)
    (N.read N.data.closing) := by
  have b := balancedData N
  have one : |(1 : ℤ)| = 1 := by decide
  have neg : |(-1 : ℤ)| = 1 := by decide
  have t1 : Tight N (N.cap N.changed) (sideOf N (bitAt [])) (sideOf N (bitAt N.data.low)) N.s := by
    rw [sideNil]; exact tightFirst b.optL
  have t2 : Tight N N.middleRate (sideOf N (bitAt N.data.both)) (sideOf N (bitAt N.data.low))
      N.s := by
    rw [sideBoth]; exact tightMiddle Finset.inter_subset_left (b.optAt b.meetJoin.1 b.meetJoin.2.1) (b.optAt b.optL.1 b.atL)
  have t3 : Tight N N.middleRate (sideOf N (bitAt N.data.both)) (sideOf N (bitAt N.data.high))
      N.s := by
    rw [sideBoth]; exact tightMiddle Finset.inter_subset_right (b.optAt b.meetJoin.1 b.meetJoin.2.1)
      (b.optAt b.optH.1 b.atH)
  have t4 : Tight N N.newCap (sideOf N (bitAt N.data.high)) (sideOf N (bitAt N.data.full)) N.t := by
    rw [sideFull]; exact tightLast b.optH
  obtain ⟨z1, m1⟩ := solveNet (oldCast N) t1 one (d := fun e => N.steps e) fun e => (one_mul _).symm
  obtain ⟨_, m2⟩ := solveNet (midCast N) t2 neg (d := fun e => -(N.steps e : ℤ))
    fun e => (neg_one_mul _).symm
  obtain ⟨_, m3⟩ := solveNet (midCast N) t3 one (d := fun e => N.steps e)
    fun e => (one_mul _).symm
  obtain ⟨z4, m4⟩ := solveNet (newCast N) t4 one (d := fun e => N.steps e)
    fun e => (one_mul _).symm
  rw [sideNil] at m1
  rw [sideBoth] at m2 m3
  rw [sideFull] at m4
  have y := layersOf b z1 z4 m1 m2 m3 m4
  have e1 : N.read N.data.opening = fun v => max (pot (solve (bitAt []) (bitAt N.data.low) N.n
      N.s.val N.data.reach (N.data.arcs N.data.oldRate 1)) v.val) 0 :=
    funext fun v => potApply _ (fun r => max r 0) rfl _
  have e4 : N.read N.data.closing = fun v => min (pot (solve (bitAt N.data.high)
      (bitAt N.data.full) N.n N.t.val N.data.reach (N.data.arcs N.data.newRate 1)) v.val) 0 :=
    funext fun v => potApply _ (fun r => min r 0) rfl _
  rw [e1, e4]
  exact y

/-! ### The output -/

theorem interceptData (N : Net) : N.data.intercept = 1 / (N.grid : ℚ) *
    N.charges N.steps N.middleRate N.lowSide N.highSide (N.read N.data.opening)
      (fun v => -N.read N.data.falling v) (N.read N.data.rising) (N.read N.data.closing) := by
  have W : (N.unit : ℚ) ≠ 0 := by exact_mod_cast (unitPos N).ne'
  have P : (N.grid : ℚ) ≠ 0 := by exact_mod_cast (gridPos N).ne'
  have h1 := rawNet (oldCast N) (bitAt []) (bitAt N.data.low) (d := fun e => N.steps e)
    (fun e => (one_mul _).symm) (pot N.data.opening)
  have h2 := rawNet (midCast N) (bitAt N.data.both) (bitAt N.data.low)
    (d := fun e => -(N.steps e : ℤ)) (fun e => (neg_one_mul _).symm) (pot N.data.falling)
  have h3 := rawNet (midCast N) (bitAt N.data.both) (bitAt N.data.high) (d := fun e => N.steps e)
    (fun e => (one_mul _).symm) (pot N.data.rising)
  have h4 := rawNet (newCast N) (bitAt N.data.high) (bitAt N.data.full) (d := fun e => N.steps e)
    (fun e => (one_mul _).symm) (pot N.data.closing)
  rw [sideNil] at h1
  rw [sideBoth] at h2 h3
  rw [sideFull] at h4
  unfold NetData.intercept Net.charges
  rw [excessRise _ (Finset.empty_subset _), excessFall _ Finset.inter_subset_left,
    excessRise _ Finset.inter_subset_right, excessRise _ (Finset.subset_univ _)]
  simp only [neg_neg]
  rw [Int.cast_add, Int.cast_add, Int.cast_add, h1, h2, h3, h4]
  change _ / ((N.unit * N.grid : ℕ) : ℚ) = _
  push_cast
  unfold Net.read Net.lowSide Net.highSide
  field_simp

theorem insideData (N : Net) : N.data.inside = true ↔ N.lowSide ⊆ N.highSide := by
  unfold NetData.inside
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have := h v.val (List.mem_range.mpr v.isLt)
    have hv' : bitAt N.data.low v.val = true := memSide.mp hv
    rw [hv'] at this
    exact memSide.mpr (by simpa using this)
  · intro h v hv
    have hn : v < N.n := List.mem_range.mp hv
    by_cases c : bitAt N.data.low v = true
    · have : bitAt N.data.high v = true := memSide.mp (@h ⟨v, hn⟩ (memSide.mpr c))
      simp [this]
    · simp [Bool.eq_false_iff.mpr c]

theorem switchData (N : Net) (tail : Prop) [Decidable tail] (l : List ℤ) (v : Fin N.n) :
    N.data.switch (decide tail) l v.val =
      N.z + pin N N.steps tail (N.read l) v * (1 / (N.grid : ℚ)) := by
  unfold NetData.switch pin
  rw [movedData]
  simp only [decide_eq_true_eq]
  change N.z + (((pot l v.val + if tail then -pot l (N.src N.changed).val else
    (N.steps N.changed : ℤ) - pot l (N.dst N.changed).val : ℤ) : ℚ)) / (N.grid : ℚ) = _
  unfold Net.read
  rw [div_eq_mul_one_div]
  congr

theorem sideData (N : Net) (v : Fin N.n) : N.data.side v.val =
    sides N N.steps (1 / (N.grid : ℚ)) N.lowSide N.highSide
      (fun v => -N.read N.data.falling v) (N.read N.data.rising) v := by
  have l : bitAt N.data.low v.val = true ↔ v ∈ N.lowSide := memSide.symm
  have h : bitAt N.data.high v.val = true ↔ v ∈ N.highSide := memSide.symm
  have b : bitAt N.data.both v.val = true ↔ v ∈ N.lowSide ∩ N.highSide := by
    rw [← sideBoth]; exact memSide.symm
  have f : N.read (N.data.falling.map fun r => -r) = fun v => -N.read N.data.falling v :=
    funext fun v => potApply _ (fun r => -r) rfl _
  have up := switchData N (N.newCap < N.cap N.changed) N.data.rising v
  have down := switchData N (N.cap N.changed < N.newCap) (N.data.falling.map fun r => -r) v
  rw [f] at down
  unfold NetData.side sides
  simp only [insideData, l, h, b, movedData]
  rw [← up, ← down]
  rfl

theorem answerData (N : Net) : N.data.answer =
    (List.ofFn (sides N N.steps (1 / (N.grid : ℚ)) N.lowSide N.highSide
      (fun v => -N.read N.data.falling v) (N.read N.data.rising)),
     1 / (N.grid : ℚ) * N.charges N.steps N.middleRate N.lowSide N.highSide
      (N.read N.data.opening) (fun v => -N.read N.data.falling v) (N.read N.data.rising)
      (N.read N.data.closing)) := by
  refine Prod.ext (List.ext_getElem ?_ fun i h1 h2 => ?_) (interceptData N)
  · simp [NetData.answer, NetData.schedule, Net.data]
  · have hi : i < N.n := by simpa using h2
    have := sideData N ⟨i, hi⟩
    simpa [NetData.answer, NetData.schedule] using this

end DynamicFlows
end
end
