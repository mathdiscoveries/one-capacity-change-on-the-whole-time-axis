/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Codec
public import DynamicFlows.Routine

/-! The algorithm on the plain data of a network: two extreme minimum cuts,
one balancing rate, four integer descents, then a constant side or one switch
time for each vertex. -/

@[expose] public section
noncomputable section
namespace DynamicFlows

@[fun_prop]
theorem PolyTime.prod {α : Type*} [Enc α] {l : α → List ℕ} (hl : PolyTime l) :
    PolyTime fun a => (l a).prod :=
  (PolyTime.foldr (g := fun _ x s => x * s) (i := fun _ => 1) (by fun_prop) hl
    (PolyTime.const' 1) (.C 12 * .X + .C 12) fun a x s => by
      have h := Nat.size_le_size (Nat.le_refl (x * s))
      have : Nat.size (x * s) ≤ Nat.size x + Nat.size s := by
        rw [Nat.size_le, pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self s)
      simp [size_nat]
      omega).congr fun a => by induction l a <;> simp_all

namespace NetData

/-- Common denominator of the capacities. -/
def capUnit (x : NetData) : ℕ :=
  (x.2.2.2.2.2.2.map fun a => a.2.2.2.den).prod * x.2.2.2.2.1.den

/-- Common denominator of the delays. -/
def delayUnit (x : NetData) : ℕ := (x.2.2.2.2.2.2.map fun a => a.2.2.1.den).prod

/-- The changed arc. -/
def moved (x : NetData) : ArcData := x.2.2.2.2.2.2.getD x.2.2.2.1 (0, 0, 0, 0)

def scaled (W : ℕ) (r : ℚ) : ℕ := (r * W).num.toNat

def oldRate (x : NetData) : ℕ := scaled x.capUnit x.moved.2.2.2
def newRate (x : NetData) : ℕ := scaled x.capUnit x.2.2.2.2.1

/-- Scaled arcs with rate r on the changed arc and delays multiplied by c. -/
def arcs (x : NetData) (r : ℕ) (c : ℤ) : List Arc :=
  x.2.2.2.2.2.2.zipIdx.map fun p => (p.1.1, p.1.2.1,
    if p.2 = x.2.2.2.1 then r else scaled x.capUnit p.1.2.2.2,
    c * (scaled x.delayUnit p.1.2.2.1 : ℕ))

def low (x : NetData) : List Bool := extreme x.1.val x.2.1 x.2.2.1 true (x.arcs x.oldRate 1)
def high (x : NetData) : List Bool := extreme x.1.val x.2.1 x.2.2.1 false (x.arcs x.newRate 1)
def both (x : NetData) : List Bool :=
  (List.range x.1.val).map fun v => bitAt x.low v && bitAt x.high v
def full (x : NetData) : List Bool := List.replicate x.1.val true

def lowValue (x : NetData) : ℕ := crossing (bitAt x.low) (x.arcs x.oldRate 1)
def highValue (x : NetData) : ℕ := crossing (bitAt x.high) (x.arcs x.newRate 1)

/-- The scaled balancing rate. -/
def midRate (x : NetData) : ℕ := min x.oldRate x.newRate +
  (max x.lowValue x.highValue - min x.lowValue x.highValue)

def delaySum (x : NetData) : ℕ :=
  (x.2.2.2.2.2.2.map fun a => scaled x.delayUnit a.2.2.1).sum

/-- Offset that keeps the anchored arcs linear. -/
def reach (x : NetData) : ℕ := x.1.val * (x.delaySum + 1) + x.delaySum

def opening (x : NetData) : List ℤ :=
  (solve (bitAt []) (bitAt x.low) x.1.val x.2.1 x.reach (x.arcs x.oldRate 1)).map fun r => max r 0
def falling (x : NetData) : List ℤ :=
  solve (bitAt x.both) (bitAt x.low) x.1.val x.2.1 x.reach (x.arcs x.midRate (-1))
def rising (x : NetData) : List ℤ :=
  solve (bitAt x.both) (bitAt x.high) x.1.val x.2.1 x.reach (x.arcs x.midRate 1)
def closing (x : NetData) : List ℤ :=
  (solve (bitAt x.high) (bitAt x.full) x.1.val x.2.2.1 x.reach (x.arcs x.newRate 1)).map
    fun r => min r 0

/-- The intercept. -/
def intercept (x : NetData) : ℚ :=
  ((rawForm (bitAt []) (bitAt x.low) (x.arcs x.oldRate 1) (pot x.opening) +
    (rawForm (bitAt x.both) (bitAt x.low) (x.arcs x.midRate (-1)) (pot x.falling) +
      rawForm (bitAt x.both) (bitAt x.high) (x.arcs x.midRate 1) (pot x.rising)) +
    rawForm (bitAt x.high) (bitAt x.full) (x.arcs x.newRate 1) (pot x.closing) : ℤ) : ℚ) /
    ((x.capUnit * x.delayUnit : ℕ) : ℚ)

/-- Switch time of v from integer times u, pinned at one end of the changed arc. -/
def switch (x : NetData) (tail : Bool) (u : List ℤ) (v : ℕ) : ℚ :=
  x.2.2.2.2.2.1 + ((pot u v + if tail = true then -pot u x.moved.1 else
    (scaled x.delayUnit x.moved.2.2.1 : ℕ) - pot u x.moved.2.1 : ℤ) : ℚ) / (x.delayUnit : ℚ)

def inside (x : NetData) : Bool :=
  (List.range x.1.val).all fun v => !bitAt x.low v || bitAt x.high v

def side (x : NetData) (v : ℕ) : Side :=
  if x.inside = true then
    if bitAt x.low v = true then .always else if bitAt x.high v = true then
      .joins (x.switch (decide (x.2.2.2.2.1 < x.moved.2.2.2)) x.rising v) else .never
  else
    if bitAt x.both v = true then .always else if bitAt x.low v = true then
      .leaves (x.switch (decide (x.moved.2.2.2 < x.2.2.2.2.1)) (x.falling.map fun r => -r) v)
    else .never

def schedule (x : NetData) : List Side := (List.range x.1.val).map x.side

/-- The schedule with its intercept. -/
def answer (x : NetData) : List Side × ℚ := (x.schedule, x.intercept)

end NetData

/-! ### Running time -/

section time
variable {α : Type*} [Enc α] {x : α → NetData} {r W v : α → ℕ} {q : α → ℚ} {c : α → ℤ}

@[fun_prop]
theorem PolyTime.scaled (hW : PolyTime W) (hq : PolyTime q) :
    PolyTime fun a => NetData.scaled (W a) (q a) := by
  unfold NetData.scaled; fun_prop

@[fun_prop]
theorem PolyTime.capUnit (hx : PolyTime x) : PolyTime fun a => (x a).capUnit := by
  unfold NetData.capUnit
  exact (PolyTime.prod (PolyTime.map (f := fun _ (a : ArcData) => a.2.2.2.den) (hf := by fun_prop)
    (hl := by fun_prop))).mul (by fun_prop)

@[fun_prop]
theorem PolyTime.delayUnit (hx : PolyTime x) : PolyTime fun a => (x a).delayUnit := by
  unfold NetData.delayUnit
  exact PolyTime.prod (PolyTime.map (f := fun _ (a : ArcData) => a.2.2.1.den) (hf := by fun_prop)
    (hl := by fun_prop))

@[fun_prop]
theorem PolyTime.moved (hx : PolyTime x) : PolyTime fun a => (x a).moved := by
  unfold NetData.moved; fun_prop

@[fun_prop]
theorem PolyTime.oldRate (hx : PolyTime x) : PolyTime fun a => (x a).oldRate := by
  unfold NetData.oldRate; fun_prop

@[fun_prop]
theorem PolyTime.newRate (hx : PolyTime x) : PolyTime fun a => (x a).newRate := by
  unfold NetData.newRate; fun_prop

@[fun_prop]
theorem PolyTime.arcs (hx : PolyTime x) (hr : PolyTime r) (hc : PolyTime c) :
    PolyTime fun a => (x a).arcs (r a) (c a) := by
  unfold NetData.arcs
  refine PolyTime.map (f := fun a (p : ArcData × ℕ) => (p.1.1, p.1.2.1,
    if p.2 = (x a).2.2.2.1 then r a else NetData.scaled (x a).capUnit p.1.2.2.2,
    c a * (NetData.scaled (x a).delayUnit p.1.2.2.1 : ℕ))) (hf := ?_) (hl := by fun_prop)
  exact PolyTime.pair (by fun_prop) (PolyTime.pair (by fun_prop) (PolyTime.pair
    (PolyTime.ite (PolyTime.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
    (by fun_prop)))

@[fun_prop]
theorem PolyTime.low (hx : PolyTime x) : PolyTime fun a => (x a).low := by
  unfold NetData.low
  exact PolyTime.extreme true (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem PolyTime.high (hx : PolyTime x) : PolyTime fun a => (x a).high := by
  unfold NetData.high
  exact PolyTime.extreme false (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem PolyTime.both (hx : PolyTime x) : PolyTime fun a => (x a).both := by
  unfold NetData.both
  exact PolyTime.map (f := fun a v => DynamicFlows.bitAt (x a).low v && DynamicFlows.bitAt (x a).high v)
    (hf := by fun_prop) (hl := PolyTime.range (by fun_prop))

@[fun_prop]
theorem PolyTime.full (hx : PolyTime x) : PolyTime fun a => (x a).full := by
  unfold NetData.full
  exact PolyTime.replicate (by fun_prop) (by fun_prop)

@[fun_prop]
theorem PolyTime.lowValue (hx : PolyTime x) : PolyTime fun a => (x a).lowValue := by
  unfold NetData.lowValue
  exact PolyTime.crossing (by fun_prop) (by fun_prop)

@[fun_prop]
theorem PolyTime.highValue (hx : PolyTime x) : PolyTime fun a => (x a).highValue := by
  unfold NetData.highValue
  exact PolyTime.crossing (by fun_prop) (by fun_prop)

@[fun_prop]
theorem PolyTime.midRate (hx : PolyTime x) : PolyTime fun a => (x a).midRate := by
  unfold NetData.midRate
  have h1 := hx.oldRate
  have h2 := hx.newRate
  have h3 := hx.lowValue
  have h4 := hx.highValue
  exact (h1.nat_min h2).add ((h3.nat_max h4).sub (h3.nat_min h4))

@[fun_prop]
theorem PolyTime.delaySum (hx : PolyTime x) : PolyTime fun a => (x a).delaySum := by
  unfold NetData.delaySum
  exact PolyTime.sum (PolyTime.map (f := fun a (e : ArcData) =>
    NetData.scaled (x a).delayUnit e.2.2.1) (hf := by fun_prop) (hl := by fun_prop))

@[fun_prop]
theorem PolyTime.reachBound (hx : PolyTime x) : PolyTime fun a => (x a).reach := by
  unfold NetData.reach; fun_prop

@[fun_prop]
theorem PolyTime.opening (hx : PolyTime x) : PolyTime fun a => (x a).opening := by
  unfold NetData.opening
  exact PolyTime.map (f := fun _ r => max r 0) (hf := by fun_prop)
    (hl := PolyTime.solve (A := fun _ => []) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop))

@[fun_prop]
theorem PolyTime.falling (hx : PolyTime x) : PolyTime fun a => (x a).falling := by
  unfold NetData.falling
  exact PolyTime.solve (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

@[fun_prop]
theorem PolyTime.rising (hx : PolyTime x) : PolyTime fun a => (x a).rising := by
  unfold NetData.rising
  exact PolyTime.solve (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

@[fun_prop]
theorem PolyTime.closing (hx : PolyTime x) : PolyTime fun a => (x a).closing := by
  unfold NetData.closing
  exact PolyTime.map (f := fun _ r => min r 0) (hf := by fun_prop)
    (hl := PolyTime.solve (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))

@[fun_prop]
theorem PolyTime.intercept (hx : PolyTime x) : PolyTime fun a => (x a).intercept := by
  have h1 := PolyTime.rawForm (A := fun _ => []) (PolyTime.const' _) hx.low
    (hx.arcs hx.oldRate (PolyTime.const' 1)) hx.opening
  have h2 := hx.both.rawForm hx.low (hx.arcs hx.midRate (PolyTime.const' (-1))) hx.falling
  have h3 := hx.both.rawForm hx.high (hx.arcs hx.midRate (PolyTime.const' 1)) hx.rising
  have h4 := hx.high.rawForm hx.full (hx.arcs hx.newRate (PolyTime.const' 1)) hx.closing
  exact ((h1.int_add (h2.int_add h3)).int_add h4).ratCastInt.rat_div
    (hx.capUnit.mul hx.delayUnit).ratCastNat

@[fun_prop]
theorem PolyTime.switch {tail : α → Bool} {u : α → List ℤ} (hx : PolyTime x) (ht : PolyTime tail)
    (hu : PolyTime u) (hv : PolyTime v) : PolyTime fun a => (x a).switch (tail a) (u a) (v a) := by
  unfold NetData.switch
  have m := hx.moved
  have d : PolyTime fun a => ((NetData.scaled (x a).delayUnit (x a).moved.2.2.1 : ℕ) : ℤ) :=
    (hx.delayUnit.scaled m.snd.snd.fst).intCast
  have p1 : PolyTime fun a => DynamicFlows.pot (u a) (x a).moved.1 := hu.pot m.fst
  have p2 : PolyTime fun a => DynamicFlows.pot (u a) (x a).moved.2.1 := hu.pot m.snd.fst
  have h := (hu.pot hv).int_add (PolyTime.ite (PolyTime.decide_coe ht) p1.int_neg (d.int_sub p2))
  exact PolyTime.rat_add (by fun_prop) (h.ratCastInt.rat_div (by fun_prop))

@[fun_prop]
theorem PolyTime.inside (hx : PolyTime x) : PolyTime fun a => (x a).inside := by
  unfold NetData.inside
  exact PolyTime.all (p := fun a v => !DynamicFlows.bitAt (x a).low v || DynamicFlows.bitAt (x a).high v)
    (PolyTime.range (by fun_prop)) (by fun_prop)

theorem PolyTime.side (hx : PolyTime x) (hv : PolyTime v) :
    PolyTime fun a => (x a).side (v a) := by
  have d1 : PolyTime fun a => decide ((x a).2.2.2.2.1 < (x a).moved.2.2.2) := by fun_prop
  have d2 : PolyTime fun a => decide ((x a).moved.2.2.2 < (x a).2.2.2.2.1) := by fun_prop
  have m : PolyTime fun a => (x a).falling.map fun r => -r :=
    PolyTime.map (f := fun _ r => -r) (hf := by fun_prop) (hl := hx.falling)
  unfold NetData.side
  exact PolyTime.ite (PolyTime.decide_coe hx.inside)
    (PolyTime.ite (hx.low.bitTrue hv) (PolyTime.const' _) (PolyTime.ite (hx.high.bitTrue hv)
      (hx.switch d1 hx.rising hv).joins (PolyTime.const' _)))
    (PolyTime.ite (hx.both.bitTrue hv) (PolyTime.const' _) (PolyTime.ite (hx.low.bitTrue hv)
      (hx.switch d2 m hv).leaves (PolyTime.const' _)))

@[fun_prop]
theorem PolyTime.schedule (hx : PolyTime x) : PolyTime fun a => (x a).schedule := by
  unfold NetData.schedule
  exact PolyTime.map (f := fun a v => (x a).side v)
    (hf := PolyTime.side (x := fun p : α × ℕ => x p.1) (by fun_prop) (by fun_prop))
    (hl := PolyTime.range (by fun_prop))

/-- The whole algorithm runs in polynomial time. -/
theorem PolyTime.answer (hx : PolyTime x) : PolyTime fun a => (x a).answer :=
  hx.schedule.pair hx.intercept

end time

end DynamicFlows
end
end
