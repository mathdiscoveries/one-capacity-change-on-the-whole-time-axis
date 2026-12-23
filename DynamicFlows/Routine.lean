/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Layer
public import DynamicFlows.Extremal

/-! The transition solver and the extreme cuts run in polynomial time. -/

@[expose] public section
noncomputable section
namespace DynamicFlows

variable {α : Type*} [Enc α] {n : α → Unary} {A B : α → List Bool} {a s t v K : α → ℕ}
  {E : α → List Arc} {e : α → Arc} {k : α → ℤ}

/-- Bit lookup, false by default. -/
def bitAt (S : List Bool) (v : ℕ) : Bool := S.getD v false

@[fun_prop]
theorem PolyTime.bitAt (hA : PolyTime A) (hv : PolyTime v) :
    PolyTime fun x => DynamicFlows.bitAt (A x) (v x) := by
  unfold DynamicFlows.bitAt; fun_prop

theorem PolyTime.bitTrue (hA : PolyTime A) (hv : PolyTime v) :
    PolyTime fun x => decide (DynamicFlows.bitAt (A x) (v x) = true) :=
  PolyTime.decide_coe (by fun_prop)

theorem PolyTime.bitFalse (hA : PolyTime A) (hv : PolyTime v) :
    PolyTime fun x => decide (DynamicFlows.bitAt (A x) (v x) = false) :=
  PolyTime.decide_eq (by fun_prop) (by fun_prop)

theorem PolyTime.part (hA : PolyTime A) (hB : PolyTime B) (ha : PolyTime a) (hk : PolyTime k)
    (he : PolyTime e) :
    PolyTime fun x => DynamicFlows.part (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x))
      (a x) (k x) (e x) := by
  unfold DynamicFlows.part
  refine PolyTime.ite (hA.bitTrue (by fun_prop)) (PolyTime.ite (PolyTime.decide_and
    (hB.bitTrue (by fun_prop)) (hA.bitFalse (by fun_prop))) (by fun_prop) (by fun_prop))
    (PolyTime.ite (hB.bitTrue (by fun_prop)) (PolyTime.ite (hA.bitTrue (by fun_prop))
      (by fun_prop) (PolyTime.ite (hB.bitTrue (by fun_prop)) (by fun_prop) (by fun_prop)))
      (by fun_prop))

theorem PolyTime.rawArc {i j : α → ℕ} {d : α → ℤ} {u : α → List ℤ} (hA : PolyTime A)
    (hB : PolyTime B) (hi : PolyTime i) (hj : PolyTime j) (hd : PolyTime d) (hu : PolyTime u) :
    PolyTime fun x => DynamicFlows.rawArc (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x))
      (i x) (j x) (d x) (DynamicFlows.pot (u x)) := by
  unfold DynamicFlows.rawArc
  refine PolyTime.ite (hA.bitTrue hi) (PolyTime.ite (PolyTime.decide_and
    (hB.bitTrue hj) (hA.bitFalse hj)) (by fun_prop) (by fun_prop))
    (PolyTime.ite (hB.bitTrue hi) (PolyTime.ite (hA.bitTrue hj)
      (by fun_prop) (PolyTime.ite (hB.bitTrue hj) (by fun_prop) (by fun_prop)))
      (by fun_prop))

@[fun_prop]
theorem PolyTime.rawForm {u : α → List ℤ} (hA : PolyTime A) (hB : PolyTime B) (hE : PolyTime E)
    (hu : PolyTime u) :
    PolyTime fun x => DynamicFlows.rawForm (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x))
      (E x) (DynamicFlows.pot (u x)) := by
  unfold DynamicFlows.rawForm
  refine PolyTime.int_sum (PolyTime.map (f := fun x (e : Arc) => (e.2.2.1 : ℤ) *
    DynamicFlows.rawArc (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x)) e.1 e.2.1 e.2.2.2
      (DynamicFlows.pot (u x))) (hf := ?_) (hl := hE))
  refine PolyTime.int_mul (by fun_prop) ?_
  exact PolyTime.rawArc (A := fun p : α × Arc => A p.1) (B := fun p => B p.1)
    (u := fun p => u p.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

@[fun_prop]
theorem PolyTime.netArcs (hA : PolyTime A) (hB : PolyTime B) (hn : PolyTime n) (ha : PolyTime a)
    (hK : PolyTime K) (hE : PolyTime E) :
    PolyTime fun x => DynamicFlows.netArcs (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x))
      (n x).val (a x) (K x) (E x) := by
  unfold DynamicFlows.netArcs DynamicFlows.boxArcs
  refine PolyTime.append (PolyTime.flatMap (f := fun x e => DynamicFlows.part
    (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x)) (a x) (K x) e) (hf := ?_) (hl := hE))
    (PolyTime.flatMap (f := fun x v => [(a x, v, 1, (K x : ℤ)), (v, a x, 1, (K x : ℤ))])
      (hf := by fun_prop) (hl := hn.range))
  exact PolyTime.part (A := fun p : α × Arc => A p.1) (B := fun p => B p.1) (a := fun p => a p.1)
    (k := fun p => (K p.1 : ℤ)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

theorem PolyTime.drift {F : α → List Arc} (hn : PolyTime n) (hK : PolyTime K) (hF : PolyTime F) :
    PolyTime fun x => DynamicFlows.drift (n x).val (K x) (F x) := by
  have h0 : PolyTime fun x => List.replicate (n x).val (0 : ℤ) :=
    PolyTime.replicate hn (PolyTime.const' 0)
  have hR := (PolyTime.energy hF h0).toNat
  have hk := ((PolyTime.const' 4).mul (hK.add hR)).mk_size
  have hs := (hF.map (f := fun _ e => e.2.2.1) (hf := by fun_prop)).sum
  have hb := (((PolyTime.const' 2).mul hs).mul (PolyTime.two_pow hk)).mk_size
  exact PolyTime.descend hn hk hb hR.mk_size hF h0

theorem PolyTime.recenter {u : α → List ℤ} (hn : PolyTime n) (ha : PolyTime a) (hu : PolyTime u) :
    PolyTime fun x => DynamicFlows.recenter (n x).val (a x) (u x) := by
  unfold DynamicFlows.recenter
  exact PolyTime.map (f := fun x v => DynamicFlows.pot (u x) v - DynamicFlows.pot (u x) (a x))
    (hf := by fun_prop) (hl := hn.range)

theorem PolyTime.solve (hA : PolyTime A) (hB : PolyTime B) (hn : PolyTime n) (ha : PolyTime a)
    (hK : PolyTime K) (hE : PolyTime E) :
    PolyTime fun x => DynamicFlows.solve (DynamicFlows.bitAt (A x)) (DynamicFlows.bitAt (B x))
      (n x).val (a x) (K x) (E x) :=
  PolyTime.recenter hn ha (PolyTime.drift hn hK (PolyTime.netArcs hA hB hn ha hK hE))

@[fun_prop]
theorem PolyTime.crossing (hA : PolyTime A) (hE : PolyTime E) :
    PolyTime fun x => DynamicFlows.crossing (DynamicFlows.bitAt (A x)) (E x) := by
  unfold DynamicFlows.crossing
  refine PolyTime.sum (PolyTime.map (f := fun x (e : Arc) =>
    if DynamicFlows.bitAt (A x) e.1 = true ∧ DynamicFlows.bitAt (A x) e.2.1 = false
      then e.2.2.1 else 0) (hf := ?_) (hl := hE))
  exact PolyTime.ite (PolyTime.decide_and
    (PolyTime.bitTrue (A := fun p : α × Arc => A p.1) (by fun_prop) (by fun_prop))
    (PolyTime.bitFalse (A := fun p : α × Arc => A p.1) (by fun_prop) (by fun_prop)))
    (by fun_prop) (by fun_prop)

@[fun_prop]
theorem PolyTime.extreme (least : Bool) (hn : PolyTime n) (hs : PolyTime s) (ht : PolyTime t)
    (hE : PolyTime E) :
    PolyTime fun x => DynamicFlows.extreme (n x).val (s x) (t x) least (E x) := by
  have hS := (hE.map (f := fun _ e => e.2.2.1) (hf := by fun_prop)).sum
  have hK := (((hn.val.add (PolyTime.const' 1)).mul hS).add (PolyTime.const' 1)).mk_size
  refine PolyTime.minCut hn hK ?_ hs ht
  unfold DynamicFlows.extremeTable
  refine PolyTime.table hn ?_
  have hsum : PolyTime fun q : α × ℕ × ℕ => ((E q.1).map fun e : Arc =>
      if e.1 = q.2.1 ∧ e.2.1 = q.2.2 then e.2.2.1 else 0).sum := by
    refine PolyTime.sum (PolyTime.map (f := fun (q : α × ℕ × ℕ) (e : Arc) =>
      if e.1 = q.2.1 ∧ e.2.1 = q.2.2 then e.2.2.1 else 0) (hf := ?_) (hl := by fun_prop))
    exact PolyTime.ite (PolyTime.decide_and (PolyTime.decide_eq (by fun_prop) (by fun_prop))
      (PolyTime.decide_eq (by fun_prop) (by fun_prop))) (by fun_prop) (by fun_prop)
  have hmain := ((hn.val.comp' (PolyTime.id' (α := α × ℕ × ℕ)).fst).add (PolyTime.const' 1)).mul hsum
  cases least
  · exact hmain.add (PolyTime.ite (PolyTime.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
      (by fun_prop))
  · exact hmain.add (PolyTime.ite (PolyTime.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
      (by fun_prop))

end DynamicFlows
end
end
