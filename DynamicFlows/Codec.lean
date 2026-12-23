
/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Spec
public import DynamicFlows.Arith

/-! # Reading networks and writing schedules in polynomial time

`decodeNet` reads the bit string of a network into plain data
(`NetData`), and `encSchedule` and `encOut` write the answers.  Hence a
polynomial-time function of `NetData` gives a machine of Mathlib's
`TM2ComputableInPolyTime` on the bit encodings of `Spec`. -/
@[expose] public section
noncomputable section
open Function
namespace DynamicFlows

/-- Source, target, delay and capacity of an arc. -/
abbrev ArcData := ℕ × ℕ × ℚ × ℚ

/-- Vertex count, source, sink, changed arc, new capacity, change time and the arcs in order. -/
abbrev NetData := Unary × ℕ × ℕ × ℕ × ℚ × ℚ × List ArcData

/-- The plain data of a network. -/
def Net.data (N : Net) : NetData :=
  (⟨N.n⟩, N.s.val, N.t.val, N.changed.val, N.newCap, N.z,
    List.ofFn fun e => ((N.src e).val, (N.dst e).val, N.delay e, N.cap e))

/-! ## Parsers

A parser `p : List Bool → α × List Bool` returns a value and the rest of the input. -/

/-- The parser reads every value of the code and leaves the rest. -/
def Reads {α : Type} (p : List Bool → α × List Bool) (c : α → List Bool) : Prop :=
  ∀ a r, p (c a ++ r) = (a, r)

/-- The rest is no longer than the input. -/
def Shrinks {α : Type} (p : List Bool → α × List Bool) : Prop := ∀ w, size (p w).2 ≤ size w

/-- One parser after another. -/
def pairP {α β : Type} (p : List Bool → α × List Bool) (q : List Bool → β × List Bool) :
    List Bool → (α × β) × List Bool := fun w =>
  (((p w).1, (q (p w).2).1), (q (p w).2).2)

/-- One code after another. -/
def pairCode {α β : Type} (c : α → List Bool) (d : β → List Bool) (a : α × β) : List Bool :=
  c a.1 ++ d a.2

theorem Reads.pair {α β : Type} {p : List Bool → α × List Bool} {q : List Bool → β × List Bool}
    {c : α → List Bool} {d : β → List Bool} (hp : Reads p c) (hq : Reads q d) :
    Reads (pairP p q) (pairCode c d) :=
  fun a r => by simp only [pairP, pairCode, List.append_assoc, hp a.1, hq a.2]

theorem Shrinks.pair {α β : Type} {p : List Bool → α × List Bool} {q : List Bool → β × List Bool}
    (hp : Shrinks p) (hq : Shrinks q) : Shrinks (pairP p q) :=
  fun w => (hq _).trans (hp w)

theorem polyTime_pairP {α β : Type} [Enc α] [Enc β] {p : List Bool → α × List Bool}
    {q : List Bool → β × List Bool} (hp : PolyTime p) (hq : PolyTime q) : PolyTime (pairP p q) := by
  unfold pairP; with_reducible_and_instances fun_prop

/-- Number of leading `true` symbols. -/
def lead (w : List Bool) : ℕ := w.foldr (fun b n => if b = true then n + 1 else 0) 0

@[fun_prop]
theorem polyTime_lead : PolyTime lead :=
  PolyTime.foldr (l := fun w : List Bool => w) (i := fun _ => 0)
    (g := fun _ b n => if b = true then n + 1 else 0) (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)
    (by with_reducible_and_instances fun_prop) 13 fun a x s => by
      have h := size_add_le s 1
      have h1 : size (1 : ℕ) = 7 := by rw [size_nat]; simp
      have h0 : size (0 : ℕ) = 1 := by rw [size_nat]; simp
      simp only [Polynomial.eval_ofNat]
      split_ifs <;> omega

theorem lead_replicate (k : ℕ) (r : List Bool) :
    lead (List.replicate k true ++ false :: r) = k := by
  induction k with
  | zero => simp [lead]
  | succ k ih => simpa [lead, List.replicate_succ] using ih

/-- Reads `natCode`. -/
def natP : List Bool → ℕ × List Bool := fun w =>
  (ofBits ((w.drop (lead w + 1)).take (lead w)), (w.drop (lead w + 1)).drop (lead w))

theorem reads_natP : Reads natP natCode := fun n r => by
  have h : natCode n ++ r = List.replicate n.bits.length true ++ false :: (n.bits ++ r) := by
    simp [natCode]
  have h' : (List.replicate n.bits.length true ++ false :: (n.bits ++ r)).drop
      (n.bits.length + 1) = n.bits ++ r := by
    rw [← List.drop_drop, List.drop_left' (by simp)]; rfl
  rw [h, natP, lead_replicate, h', List.take_left' rfl, List.drop_left' rfl, ofBits_bits]

theorem shrinks_natP : Shrinks natP := fun _ => (size_drop_le _ _).trans (size_drop_le _ _)

@[fun_prop]
theorem polyTime_natP : PolyTime natP := by unfold natP; with_reducible_and_instances fun_prop

/-- Reads `ratCode`. -/
def ratP : List Bool → ℚ × List Bool := fun w =>
  (mkRat (if w.headD false = true then -((pairP natP natP w.tail).1.1 : ℤ)
    else (pairP natP natP w.tail).1.1) (pairP natP natP w.tail).1.2, (pairP natP natP w.tail).2)

theorem reads_ratP : Reads ratP ratCode := fun x r => by
  have h : (ratCode x ++ r).tail = pairCode natCode natCode (x.num.natAbs, x.den) ++ r := by
    simp [ratCode, pairCode]
  have h' : (ratCode x ++ r).headD false = decide (x.num < 0) := by simp [ratCode]
  rw [ratP, h, h', reads_natP.pair reads_natP]
  simp only [decide_eq_true_eq]
  rw [show (if x.num < 0 then -(x.num.natAbs : ℤ) else x.num.natAbs) = x.num by
    split_ifs <;> omega, Rat.mkRat_self]

theorem shrinks_ratP : Shrinks ratP := fun _ =>
  (shrinks_natP.pair shrinks_natP _).trans (size_tail_le _)

@[fun_prop]
theorem polyTime_ratP : PolyTime ratP := by
  have h := polyTime_pairP polyTime_natP polyTime_natP
  unfold ratP; with_reducible_and_instances fun_prop

/-- The code of the vertex count, with one marker per vertex. -/
def unaryCode (u : Unary) : List Bool := natCode u.val ++ List.replicate u.val false

/-- Reads `unaryCode`; the markers bound the count by the input length. -/
def unaryP : List Bool → Unary × List Bool := fun w =>
  (⟨min (natP w).1 (natP w).2.length⟩, (natP w).2.drop (natP w).1)

theorem reads_unaryP : Reads unaryP unaryCode := fun u r => by
  rw [unaryCode, List.append_assoc, unaryP, reads_natP, List.drop_left' (by simp)]
  simp

theorem shrinks_unaryP : Shrinks unaryP := fun _ => (size_drop_le _ _).trans (shrinks_natP _)

@[fun_prop]
theorem polyTime_unaryP : PolyTime unaryP := by
  have h : PolyTime fun w => Unary.mk (min (natP w).1 (natP w).2.length) :=
    PolyTime.mk_min (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)
  exact h.pair (by with_reducible_and_instances fun_prop)

/-! ## Lists of arcs -/

/-- The code of an arc. -/
def arcCode : ArcData → List Bool := pairCode natCode (pairCode natCode (pairCode ratCode ratCode))

/-- Reads `arcCode`. -/
def arcP : List Bool → ArcData × List Bool := pairP natP (pairP natP (pairP ratP ratP))

theorem reads_arcP : Reads arcP arcCode :=
  reads_natP.pair (reads_natP.pair (reads_ratP.pair reads_ratP))

theorem shrinks_arcP : Shrinks arcP :=
  shrinks_natP.pair (shrinks_natP.pair (shrinks_ratP.pair shrinks_ratP))

@[fun_prop]
theorem polyTime_arcP : PolyTime arcP :=
  polyTime_pairP polyTime_natP (polyTime_pairP polyTime_natP
    (polyTime_pairP polyTime_ratP polyTime_ratP))

/-- Reads one more arc. -/
def arcStep (s : List Bool × List ArcData) : List Bool × List ArcData :=
  ((arcP s.1).2, (arcP s.1).1 :: s.2)

/-- Reads the given number of arcs. -/
def readArcs (a : List Bool × Unary) : List ArcData := (arcStep^[a.2.val] (a.1, [])).2.reverse

theorem arcStep_iterate (l acc : List ArcData) (r : List Bool) :
    arcStep^[l.length] (l.flatMap arcCode ++ r, acc) = (r, l.reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, iterate_succ_apply, List.flatMap_cons, List.append_assoc, arcStep]
    simp only [reads_arcP x, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

@[fun_prop]
theorem polyTime_readArcs : PolyTime readArcs := by
  obtain ⟨q, hq⟩ := polyTime_arcP.size_le
  refine (PolyTime.iterate_inv (g := fun _ => arcStep) (u := fun a : List Bool × Unary => a.2)
    (i := fun a => (a.1, [])) (by unfold arcStep; with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop) (by with_reducible_and_instances fun_prop)
    (fun a s => size s.1 ≤ size a) (fun a => ?_) (q + 1) fun a s hs => ⟨?_, ?_⟩).snd.reverse
  · rw [size_prod a]; simp only; omega
  · exact (shrinks_arcP _).trans hs
  · have h1 := shrinks_arcP s.1
    have h2 := hq s.1
    have h3 := eval_le (p := q) hs
    rw [size_prod (arcP s.1)] at h2
    rw [size_prod s, arcStep, size_pair, size_cons]
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    omega

theorem length_le_arcCode (l : List ArcData) : l.length ≤ (l.flatMap arcCode).length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [arcCode, pairCode, natCode]; omega

/-! ## The decoder -/

/-- Reads vertex count, arc count, source, sink, changed arc, new capacity and change time. -/
def headP : List Bool → (Unary × ℕ × ℕ × ℕ × ℕ × ℚ × ℚ) × List Bool :=
  pairP unaryP (pairP natP (pairP natP (pairP natP (pairP natP (pairP ratP ratP)))))

theorem reads_headP : Reads headP (pairCode unaryCode (pairCode natCode (pairCode natCode
    (pairCode natCode (pairCode natCode (pairCode ratCode ratCode)))))) :=
  reads_unaryP.pair (reads_natP.pair (reads_natP.pair (reads_natP.pair (reads_natP.pair
    (reads_ratP.pair reads_ratP)))))

@[fun_prop]
theorem polyTime_headP : PolyTime headP :=
  polyTime_pairP polyTime_unaryP (polyTime_pairP polyTime_natP (polyTime_pairP polyTime_natP
    (polyTime_pairP polyTime_natP (polyTime_pairP polyTime_natP
      (polyTime_pairP polyTime_ratP polyTime_ratP)))))

/-- Reads the bit string of a network. -/
def decodeNet (w : List Bool) : NetData :=
  ((headP w).1.1, (headP w).1.2.2.1, (headP w).1.2.2.2.1, (headP w).1.2.2.2.2.1,
    (headP w).1.2.2.2.2.2.1, (headP w).1.2.2.2.2.2.2,
    readArcs ((headP w).2, ⟨min (headP w).1.2.1 (headP w).2.length⟩))

theorem decodeNet_encNet (N : Net) : decodeNet (encNet N) = N.data := by
  set l : List ArcData :=
    List.ofFn fun e => ((N.src e).val, (N.dst e).val, N.delay e, N.cap e) with hl
  have hm : l.length = N.m := by simp [hl]
  have hw : encNet N = pairCode unaryCode (pairCode natCode (pairCode natCode
      (pairCode natCode (pairCode natCode (pairCode ratCode ratCode)))))
      (⟨N.n⟩, N.m, N.s.val, N.t.val, N.changed.val, N.newCap, N.z) ++ l.flatMap arcCode := by
    simp only [encNet, pairCode, unaryCode, List.append_assoc, hl, List.flatMap, List.map_ofFn]
    rfl
  have ha : arcStep^[N.m] (l.flatMap arcCode, []) = ([], l.reverse) := by
    have := arcStep_iterate l [] []
    rwa [hm, List.append_nil, List.append_nil] at this
  have hk : min N.m (l.flatMap arcCode).length = N.m :=
    min_eq_left (hm ▸ length_le_arcCode l)
  rw [decodeNet, hw, reads_headP]
  simp only [hk, readArcs, ha, List.reverse_reverse]
  rfl

@[fun_prop]
theorem polyTime_decodeNet : PolyTime decodeNet := by
  have h : PolyTime fun w => Unary.mk (min (headP w).1.2.1 (headP w).2.length) :=
    PolyTime.mk_min (by with_reducible_and_instances fun_prop)
        (by with_reducible_and_instances fun_prop)
  unfold decodeNet
  with_reducible_and_instances fun_prop

/-! ## Output codes -/

/-- A schedule entry as two bits and an optional time. -/
def Side.data : Side → Bool × Bool × Option ℚ
  | .always => (true, true, none)
  | .never => (false, false, none)
  | .joins r => (true, false, some r)
  | .leaves r => (false, true, some r)

instance : Enc Side := ⟨fun s => enc s.data⟩

instance : LawfulEnc Side := ⟨fun {a b} h => by
  have := LawfulEnc.inj (α := Bool × Bool × Option ℚ) h
  cases a <;> cases b <;> simp_all [Side.data]⟩

namespace PolyTime
variable {α : Type*} [Enc α]

@[fun_prop]
theorem sideData {f : α → Side} (hf : PolyTime f) : PolyTime fun a => (f a).data :=
  hf.of_enc_eq fun _ => rfl

@[fun_prop]
theorem joins {f : α → ℚ} (hf : PolyTime f) : PolyTime fun a => Side.joins (f a) :=
  of_enc_eq (f := fun a => (true, false, some (f a)))
      (by with_reducible_and_instances fun_prop) fun _ => rfl

@[fun_prop]
theorem leaves {f : α → ℚ} (hf : PolyTime f) : PolyTime fun a => Side.leaves (f a) :=
  of_enc_eq (f := fun a => (false, true, some (f a)))
      (by with_reducible_and_instances fun_prop) fun _ => rfl

@[fun_prop]
theorem natCode {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => natCode (f a) := by
  have h := replicate (u := fun a => ⟨(f a).bits.length⟩)
      (by with_reducible_and_instances fun_prop) (const' true)
  exact (h.append (const' [false])).append hf.bits

@[fun_prop]
theorem ratCode {f : α → ℚ} (hf : PolyTime f) : PolyTime fun a => ratCode (f a) := by
  unfold DynamicFlows.ratCode; with_reducible_and_instances fun_prop

@[fun_prop]
theorem sideCode {f : α → Side} (hf : PolyTime f) : PolyTime fun a => sideCode (f a) := by
  have h : PolyTime fun a => [(f a).data.1, (f a).data.2.1] ++
      (f a).data.2.2.toList.flatMap DynamicFlows.ratCode := by with_reducible_and_instances fun_prop
  exact h.congr fun a => by cases f a <;> simp [Side.data, DynamicFlows.sideCode]

@[fun_prop]
theorem encSchedule {f : α → List Side} (hf : PolyTime f) :
    PolyTime fun a => encSchedule (f a) := by
  unfold DynamicFlows.encSchedule; with_reducible_and_instances fun_prop

@[fun_prop]
theorem encOut {f : α → List Side × ℚ} (hf : PolyTime f) : PolyTime fun a => encOut (f a) := by
  unfold DynamicFlows.encOut; with_reducible_and_instances fun_prop

end PolyTime

/-! ## Machines -/

/-- A polynomial-time function of the network data, followed by a polynomial-time output code,
runs on a Turing machine in polynomial time. -/
theorem feasibleMachine {β : Type} [Enc β] (f : NetData → β) (hf : PolyTime f)
    (out : β → List Bool) (ho : PolyTime out) :
    Nonempty (Turing.TM2ComputableInPolyTime encNet out fun N => f N.data) :=
  PolyTime.computable (fun w => out (f (decodeNet w)))
    ((ho.comp' (hf.comp' polyTime_decodeNet)).comp' PolyTime.val')
    fun N => by rw [decodeNet_encNet]

/-- The machine for schedules. -/
theorem scheduleMachine (f : NetData → List Side) (hf : PolyTime f) :
    Nonempty (Turing.TM2ComputableInPolyTime encNet encSchedule fun N => f N.data) :=
  feasibleMachine f hf _ (by with_reducible_and_instances fun_prop)

/-- The machine for schedules with a value. -/
theorem outMachine (f : NetData → List Side × ℚ) (hf : PolyTime f) :
    Nonempty (Turing.TM2ComputableInPolyTime encNet encOut fun N => f N.data) :=
  feasibleMachine f hf _ (by with_reducible_and_instances fun_prop)

/-! ## Automation test -/

example : PolyTime fun N : NetData =>
    ((List.range N.1.val).map fun v => if v = N.2.1 ∨ v ∈ N.2.2.2.2.2.2.map Prod.fst then
      Side.joins (N.2.2.2.2.2.1 / 2) else Side.never,
      ((N.2.2.2.2.2.2.filter fun e => decide (e.1 ≠ e.2.1)).map
        fun e => e.2.2.2 * e.2.2.1 + 1).getD N.2.2.2.1 0) := by
  with_reducible_and_instances fun_prop

example : PolyTime fun N : NetData =>
    (List.range (Unary.mk (N.1.val * N.2.2.2.2.2.2.length + 3)).val).flatMap fun i =>
      (List.range N.1.val).map fun j =>
        (N.2.2.2.2.2.2.getD (i * N.1.val + j) (0, 0, 0, 0)).2 := by
  simp -proj only [← Unary.length_units]
  with_reducible_and_instances fun_prop

example : PolyTime fun N : NetData =>
    N.2.2.2.2.2.2.zipIdx.any fun e =>
      decide (max e.1.2.2.2 0 ≤ 3 ∧ ¬ e.2 = 0) && (e.1.1 == 4) := by
  with_reducible_and_instances fun_prop

end DynamicFlows
end
end
