/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Bits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation

/-! Statement file. It defines the model and the three main propositions.
`DynamicFlows.Main` proves the two algorithmic ones, `oneChangeMinCut` and
`surroundingClaim`. `DynamicFlows.Fresh` proves `freshClaim`. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace DynamicFlows

/-- Exactly one arc changes its rate, once, at a rational time z.
Delays and rates are nonnegative rationals.
Arc indices distinguish parallel arcs and allow loops. -/
structure Net where
  n : ℕ
  m : ℕ
  s : Fin n
  t : Fin n
  distinct : s ≠ t
  src : Fin m → Fin n
  dst : Fin m → Fin n
  delay : Fin m → ℚ
  delayNonneg : ∀ e, 0 ≤ delay e
  cap : Fin m → ℚ
  capNonneg : ∀ e, 0 ≤ cap e
  changed : Fin m
  newCap : ℚ
  newNonneg : 0 ≤ newCap
  changes : newCap ≠ cap changed
  z : ℚ

abbrev Cut (N : Net) := Fin N.n → Set ℝ

def Net.valid (N : Net) (X : Cut N) : Prop :=
  (∀ v, MeasurableSet (X v)) ∧ X N.s = Set.univ ∧ X N.t = ∅

def Net.rate (N : Net) (e : Fin N.m) (r : ℝ) : ℝ :=
  if e = N.changed ∧ (N.z : ℝ) ≤ r then N.newCap else N.cap e

def Net.charge (N : Net) (X : Cut N) (e : Fin N.m) (r : ℝ) : ℝ :=
  (X (N.src e) ∩ {u | u + (N.delay e : ℝ) ∉ X (N.dst e)}).indicator (N.rate e) r

def Net.cost (N : Net) (A B : ℝ) (X : Cut N) : ℝ :=
  ∑ e, ∫ r in Set.Ico A (B - (N.delay e : ℝ)), N.charge X e r

def Net.minimum (N : Net) (A B : ℝ) (X : Cut N) : Prop :=
  N.valid X ∧ ∀ Y, N.valid Y → N.cost A B X ≤ N.cost A B Y

def Net.agree (N : Net) (X Y : Cut N) (a b : ℝ) : Prop :=
  ∀ v, ∀ r ∈ Set.Ico a b, (r ∈ X v ↔ r ∈ Y v)

def Net.tails (N : Net) (X : Cut N) (a b : ℝ) : Prop :=
  ∀ v, (∀ r < a, ∀ u < a, (r ∈ X v ↔ u ∈ X v)) ∧
    (∀ r ≥ b, ∀ u ≥ b, (r ∈ X v ↔ u ∈ X v))

/-- The integrand is a difference, including departures outside the edit. -/
def Net.stable (N : Net) (X : Cut N) : Prop :=
  ∀ (Y : Cut N), N.valid Y →
    (∃ a b : ℝ, a < b ∧ ∀ v, ∀ r ∉ Set.Ico a b, (r ∈ Y v ↔ r ∈ X v)) →
      let diff := fun r => ∑ e, (N.charge Y e r - N.charge X e r)
      Integrable diff volume ∧ 0 ≤ ∫ r, diff r

def Net.staticCost (N : Net) (after : Bool) (S : Finset (Fin N.n)) : ℚ :=
  ∑ e, if N.src e ∈ S ∧ N.dst e ∉ S then
    (if after = true ∧ e = N.changed then N.newCap else N.cap e) else 0

def Net.staticMin (N : Net) (after : Bool) (m : ℚ) : Prop :=
  (∃ S, N.s ∈ S ∧ N.t ∉ S ∧ N.staticCost after S = m) ∧
  ∀ S, N.s ∈ S → N.t ∉ S → m ≤ N.staticCost after S

inductive Side
  | always | never | joins (time : ℚ) | leaves (time : ℚ)

def Side.times : Side → Set ℝ
  | .always => Set.univ
  | .never => ∅
  | .joins r => Set.Ici (r : ℝ)
  | .leaves r => Set.Iio (r : ℝ)

def uniformDirection {n : ℕ} (σ : Fin n → Side) : Prop :=
  (∀ i r, σ i ≠ .joins r) ∨ (∀ i r, σ i ≠ .leaves r)

/-- Binary digits with a unary length prefix. -/
def natCode (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

def ratCode (x : ℚ) : List Bool :=
  [decide (x.num < 0)] ++ natCode x.num.natAbs ++ natCode x.den

/-- One marker per vertex counts isolated vertices in the binary input. -/
def encNet (N : Net) : List Bool :=
  natCode N.n ++ List.replicate N.n false ++ natCode N.m ++
  natCode N.s.val ++ natCode N.t.val ++ natCode N.changed.val ++
  ratCode N.newCap ++ ratCode N.z ++
  (List.ofFn fun e : Fin N.m =>
    natCode (N.src e).val ++ natCode (N.dst e).val ++
    ratCode (N.delay e) ++ ratCode (N.cap e)).flatten

def sideCode : Side → List Bool
  | .always => [true, true]
  | .never => [false, false]
  | .joins r => [true, false] ++ ratCode r
  | .leaves r => [false, true] ++ ratCode r

def encSchedule (out : List Side) : List Bool :=
  natCode out.length ++ out.flatMap sideCode

def encOut (out : List Side × ℚ) : List Bool :=
  encSchedule out.1 ++ ratCode out.2

/-- Agreement on every bounded observation interval with an optimum on
each sufficiently padded window. No affine value is required here. -/
def Net.padded (N : Net) (X : Cut N) : Prop :=
  ∀ a b : ℝ, ∃ R : ℝ, ∀ A B : ℝ, A ≤ -R → R ≤ B →
    ∃ Y, N.minimum A B Y ∧ N.agree X Y a b

/-- Main claim, proved in `DynamicFlows.oneChange`. Each vertex may switch at most once.
The two directions may both occur in the list. -/
def oneChangeMinCut : Prop :=
  ∃ alg : Net → List Side,
    Nonempty (Turing.TM2ComputableInPolyTime encNet encSchedule alg) ∧
    ∀ N : Net, ∃ σ : Fin N.n → Side, alg N = List.ofFn σ ∧
      let X := fun v => (σ v).times
      N.valid X ∧ N.padded X

/-- All sufficiently padded windows have the exact affine cost and
a minimizer agreeing on the requested interval. Padding on each side
can increase independently. The same rational intercept works throughout. -/
def Net.extension (N : Net) (X : Cut N) (c : ℚ) : Prop :=
  ∃ lo hi : ℚ, N.staticMin false lo ∧ N.staticMin true hi ∧
    ∀ a b : ℝ, a < b → ∃ R : ℝ, 0 < R ∧ -R < a ∧ b < R ∧
      ∀ A B : ℝ, A ≤ -R → R ≤ B → ∃ Y, N.minimum A B Y ∧
        N.agree X Y a b ∧ N.cost A B Y =
          ((N.z : ℝ) - A) * lo + (B - N.z) * hi + c

/-- Stronger main claim, proved in `DynamicFlows.surrounding`. All switches in
the output have the same direction, and the least cost on every window that
extends far enough on both sides is an affine function of its two ends. When
the least minimum side before the change is not contained in the greatest one
after it, the proof can place the extra rising layer beyond any fixed observation
window, so only the falling layer remains in the output. -/
def surroundingClaim : Prop :=
  ∃ alg : Net → List Side × ℚ,
    Nonempty (Turing.TM2ComputableInPolyTime encNet encOut alg) ∧
    ∀ N : Net, ∃ σ : Fin N.n → Side, (alg N).1 = List.ofFn σ ∧
      uniformDirection σ ∧
      let X := fun v => (σ v).times
      N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧
        N.stable X ∧ N.extension X (alg N).2

/-- Fresh boundaries require standalone minimality on the same interval
that bounds the tails. Each enclosing interval needs just one larger optimal window. -/
def Net.fresh (N : Net) (X : Cut N) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ N.tails X a b ∧ N.minimum a b X ∧
    ∀ l r : ℝ, l ≤ a → b ≤ r → ∃ A B : ℝ, A ≤ l ∧ r ≤ B ∧
      (A < l ∨ r < B) ∧ ∃ Y, N.minimum A B Y ∧ N.agree X Y l r

/-- Vertices ordered s,u,v,w,t. Arcs ordered su,uv,vt,sw,wt. -/
def twoPaths : Net where
  n := 5
  m := 5
  s := 0
  t := 4
  distinct := of_decide_eq_true rfl
  src := ![0,1,2,0,3]
  dst := ![1,2,4,3,4]
  delay := ![1,4,1,1,1]
  delayNonneg := of_decide_eq_true rfl
  cap := ![1,4,2,1,2]
  capNonneg := of_decide_eq_true rfl
  changed := 0
  newCap := 3
  newNonneg := of_decide_eq_true rfl
  changes := of_decide_eq_true rfl
  z := 0

/-- The explicit two-path network has no solution with fresh boundaries. -/
def freshClaim : Prop := ¬ ∃ X, twoPaths.fresh X

end DynamicFlows
end
end
