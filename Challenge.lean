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
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Order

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

@[expose] public section
noncomputable section
namespace DynamicFlows

abbrev SourceSide (N : Net) := Finset (Fin N.n)

def Net.admissible (N : Net) (S : SourceSide N) : Prop := N.s ∈ S ∧ N.t ∉ S

/-- Static cost when only the distinguished arc is assigned rate p. -/
def Net.atRate (N : Net) (p : ℚ) (S : SourceSide N) : ℚ :=
  ∑ e, if N.src e ∈ S ∧ N.dst e ∉ S then
    (if e = N.changed then p else N.cap e) else 0

theorem originalRate (N : Net) (S : SourceSide N) :
    N.atRate (N.cap N.changed) S = N.staticCost false S := by
  sorry

theorem finalRate (N : Net) (S : SourceSide N) :
    N.atRate N.newCap S = N.staticCost true S := by
  sorry

theorem rateDifference (N : Net) (S : SourceSide N) (p r : ℚ) :
    N.atRate p S - N.atRate r S =
      if N.src N.changed ∈ S ∧ N.dst N.changed ∉ S then p-r else 0 := by
  sorry

theorem staticExists (N : Net) (after : Bool) :
    ∃ m, N.staticMin after m := by
  sorry

/-- For a nondecreasing change the increase in static value lies
between zero and the increase in the single arc rate. -/
theorem staticGap (N : Net) (inc : N.cap N.changed ≤ N.newCap)
    (l h : ℚ) (lo : N.staticMin false l) (hi : N.staticMin true h) :
    l ≤ h ∧ h-l ≤ N.newCap - N.cap N.changed := by
  sorry

/-- For a nondecreasing change, at the old rate plus the increase in minimum
value, every low minimizer and every high minimizer is a minimizer. No crossing
class is required to be inhabited. This includes a changed loop. -/
theorem staticTie (N : Net) (inc : N.cap N.changed ≤ N.newCap)
    (l h : ℚ) (lo : N.staticMin false l) (hi : N.staticMin true h) :
    let p := N.cap N.changed + (h-l)
    N.cap N.changed ≤ p ∧ p ≤ N.newCap ∧
    ∀ S : SourceSide N, N.admissible S →
      h ≤ N.atRate p S ∧
      (N.staticCost false S = l ∨ N.staticCost true S = h → N.atRate p S = h) := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- Sorting the two departure bits and the two arrival bits cannot
increase the sum of the two directed crossing indicators. -/
theorem bitSort (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] (r : ℚ) (hr : 0 ≤ r) :
    (if (a ∧ b) ∧ ¬(c ∧ d) then r else 0) +
    (if (a ∨ b) ∧ ¬(c ∨ d) then r else 0) ≤
    (if a ∧ ¬c then r else 0) + (if b ∧ ¬d then r else 0) := by
  sorry

/-- Static directed cut costs are submodular for every nonnegative
choice of the changed rate. -/
theorem staticSubmodular (N : Net) (p : ℚ) (hp : 0 ≤ p) (S T : SourceSide N) :
    N.atRate p (S ∩ T) + N.atRate p (S ∪ T) ≤ N.atRate p S + N.atRate p T := by
  sorry

def Net.opt (N : Net) (p : ℚ) (S : SourceSide N) : Prop :=
  N.admissible S ∧ ∀ T, N.admissible T → N.atRate p S ≤ N.atRate p T

theorem admissibleMeet (N : Net) {S T : SourceSide N}
    (s : N.admissible S) (t : N.admissible T) : N.admissible (S ∩ T) := by
  sorry

theorem admissibleJoin (N : Net) {S T : SourceSide N}
    (s : N.admissible S) (t : N.admissible T) : N.admissible (S ∪ T) := by
  sorry

/-- At a nonnegative rate, the intersection and union of any two minimizing
sides also minimize. -/
theorem closedMinima (N : Net) (p : ℚ) (hp : 0 ≤ p) (S T : SourceSide N)
    (s : N.opt p S) (t : N.opt p T) :
    N.opt p (S ∩ T) ∧ N.opt p (S ∪ T) := by
  sorry

/-- Every nonnegative rate admits an inclusion-smallest and an
inclusion-largest minimizing source side, including when ties occur. -/
theorem extremeMinima (N : Net) (p : ℚ) (hp : 0 ≤ p) :
    ∃ L H : SourceSide N, N.opt p L ∧ N.opt p H ∧
      ∀ S : SourceSide N, N.opt p S → L ⊆ S ∧ S ⊆ H := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
namespace DynamicFlows

/-- For a nondecreasing change, if the least old minimizer is not contained in
the greatest new one, the changed arc leaves the old side. Neither endpoint
belongs to the new side. -/
theorem incomparableEnds (N : Net) (inc : N.cap N.changed ≤ N.newCap)
    (l h : ℚ) (lo : N.staticMin false l) (hi : N.staticMin true h)
    (L H : SourceSide N) (ls : N.admissible L) (hs : N.admissible H)
    (leq : N.staticCost false L = l) (heq : N.staticCost true H = h)
    (least : ∀ S, N.admissible S → N.staticCost false S = l → L ⊆ S)
    (greatest : ∀ S, N.admissible S → N.staticCost true S = h → S ⊆ H)
    (bad : ¬ L ⊆ H) :
    N.src N.changed ∈ L ∧ N.dst N.changed ∉ L ∧
      N.src N.changed ∉ H ∧ N.dst N.changed ∉ H := by
  sorry

/-- Static preparation of the two middle transitions for a nondecreasing
change. This uses the smallest old minimizer and the largest new one. All four
endpoint partitions minimize simultaneously at one nonnegative rate. -/
theorem transitionSides (N : Net) (inc : N.cap N.changed ≤ N.newCap) :
    ∃ (l h p : ℚ) (L H : SourceSide N),
      N.staticMin false l ∧ N.staticMin true h ∧
      N.cap N.changed ≤ p ∧ p ≤ N.newCap ∧ p = N.cap N.changed + (h-l) ∧
      N.opt (N.cap N.changed) L ∧ N.opt N.newCap H ∧
      (∀ S, N.opt (N.cap N.changed) S → L ⊆ S) ∧
      (∀ S, N.opt N.newCap S → S ⊆ H) ∧
      N.opt p L ∧ N.opt p H ∧ N.opt p (L ∩ H) ∧ N.opt p (L ∪ H) ∧
      N.atRate p L = h ∧ N.atRate p H = h ∧
      (L ⊆ H ∨ (N.src N.changed ∈ L ∧ N.dst N.changed ∉ L ∧
        N.src N.changed ∉ H ∧ N.dst N.changed ∉ H)) := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- Keep precisely the departures at or after `A` whose arrivals precede
`B`. -/
def Net.window (N : Net) (A B : ℝ) (X : Cut N) (e : Fin N.m) : ℝ → ℝ :=
  (Ico A (B - (N.delay e : ℝ))).indicator (N.charge X e)

theorem windowIntegrable (N : Net) (A B : ℝ) (X : Cut N) (hx : N.valid X)
    (e : Fin N.m) : Integrable (N.window A B X e) := by
  sorry

/-- Reindex each arc separately by a time translation. -/
def Net.grouped (N : Net) (A B : ℝ) (X : Cut N) (shift : Fin N.m → ℝ) (r : ℝ) : ℝ :=
  ∑ e, N.window A B X e (r + shift e)

theorem groupCost (N : Net) (A B : ℝ) (X : Cut N) (hx : N.valid X)
    (shift : Fin N.m → ℝ) :
    Integrable (N.grouped A B X shift) ∧
      (∫ r, N.grouped A B X shift r) = N.cost A B X := by
  sorry

/-- If a valid cut, regrouped with the same shifts, costs nowhere more than a
minimum, the two regrouped costs tie almost everywhere. -/
theorem optimalGroups (N : Net) (A B : ℝ) (X Y : Cut N) (hx : N.minimum A B X)
    (hy : N.valid Y) (shift : Fin N.m → ℝ)
    (le : ∀ r, N.grouped A B Y shift r ≤ N.grouped A B X shift r) :
    N.grouped A B Y shift =ᵐ[volume] N.grouped A B X shift := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- Group the five arcs by path departure from the source. -/
def offsets : Fin twoPaths.m → ℝ := ![0,1,5,0,1]

def bill (A B r : ℝ) (i j k : Prop) : ℝ :=
  (if A ≤ r ∧ r < B - 1 ∧ ¬ i then (if 0 ≤ r then 3 else 1) else 0) +
  (if A ≤ r + 1 ∧ r + 1 < B - 4 ∧ i ∧ ¬ j then 4 else 0) +
  (if A ≤ r + 5 ∧ r + 5 < B - 1 ∧ j then 2 else 0) +
  (if A ≤ r ∧ r < B - 1 ∧ ¬ k then 1 else 0) +
  (if A ≤ r + 1 ∧ r + 1 < B - 1 ∧ k then 2 else 0)

theorem pathBill (A B r : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.valid X) :
    twoPaths.grouped A B X offsets r =
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3) := by
  sorry

/-- Reconstruct a cut from three measurable sets in source departure coordinates. -/
def fromGroups (U V W : Set ℝ) : Cut twoPaths :=
  ![univ, {t | t - 1 ∈ U}, {t | t - 5 ∈ V}, {t | t - 1 ∈ W}, ∅]

theorem groupsValid (U V W : Set ℝ) (hu : MeasurableSet U)
    (hv : MeasurableSet V) (hw : MeasurableSet W) :
    twoPaths.valid (fromGroups U V W) := by
  sorry

theorem billComparison (A B : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.minimum A B X)
    (U V W : Set ℝ) (hu : MeasurableSet U) (hv : MeasurableSet V) (hw : MeasurableSet W)
    (le : ∀ r, bill A B r (r ∈ U) (r ∈ V) (r ∈ W) ≤
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3)) :
    ∀ᵐ r : ℝ, bill A B r (r ∈ U) (r ∈ V) (r ∈ W) =
      bill A B r (r+1 ∈ X 1) (r+5 ∈ X 2) (r+1 ∈ X 3) := by
  sorry

/-- On the two-path network all complete groups have a unique cheapest
triple. -/
theorem completeBill (A B r : ℝ) (ha : A ≤ r) (hb : r < B - 6) (i j k : Prop) :
    bill A B r (0 ≤ r) (0 ≤ r) False ≤ bill A B r i j k ∧
    (bill A B r (0 ≤ r) (0 ≤ r) False = bill A B r i j k →
      (i ↔ 0 ≤ r) ∧ (j ↔ 0 ≤ r) ∧ ¬ k) := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

theorem completeGroups (A B : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.minimum A B X) :
    ∀ᵐ r : ℝ, r ∈ Ico A (B-6) →
      (r+1 ∈ X 1 ↔ 0 ≤ r) ∧ (r+5 ∈ X 2 ↔ 0 ≤ r) ∧ r+1 ∉ X 3 := by
  sorry

/-- On the two-path network and a window of length at least two, every optimum
has the intermediate vertex of the second path inside at almost every time of
the final unit. There that vertex has an incoming arc but no outgoing arc. -/
theorem lastGroups (A B : ℝ) (X : Fin 5 → Set ℝ) (hx : twoPaths.minimum A B X)
    (len : A ≤ B - 2) :
    ∀ᵐ r : ℝ, r ∈ Ico (B-2) (B-1) → r+1 ∈ X 3 := by
  sorry

theorem sampleInterval (a b : ℝ) (lt : a < b) (P : ℝ → Prop) (hp : ∀ᵐ r, P r) :
    ∃ r ∈ Ico a b, P r := by
  sorry

/-- On the two-path network, agreement with just one sufficiently extended
optimum already rules out fresh boundaries. The same samples witness the two
tail constraints. -/
theorem noFreshWindow (a b l u A B : ℝ) (X Y : Fin 5 → Set ℝ)
    (left : l ≤ min a (-10)) (right : max b 10 + 6 ≤ u)
    (ha : A ≤ l) (hb : u ≤ B) (tails : twoPaths.tails X a b)
    : ¬ (twoPaths.minimum a b X ∧ twoPaths.minimum A B Y ∧ twoPaths.agree X Y l u) := by
  sorry

/-- The two internally vertex-disjoint paths refute existence with fresh finite boundaries. -/
theorem freshImpossible : freshClaim := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

def splice (N : Net) (Y W : Cut N) (a b : ℝ) : Cut N :=
  fun v => (Y v ∩ Ico a b) ∪ (W v \ Ico a b)

theorem spliceValid (N : Net) (Y W : Cut N) (a b : ℝ)
    (hy : N.valid Y) (hw : N.valid W) : N.valid (splice N Y W a b) := by
  sorry

theorem chargeCongr (N : Net) (X Y : Cut N) (e : Fin N.m) (r : ℝ)
    (hs : r ∈ X (N.src e) ↔ r ∈ Y (N.src e))
    (ht : r + N.delay e ∈ X (N.dst e) ↔ r + N.delay e ∈ Y (N.dst e)) :
    N.charge X e r = N.charge Y e r := by
  sorry

/-- For an arc of delay at most M, an edit on [a,b) affects departures back to
a-M. Both ends of every affected arc lie in the agreement interval [a-M,b+M),
including for zero delays. That interval lies inside the window. -/
theorem spliceCharge (N : Net) (X Y W : Cut N) (a b M A B : ℝ)
    (outside : ∀ v, ∀ r ∉ Ico a b, (r ∈ Y v ↔ r ∈ X v))
    (eq : N.agree X W (a-M) (b+M)) (left : A ≤ a-M) (right : b+M ≤ B)
    (e : Fin N.m) (bound : (N.delay e : ℝ) ≤ M) (r : ℝ) :
    N.window A B (splice N Y W a b) e r - N.window A B W e r =
      N.charge Y e r - N.charge X e r := by
  sorry

/-- Forget the affine value. An interval with reversed or equal endpoints
is empty, so agreement follows by restricting a larger interval. -/
theorem extensionPadded (N : Net) (X : Cut N) (c : ℚ) (ext : N.extension X c) :
    N.padded X := by
  sorry

/-- The agreement guarantee alone suffices for stability. -/
theorem paddedStable (N : Net) (X : Cut N) (ext : N.padded X) :
    N.stable X := by
  sorry

/-- Every cut admitting the stated finite extensions is stable
under every bounded measurable edit, with the full departure cost counted. -/
theorem extensionStable (N : Net) (X : Cut N) (c : ℚ) (ext : N.extension X c) :
    N.stable X := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- For rates `0 ≤ p ≤ q`, keep an optimum at `p` fixed and uncross an optimum
at `q` against it. If the high side avoids the changed arc, at least one of
meet and join avoids it. -/
theorem nestedIncrease (N : Net) (p q : ℚ) (hp : 0 ≤ p) (inc : p ≤ q) :
    ∃ L H, N.opt p L ∧ N.opt q H ∧ (L ⊆ H ∨ H ⊆ L) := by
  sorry

theorem nestedSides (N : Net) :
    ∃ L H, N.opt (N.cap N.changed) L ∧ N.opt N.newCap H ∧ (L ⊆ H ∨ H ⊆ L) := by
  sorry

def schedule (N : Net) (L H : SourceSide N) (v : Fin N.n) : Side :=
  if v ∈ L then (if v ∈ H then .always else .leaves N.z)
  else (if v ∈ H then .joins N.z else .never)

theorem scheduleDirection (N : Net) (L H : SourceSide N) (sub : L ⊆ H ∨ H ⊆ L) :
    uniformDirection (schedule N L H) := by
  sorry

def instant (N : Net) (L H : SourceSide N) : Cut N := fun v => (schedule N L H v).times

theorem instantMem (N : Net) (L H : SourceSide N) (r : ℝ) (v : Fin N.n) :
    r ∈ instant N L H v ↔ v ∈ (if (N.z : ℝ) ≤ r then H else L) := by
  sorry

theorem instantValid (N : Net) (L H : SourceSide N) (lo : N.admissible L)
    (hi : N.admissible H) :
    N.valid (instant N L H) ∧
      N.tails (instant N L H) ((N.z : ℝ) - 1) (N.z : ℝ) := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

def slice (N : Net) (X : Cut N) (r : ℝ) : SourceSide N :=
  Finset.univ.filter (fun v => r ∈ X v)

theorem instantDensity (N : Net) (hd : ∀ e, N.delay e = 0) (A B r : ℝ)
    (X : Cut N) : N.grouped A B X (fun _ => 0) r =
      if r ∈ Ico A B then
        (N.staticCost (decide ((N.z : ℝ) ≤ r)) (slice N X r) : ℝ) else 0 := by
  sorry

theorem instantMinimum (N : Net) (hd : ∀ e, N.delay e = 0) (L H : SourceSide N)
    (lo : N.opt (N.cap N.changed) L) (hi : N.opt N.newCap H) (A B : ℝ) :
    N.minimum A B (instant N L H) := by
  sorry

theorem instantCost (N : Net) (hd : ∀ e, N.delay e = 0) (L H : SourceSide N)
    (lo : N.admissible L) (hi : N.admissible H) (A B : ℝ)
    (ha : A ≤ (N.z : ℝ)) (hb : (N.z : ℝ) ≤ B) :
    N.cost A B (instant N L H) =
      ((N.z : ℝ) - A) * N.staticCost false L + (B - N.z) * N.staticCost true H := by
  sorry

theorem instantExtension (N : Net) (hd : ∀ e, N.delay e = 0) (L H : SourceSide N)
    (lo : N.opt (N.cap N.changed) L) (hi : N.opt N.newCap H) :
    N.extension (instant N L H) 0 := by
  sorry

/-- Zero delays, either sign of the capacity change. The rational intercept
is zero and the same assignment optimizes every finite window. -/
theorem zeroDelaySolution (N : Net) (hd : ∀ e, N.delay e = 0) :
    ∃ σ : Fin N.n → Side, uniformDirection σ ∧
      let X := fun v => (σ v).times
      N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧
        N.stable X ∧ N.extension X 0 ∧ ∀ A B : ℝ, N.minimum A B X := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

/-- At source departures `r ≥ A`, choose 11 on the first path if `0 ≤ r`, when
the new rate applies, or if `B - 6 ≤ r`, when its last arc no longer fits, and
choose 1 on the second path if `B - 2 ≤ r`. All other bits are 0. -/
def pathPlan (A B : ℝ) : Cut twoPaths :=
  let U := Ici A ∩ (Ici 0 ∪ Ici (B-6))
  fromGroups U U (Ici A ∩ Ici (B-2))

def pathValue (A B r : ℝ) : ℝ :=
  (if r ∈ Ico A (B-6) then (if 0 ≤ r then 2 else 1) else 0) +
  (if r ∈ Ico A (B-2) then 1 else 0)

theorem bestBill (A B r : ℝ) (i j k : Prop) :
    pathValue A B r ≤ bill A B r i j k := by
  sorry

theorem planGroups (A B r : ℝ) :
    twoPaths.grouped A B (pathPlan A B) offsets r = pathValue A B r := by
  sorry

theorem pathMinimum (A B : ℝ) :
    twoPaths.minimum A B (pathPlan A B) ∧
      twoPaths.cost A B (pathPlan A B) = ∫ r, pathValue A B r := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

theorem pathStatic : twoPaths.staticMin false 2 ∧ twoPaths.staticMin true 3 := by
  sorry

theorem pathAffine (A B : ℝ) (left : A ≤ 0) (right : 6 ≤ B) :
    twoPaths.cost A B (pathPlan A B) = -A * 2 + B * 3 - 14 := by
  sorry

def pathSides : Fin 5 → Side := ![.always,.joins 1,.joins 5,.never,.never]

def pathCut : Cut twoPaths := fun v => (pathSides v).times

theorem pathAgreement (a b A B : ℝ) (left : A ≤ a-5) (right : b+6 ≤ B) :
    twoPaths.agree pathCut (pathPlan A B) a b := by
  sorry

theorem pathExtension : twoPaths.extension pathCut (-14) := by
  sorry

/-- With the surrounding network retained, the same delayed example
has a stable one-direction solution and affine intercept -14. -/
theorem pathSurrounding :
    uniformDirection pathSides ∧ twoPaths.valid pathCut ∧ twoPaths.tails pathCut 1 5 ∧
      twoPaths.stable pathCut ∧ twoPaths.extension pathCut (-14) := by
  sorry

end DynamicFlows
end
end

/-! ### Integer-time transitions and general delays -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

/-- A source side at every integer time. -/
abbrev Path (N : Net) := ℤ → SourceSide N

/-- Static weight of an arc when the distinguished arc has rate p. -/
def Net.weight (N : Net) (p : ℚ) (e : Fin N.m) : ℚ :=
  if e = N.changed then p else N.cap e

/-- Delayed crossing cost at departure time k with the changed rate fixed at p. -/
def Net.flux (N : Net) (D : Fin N.m → ℕ) (p : ℚ) (X : Path N) (k : ℤ) : ℚ :=
  ∑ e, if N.src e ∈ X k ∧ N.dst e ∉ X (k + D e) then N.weight p e else 0

/-- The changed arc is crossed at departure k. -/
def Net.crosses (N : Net) (D : Fin N.m → ℕ) (X : Path N) (k : ℤ) : Prop :=
  N.src N.changed ∈ X k ∧ N.dst N.changed ∉ X (k + D N.changed)

/-- The path is R far to the left and S far to the right. -/
def goes (X : Path N) (R S : SourceSide N) : Prop :=
  ∃ lo hi : ℤ, (∀ k < lo, X k = R) ∧ ∀ k ≥ hi, X k = S

/-- The static reference with a step at time zero. -/
def Net.base (N : Net) (p : ℚ) (R S : SourceSide N) (k : ℤ) : ℚ :=
  if k < 0 then N.atRate p R else N.atRate p S

/-- Total excess of a transition over its two static costs. -/
def Net.excess (N : Net) (D : Fin N.m → ℕ) (p : ℚ) (R S : SourceSide N) (X : Path N) : ℚ :=
  ∑' k, (N.flux D p X k - N.base p R S k)

/-- Vertices of S outside R enter at their own time. -/
def rise (R S : SourceSide N) (t : Fin N.n → ℤ) : Path N := fun k =>
  Finset.univ.filter fun v => v ∈ R ∨ v ∈ S ∧ t v ≤ k

/-- Vertices of R outside S leave at their own time. -/
def fall (R S : SourceSide N) (t : Fin N.n → ℤ) : Path N := fun k =>
  Finset.univ.filter fun v => v ∈ S ∨ v ∈ R ∧ k < t v

/-- Sorting a transition squeezed between its two ends at a nonnegative rate,
rising case. -/
theorem riseSort {p : ℚ} (hp : 0 ≤ p) {X : Path N} {R S : SourceSide N} (h : goes X R S)
    (lower : ∀ k, R ⊆ X k) (upper : ∀ k, X k ⊆ S) :
    ∃ t : Fin N.n → ℤ, N.excess D p R S (rise R S t) ≤ N.excess D p R S X ∧
      ∀ v ∈ S, v ∉ R → ((∀ k < 0, v ∉ X k) → 0 ≤ t v) ∧ ((∀ k ≥ 0, v ∈ X k) → t v ≤ 0) := by
  sorry

/-- Sorting a transition squeezed between its two ends at a nonnegative rate,
falling case. -/
theorem fallSort {p : ℚ} (hp : 0 ≤ p) {X : Path N} {R S : SourceSide N} (h : goes X R S)
    (lower : ∀ k, S ⊆ X k) (upper : ∀ k, X k ⊆ R) :
    ∃ t : Fin N.n → ℤ, N.excess D p R S (fall R S t) ≤ N.excess D p R S X := by
  sorry

/-- The balancing rate, for either sign of the change. Both static optima
are the common value m corrected by the forced use of the changed arc. -/
theorem balance (N : Net) {lo hi : ℚ}
    (hl : ∃ S, N.opt (N.cap N.changed) S ∧ N.atRate (N.cap N.changed) S = lo)
    (hh : ∃ S, N.opt N.newCap S ∧ N.atRate N.newCap S = hi) :
    let q := min (N.cap N.changed) N.newCap + |hi - lo|
    let m := max lo hi
    min (N.cap N.changed) N.newCap ≤ q ∧ q ≤ max (N.cap N.changed) N.newCap ∧
      (∀ S, N.admissible S → m ≤ N.atRate q S) ∧
      lo = m + min 0 (N.cap N.changed - q) ∧ hi = m + min 0 (N.newCap - q) := by
  sorry

/-- Use of the changed arc is forced when its rate is on the cheap side. -/
def fits (q r : ℚ) (c : Prop) : Prop := (r < q → c) ∧ (q < r → ¬ c)

/-- The rates, values and extreme sides used by the middle interval. -/
structure Balanced (N : Net) (q m lo hi : ℚ) (L H : SourceSide N) : Prop where
  nonneg : 0 ≤ q
  below : min (N.cap N.changed) N.newCap ≤ q
  above : q ≤ max (N.cap N.changed) N.newCap
  bound : ∀ S, N.admissible S → m ≤ N.atRate q S
  loEq : lo = m + min 0 (N.cap N.changed - q)
  hiEq : hi = m + min 0 (N.newCap - q)
  optL : N.opt (N.cap N.changed) L
  optH : N.opt N.newCap H
  valL : N.atRate (N.cap N.changed) L = lo
  valH : N.atRate N.newCap H = hi
  least : ∀ S, N.opt (N.cap N.changed) S → L ⊆ S
  greatest : ∀ S, N.opt N.newCap S → S ⊆ H

/-- Every network has balanced data for its two static problems. -/
theorem balancedExists (N : Net) : ∃ q m lo hi L H, Balanced N q m lo hi L H := by
  sorry

/-- Rate of the changed arc for departures at integer time k. -/
def Net.epoch (N : Net) (k : ℤ) : ℚ := if k < 0 then N.cap N.changed else N.newCap

/-- Delayed crossing cost with the actual rate at each departure. -/
def Net.actual (N : Net) (D : Fin N.m → ℕ) (X : Path N) (k : ℤ) : ℚ :=
  N.flux D (N.epoch k) X k

/-- The static minimum in force at integer time k. -/
def step (lo hi : ℚ) (k : ℤ) : ℚ := if k < 0 then lo else hi

/-- Excess over the two static epochs. -/
def Net.middle (N : Net) (D : Fin N.m → ℕ) (lo hi : ℚ) (X : Path N) : ℚ :=
  ∑' k, (N.actual D X k - step lo hi k)

variable {q m lo hi : ℚ} {L H : SourceSide N}

/-- For balanced data, the actual middle excess dominates the balanced one,
with equality when the changed arc is used exactly as each epoch requires. -/
theorem middleBound (b : Balanced N q m lo hi L H) {X : Path N} (h : goes X L H) :
    N.excess D q L H X ≤ N.middle D lo hi X ∧
      ((∀ k, fits q (N.epoch k) (N.crosses D X k)) →
        N.middle D lo hi X = N.excess D q L H X) := by
  sorry

/-- Admissible opening layers, starting at time zero. -/
def Net.opening (N : Net) (L : SourceSide N) (Y : Path N) : Prop :=
  goes Y ∅ L ∧ (∀ k < 0, Y k = ∅) ∧ ∀ k ≥ 0, N.s ∈ Y k ∧ Y k ⊆ L

/-- Admissible closing layers, ending at time zero. -/
def Net.closing (N : Net) (H : SourceSide N) (Z : Path N) : Prop :=
  goes Z H Finset.univ ∧ (∀ k < 0, H ⊆ Z k ∧ N.t ∉ Z k) ∧ ∀ k ≥ 0, Z k = Finset.univ

/-- Shift all times by one constant, so that the tail of the changed arc has
time zero if `tail` holds, and its head has the delay as its time otherwise. An
end that the layer does not move has no switch there. -/
def pin (N : Net) (D : Fin N.m → ℕ) (tail : Prop) (t : Fin N.n → ℤ) : Fin N.n → ℤ :=
  fun v => t v + if tail then -t (N.src N.changed) else D N.changed - t (N.dst N.changed)

/-- The part of the middle transition that stays near the change. -/
def core (N : Net) (D : Fin N.m → ℕ) (L H : SourceSide N) (t u : Fin N.n → ℤ) : Path N :=
  if L ⊆ H then rise L H (pin N D (N.newCap < N.cap N.changed) u)
  else fall L (L ∩ H) (pin N D (N.cap N.changed < N.newCap) t)

/-- Switch times of an opening layer. -/
def Net.starts (N : Net) (L : SourceSide N) (t : Fin N.n → ℤ) : Prop :=
  t N.s = 0 ∧ ∀ v ∈ L, 0 ≤ t v

/-- Switch times of a closing layer. -/
def Net.stops (N : Net) (H : SourceSide N) (t : Fin N.n → ℤ) : Prop :=
  t N.t = 0 ∧ ∀ v ∉ H, t v ≤ 0

/-- Optimal switch times of the four layers. The first and last layers use
the original and final rates, respectively. The middle layers use the balancing rate. -/
structure Layers (N : Net) (D : Fin N.m → ℕ) (q : ℚ) (L H : SourceSide N)
    (first down up last : Fin N.n → ℤ) : Prop where
  starts : N.starts L first
  stops : N.stops H last
  firstMin : ∀ t, N.starts L t → N.excess D (N.cap N.changed) ∅ L (rise ∅ L first) ≤
    N.excess D (N.cap N.changed) ∅ L (rise ∅ L t)
  downMin : ∀ t, N.excess D q L (L ∩ H) (fall L (L ∩ H) down) ≤
    N.excess D q L (L ∩ H) (fall L (L ∩ H) t)
  upMin : ∀ t, N.excess D q (L ∩ H) H (rise (L ∩ H) H up) ≤
    N.excess D q (L ∩ H) H (rise (L ∩ H) H t)
  lastMin : ∀ t, N.stops H t → N.excess D N.newCap H Finset.univ (rise H Finset.univ last) ≤
    N.excess D N.newCap H Finset.univ (rise H Finset.univ t)

/-- The sum of the four excesses at the supplied times. With balanced cuts,
minimizing layers and compatible delays on a positive grid, this is the affine
intercept in grid units. -/
def Net.charges (N : Net) (D : Fin N.m → ℕ) (q : ℚ) (L H : SourceSide N)
    (first down up last : Fin N.n → ℤ) : ℚ :=
  N.excess D (N.cap N.changed) ∅ L (rise ∅ L first) +
    (N.excess D q L (L ∩ H) (fall L (L ∩ H) down) +
      N.excess D q (L ∩ H) H (rise (L ∩ H) H up)) +
    N.excess D N.newCap H Finset.univ (rise H Finset.univ last)

/-- Objective of one arc from i to j when the side moves from A up to B and
vertex v of B outside A moves at time t v. -/
def arcForm {n : ℕ} (A B : Finset (Fin n)) (i j : Fin n) (d : ℤ) (t : Fin n → ℤ) : ℤ :=
  if i ∈ A then (if j ∈ B ∧ j ∉ A then t j - d else 0)
  else if i ∈ B then
    (if j ∈ A then 0 else if j ∈ B then max 0 (t j - t i - d) else -t i)
  else 0

/-- Objective of a transition from A up to B with signed delays d. -/
def Net.form (N : Net) (p : ℚ) (d : Fin N.m → ℤ) (A B : SourceSide N) (t : Fin N.n → ℤ) : ℚ :=
  ∑ e, N.weight p e * (arcForm A B (N.src e) (N.dst e) (d e) t : ℤ)

/-- Objective of a rising transition from `R` to `S`, where `R ⊆ S`. -/
theorem excessRise (p : ℚ) {R S : SourceSide N} (sub : R ⊆ S) (t : Fin N.n → ℤ) :
    N.excess D p R S (rise R S t) = N.form p (fun e => D e) R S t := by
  sorry

/-- Objective of a falling transition from `R` to `S`, where `S ⊆ R`: a rising
one with negated times and delays. -/
theorem excessFall (p : ℚ) {R S : SourceSide N} (sub : S ⊆ R) (t : Fin N.n → ℤ) :
    N.excess D p R S (fall R S t) = N.form p (fun e => -(D e : ℤ)) S R (fun v => -t v) := by
  sorry

/-- Neither end of the transition can be improved by moving a set that avoids
the anchor. -/
structure Tight (N : Net) (p : ℚ) (A B : SourceSide N) (a : Fin N.n) : Prop where
  sub : A ⊆ B
  upper : ∀ U ⊆ B, Disjoint U A → a ∉ U → N.atRate p B ≤ N.atRate p (B \ U)
  lower : ∀ U ⊆ B, Disjoint U A → a ∉ U → N.atRate p A ≤ N.atRate p (A ∪ U)

/-- For a tight pair of ends, an optimal choice of integer times with the
anchor at zero exists and lies in the box. -/
theorem formMinimum {p : ℚ} {d : Fin N.m → ℤ} {A B : SourceSide N} {a : Fin N.n}
    (h : Tight N p A B a) {M : ℕ} (hd : ∀ e, |d e| ≤ M) :
    ∃ u : Fin N.n → ℤ, u a = 0 ∧ (∀ v, |u v| ≤ N.n * ((M : ℤ) + 1)) ∧
      ∀ t, t a = 0 → N.form p d A B u ≤ N.form p d A B t := by
  sorry

/-- The least minimum cut before the change and the greatest one after it are
both minimum at one intermediate rate. If the first is not contained in the
second, that rate is strictly between the two rates and one end of the changed
arc moves. -/
theorem tieSides (N : Net) : ∃ (q : ℚ) (L H : SourceSide N),
    min (N.cap N.changed) N.newCap ≤ q ∧ q ≤ max (N.cap N.changed) N.newCap ∧
    N.opt (N.cap N.changed) L ∧ (∀ S, N.opt (N.cap N.changed) S → L ⊆ S) ∧
    N.opt N.newCap H ∧ (∀ S, N.opt N.newCap S → S ⊆ H) ∧
    N.opt q L ∧ N.opt q H ∧
    (¬ L ⊆ H →
      (N.cap N.changed < q ∧ q < N.newCap ∧ N.src N.changed ∈ L ∧ N.dst N.changed ∉ L ∧
        N.src N.changed ∉ H ∧ N.dst N.changed ∉ H) ∨
      (N.newCap < q ∧ q < N.cap N.changed ∧ N.src N.changed ∈ L ∧ N.src N.changed ∈ H ∧
        N.dst N.changed ∈ L ∧ N.dst N.changed ∉ H)) := by
  sorry

/-- Some optimal integer times of the four transition objectives lie in a fixed
box. They give the least cost of each of the four transitions among all
admissible transitions with the same ends, not only among sorted ones. The
opening stays inside `L` and the closing contains `H`. -/
theorem transitionCosts (b : Balanced N q m lo hi L H) {M : ℕ} (hM : ∀ e, D e ≤ M) :
    ∃ first down up last : Fin N.n → ℤ,
      (∀ v, |first v| ≤ N.n * ((M : ℤ) + 1) ∧ |down v| ≤ N.n * ((M : ℤ) + 1) ∧
        |up v| ≤ N.n * ((M : ℤ) + 1) ∧ |last v| ≤ N.n * ((M : ℤ) + 1)) ∧
      Layers N D q L H first down up last ∧
      IsLeast {c | ∃ Y, N.opening L Y ∧ N.excess D (N.cap N.changed) ∅ L Y = c}
        (N.form (N.cap N.changed) (fun e => D e) ∅ L first) ∧
      IsLeast {c | ∃ X, goes X L (L ∩ H) ∧ (∀ k, N.admissible (X k)) ∧
          N.excess D q L (L ∩ H) X = c}
        (N.form q (fun e => -(D e : ℤ)) (L ∩ H) L fun v => -down v) ∧
      IsLeast {c | ∃ X, goes X (L ∩ H) H ∧ (∀ k, N.admissible (X k)) ∧
          N.excess D q (L ∩ H) H X = c}
        (N.form q (fun e => D e) (L ∩ H) H up) ∧
      IsLeast {c | ∃ Z, N.closing H Z ∧ N.excess D N.newCap H Finset.univ Z = c}
        (N.form N.newCap (fun e => D e) H Finset.univ last) := by
  sorry

/-- For balanced data and optimal layer times, the least excess of the middle
interval over the two static minima, among admissible paths from `L` to `H`, is
the falling cost plus the rising cost. On any prescribed interval an optimal
transition shows one layer only: the rising one when `L ⊆ H` and the falling
one otherwise. -/
theorem middleOptimum (b : Balanced N q m lo hi L H) {first down up last : Fin N.n → ℤ}
    (y : Layers N D q L H first down up last) :
    let c := N.excess D q L (L ∩ H) (fall L (L ∩ H) down) +
      N.excess D q (L ∩ H) H (rise (L ∩ H) H up)
    IsLeast {r | ∃ X, goes X L H ∧ (∀ k, N.admissible (X k)) ∧ N.middle D lo hi X = r} c ∧
      ∀ i j : ℤ, ∃ T, goes T L H ∧ (∀ k, N.admissible (T k)) ∧ N.middle D lo hi T = c ∧
        ∀ k, i ≤ k → k < j → T k = core N D L H down up k := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

/-- The single schedule read off from the two middle layers. -/
def sides (N : Net) (D : Fin N.m → ℕ) (δ : ℚ) (L H : SourceSide N) (down up : Fin N.n → ℤ) :
    Fin N.n → Side := fun v =>
  if L ⊆ H then
    if v ∈ L then .always else if v ∈ H then
      .joins (N.z + pin N D (N.newCap < N.cap N.changed) up v * δ) else .never
  else
    if v ∈ L ∩ H then .always else if v ∈ L then
      .leaves (N.z + pin N D (N.cap N.changed < N.newCap) down v * δ) else .never

variable {q m lo hi : ℚ} {L H : SourceSide N}

/-- Everything the written theorem asserts about the schedule and intercept,
for balanced data, optimal layer times and a grid step `δ > 0` of which every
delay is a multiple. -/
theorem generalSchedule (b : Balanced N q m lo hi L H) {first down up last : Fin N.n → ℤ}
    (y : Layers N D q L H first down up last) {δ : ℚ} (hδ : 0 < δ)
    (dd : ∀ e, N.delay e = D e * δ) :
    let σ := sides N D δ L H down up
    let X := fun v => (σ v).times
    uniformDirection σ ∧ N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧ N.stable X ∧
      N.extension X (δ * N.charges D q L H first down up last) := by
  sorry

end DynamicFlows
end
end

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

/-- General delays: a one-direction schedule agrees on each bounded interval
with optima of all sufficiently padded windows, at a cost affine in both ends. -/
theorem generalOptimum (N : Net) : ∃ (σ : Fin N.n → Side) (c : ℚ),
    uniformDirection σ ∧
    let X := fun v => (σ v).times
    N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧ N.stable X ∧ N.extension X c ∧
      N.padded X := by
  sorry

/-- The stronger written target. -/
theorem surrounding : surroundingClaim := by
  sorry

/-- A minimum cut over time with one capacity change in polynomial time. -/
theorem oneChange : oneChangeMinCut := by
  sorry

end DynamicFlows
end
end
