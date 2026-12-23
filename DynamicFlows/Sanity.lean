/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows.Sanity

/-- The old optimum contains the intermediate vertex. The new one omits it. -/
def chain : Net where
  n := 3
  m := 2
  s := 0
  t := 2
  distinct := of_decide_eq_true rfl
  src := ![0,1]
  dst := ![1,2]
  delay := fun _ => 0
  delayNonneg := fun _ => le_rfl
  cap := ![2,1]
  capNonneg := of_decide_eq_true rfl
  changed := 1
  newCap := 3
  newNonneg := of_decide_eq_true rfl
  changes := of_decide_eq_true rfl
  z := 0

theorem rateBefore : twoPaths.rate twoPaths.changed (-1) = 1 := by
  norm_num [Net.rate,twoPaths]
  change ((1 : ℚ) : ℝ) = 1
  norm_num

theorem rateAtChange : twoPaths.rate twoPaths.changed 0 = 3 := by
  norm_num [Net.rate,twoPaths]

theorem delayMatters : twoPaths.charge pathCut twoPaths.changed 0 ≠ 3 := by
  have hd : twoPaths.delay twoPaths.changed = 1 := rfl
  have ht : pathCut (twoPaths.dst twoPaths.changed) = Ici ((1 : ℚ) : ℝ) := rfl
  norm_num [Net.charge,indicator,hd,ht]

theorem boundaryMatters : ¬ twoPaths.minimum 1 5 pathCut := by
  intro h
  obtain ⟨r,hr,g⟩ := sampleInterval (5-2) (5-1) (by norm_num) _
    (lastGroups 1 5 pathCut h (by norm_num))
  have hk := g hr
  simp [pathCut,pathSides,Side.times] at hk

theorem directionMatters : ¬ uniformDirection ![Side.joins 1, Side.leaves 5] := by
  rintro (h | h)
  · exact h 0 1 rfl
  · exact h 1 5 rfl

theorem witness_originalRate :
    ∃ (N : Net) (_ : SourceSide N), True := by
  exact ⟨twoPaths,{twoPaths.s},trivial⟩

theorem witness_rateDifference :
    ∃ (N : Net) (_ : SourceSide N) (_ : ℚ) (_ : ℚ), True := by
  exact ⟨twoPaths,{twoPaths.s},1,3,trivial⟩

theorem witness_staticExists :
    ∃ (_ : Net) (_ : Bool), True := by
  exact ⟨twoPaths,true,trivial⟩

theorem witness_staticGap :
    ∃ (N : Net) (_ : N.cap N.changed ≤ N.newCap) (l : ℚ) (h : ℚ) (_ : N.staticMin false l) (_ :
      N.staticMin true h), True := by
  exact ⟨twoPaths,by decide,2,3,pathStatic.1,pathStatic.2,trivial⟩

theorem witness_bitSort :
    ∃ (a : Prop) (b : Prop) (c : Prop) (d : Prop) (_ : Decidable a) (_ : Decidable b) (_ :
      Decidable c) (_ : Decidable d) (r : ℚ) (_ : 0 ≤ r), True := by
  exact ⟨True,False,False,True,inferInstance,inferInstance,inferInstance,inferInstance,1,by norm_num,trivial⟩

theorem witness_staticSubmodular :
    ∃ (N : Net) (p : ℚ) (_ : 0 ≤ p) (_ : SourceSide N) (_ : SourceSide N), True := by
  exact ⟨twoPaths,1,by norm_num,{twoPaths.s},{twoPaths.s,twoPaths.t},trivial⟩

theorem witness_admissibleMeet :
    ∃ (N : Net) (S : SourceSide N) (T : SourceSide N) (_ : N.admissible S) (_ : N.admissible T),
      True := by
  obtain ⟨L,H,lo,hi,_⟩ := nestedSides twoPaths
  exact ⟨twoPaths,L,H,lo.1,hi.1,trivial⟩

theorem witness_closedMinima :
    ∃ (N : Net) (p : ℚ) (_ : 0 ≤ p) (S : SourceSide N) (T : SourceSide N) (_ : N.opt p S) (_ :
      N.opt p T), True := by
  obtain ⟨L,H,lo,hi,_⟩ := extremeMinima twoPaths 1 (by norm_num)
  exact ⟨twoPaths,1,by norm_num,L,H,lo,hi,trivial⟩

theorem witness_extremeMinima :
    ∃ (_ : Net) (p : ℚ) (_ : 0 ≤ p), True := by
  exact ⟨twoPaths,1,by norm_num,trivial⟩

theorem witness_incomparableEnds :
    ∃ (N : Net) (_ : N.cap N.changed ≤ N.newCap) (l : ℚ) (h : ℚ) (_ : N.staticMin false l) (_ :
      N.staticMin true h) (L : SourceSide N) (H : SourceSide N) (_ : N.admissible L) (_ :
      N.admissible H) (_ : N.staticCost false L = l) (_ : N.staticCost true H = h) (_ : ∀ (S :
      SourceSide N), N.admissible S → N.staticCost false S = l → L ⊆ S) (_ : ∀ (S : SourceSide
      N), N.admissible S → N.staticCost true S = h → S ⊆ H) (_ : ¬L ⊆ H), True := by
  let L : Finset (Fin 3) := {0,1}
  let H : Finset (Fin 3) := {0}
  have ls : chain.admissible L := by
    change (0 : Fin 3) ∈ L ∧ (2 : Fin 3) ∉ L
    decide
  have hs : chain.admissible H := by
    change (0 : Fin 3) ∈ H ∧ (2 : Fin 3) ∉ H
    decide
  have pair (S : Finset (Fin 3)) (ok : chain.admissible S) : S = L ∨ S = H := by
    have h0 : (0 : Fin 3) ∈ S := ok.1
    have h2 : (2 : Fin 3) ∉ S := ok.2
    by_cases h : (1 : Fin 3) ∈ S
    · left
      ext i
      fin_cases i <;> simp [L,h0,h,h2]
    · right
      ext i
      fin_cases i <;> simp [H,h0,h,h2]
  have formula (S : Finset (Fin 3)) (x : Bool) :
      chain.staticCost x S = ∑ e : Fin 2,
        if (![0,1] e : Fin 3) ∈ S ∧ (![1,2] e : Fin 3) ∉ S then
          (if x = true ∧ e = 1 then 3 else (![2,1] e : ℚ)) else 0 := by
    unfold Net.staticCost
    refine Finset.sum_congr rfl fun e _ => ?_
    apply ite_congr <;> intros <;> rfl
  have costs : chain.staticCost false L = 1 ∧ chain.staticCost false H = 2 ∧
      chain.staticCost true L = 3 ∧ chain.staticCost true H = 2 := by
    simp only [formula]
    norm_num [Fin.sum_univ_two,L,H]
  obtain ⟨l,h,l',h'⟩ := costs
  have lo : chain.staticMin false 1 := by
    refine ⟨⟨L,ls.1,ls.2,l⟩,fun S s t => ?_⟩
    rcases pair S ⟨s,t⟩ with rfl | rfl <;> linarith
  have hi : chain.staticMin true 2 := by
    refine ⟨⟨H,hs.1,hs.2,h'⟩,fun S s t => ?_⟩
    rcases pair S ⟨s,t⟩ with rfl | rfl <;> linarith
  refine ⟨chain,by decide,1,2,lo,hi,L,H,ls,hs,l,h',?_,?_,?_,trivial⟩
  · intro S ok eq
    rcases pair S ok with e | e
    · rw [e]; exact fun _ h => h
    · rw [e,h] at eq
      norm_num at eq
  · intro S ok eq
    rcases pair S ok with e | e
    · rw [e,l'] at eq
      norm_num at eq
    · rw [e]; exact fun _ h => h
  · exact fun sub => (show (1 : Fin 3) ∉ H by decide) (sub (show (1 : Fin 3) ∈ L by decide))

theorem witness_transitionSides :
    ∃ (N : Net) (_ : N.cap N.changed ≤ N.newCap), True := by
  exact ⟨twoPaths,by decide,trivial⟩

theorem witness_windowIntegrable :
    ∃ (N : Net) (_ : ℝ) (_ : ℝ) (X : Cut N) (_ : N.valid X) (_ : Fin N.m), True := by
  exact ⟨twoPaths,-10,10,pathCut,pathSurrounding.2.1,twoPaths.changed,trivial⟩

theorem witness_groupCost :
    ∃ (N : Net) (_ : ℝ) (_ : ℝ) (X : Cut N) (_ : N.valid X) (_ : Fin N.m → ℝ), True := by
  exact ⟨twoPaths,-10,10,pathCut,pathSurrounding.2.1,offsets,trivial⟩

theorem witness_optimalGroups :
    ∃ (N : Net) (A : ℝ) (B : ℝ) (X : Cut N) (Y : Cut N) (_ : N.minimum A B X) (_ : N.valid Y)
      (shift : Fin N.m → ℝ) (_ : ∀ (r : ℝ), N.grouped A B Y shift r ≤ N.grouped A B X shift r),
      True := by
  have m := (pathMinimum (-10) 10).1
  exact ⟨twoPaths,-10,10,_,_,m,m.1,offsets,fun _ => le_rfl,trivial⟩

theorem witness_pathBill :
    ∃ (_ : ℝ) (_ : ℝ) (_ : ℝ) (X : Fin 5 → Set ℝ) (_ : twoPaths.valid X), True := by
  exact ⟨-10,10,0,pathCut,pathSurrounding.2.1,trivial⟩

theorem witness_groupsValid :
    ∃ (U : Set ℝ) (V : Set ℝ) (W : Set ℝ) (_ : MeasurableSet U) (_ : MeasurableSet V) (_ :
      MeasurableSet W), True := by
  exact ⟨Ici 0,Ici 0,∅,measurableSet_Ici,measurableSet_Ici,MeasurableSet.empty,trivial⟩

theorem witness_billComparison :
    ∃ (A : ℝ) (B : ℝ) (X : Fin 5 → Set ℝ) (_ : twoPaths.minimum A B X) (U : Set ℝ) (V : Set ℝ)
      (W : Set ℝ) (_ : MeasurableSet U) (_ : MeasurableSet V) (_ : MeasurableSet W) (_ : ∀ (r :
      ℝ), bill A B r (r ∈ U) (r ∈ V) (r ∈ W) ≤ bill A B r (r + 1 ∈ X 1) (r + 5 ∈ X 2) (r + 1 ∈ X
      3)), True := by
  let X : Fin 5 → Set ℝ := pathPlan (-10) 10
  have m : twoPaths.minimum (-10) 10 X := (pathMinimum _ _).1
  have meas (d : ℝ) (v : Fin 5) : MeasurableSet {r | r+d ∈ X v} :=
    (measurable_id.add_const d) (m.1.1 v)
  exact ⟨-10,10,X,m,_,_,_,meas 1 1,meas 5 2,meas 1 3,fun _ => le_rfl,trivial⟩

theorem witness_completeBill :
    ∃ (A : ℝ) (B : ℝ) (r : ℝ) (_ : A ≤ r) (_ : r < B - 6) (_ : Prop) (_ : Prop) (_ : Prop), True := by
  exact ⟨-10,10,0,by norm_num,by norm_num,True,True,False,trivial⟩

theorem witness_completeGroups :
    ∃ (A : ℝ) (B : ℝ) (X : Fin 5 → Set ℝ) (_ : twoPaths.minimum A B X), True := by
  exact ⟨-10,10,_,(pathMinimum _ _).1,trivial⟩

theorem witness_lastGroups :
    ∃ (A : ℝ) (B : ℝ) (X : Fin 5 → Set ℝ) (_ : twoPaths.minimum A B X) (_ : A ≤ B - 2), True := by
  exact ⟨-10,10,_,(pathMinimum _ _).1,by norm_num,trivial⟩

theorem witness_sampleInterval :
    ∃ (a : ℝ) (b : ℝ) (_ : a < b) (P : ℝ → Prop) (_ : ∀ᵐ (r : ℝ), P r), True := by
  exact ⟨0,1,zero_lt_one,fun r => r ≤ r,Eventually.of_forall (fun _ => le_rfl),trivial⟩

theorem witness_noFreshWindow :
    ∃ (a : ℝ) (b : ℝ) (l : ℝ) (u : ℝ) (A : ℝ) (B : ℝ) (X : Fin 5 → Set ℝ) (_ : Fin 5 → Set ℝ) (_
      : l ≤ min a (-10)) (_ : max b 10 + 6 ≤ u) (_ : A ≤ l) (_ : u ≤ B) (_ : twoPaths.tails X a
      b), True := by
  exact ⟨1,5,-10,16,-12,20,pathCut,pathPlan (-12) 20,by norm_num,by norm_num,
    by norm_num,by norm_num,pathSurrounding.2.2.1,trivial⟩

theorem witness_spliceValid :
    ∃ (N : Net) (Y : Cut N) (W : Cut N) (_ : ℝ) (_ : ℝ) (_ : N.valid Y) (_ : N.valid W), True := by
  exact ⟨twoPaths,pathCut,pathCut,1,5,pathSurrounding.2.1,pathSurrounding.2.1,trivial⟩

theorem witness_chargeCongr :
    ∃ (N : Net) (X : Cut N) (Y : Cut N) (e : Fin N.m) (r : ℝ) (_ : r ∈ X (N.src e) ↔ r ∈ Y
      (N.src e)) (_ : r + ↑(N.delay e) ∈ X (N.dst e) ↔ r + ↑(N.delay e) ∈ Y (N.dst e)), True := by
  exact ⟨twoPaths,pathCut,pathCut,twoPaths.changed,0,Iff.rfl,Iff.rfl,trivial⟩

theorem witness_spliceCharge :
    ∃ (N : Net) (X : Cut N) (Y : Cut N) (W : Cut N) (a : ℝ) (b : ℝ) (M : ℝ) (A : ℝ) (B : ℝ) (_ :
      ∀ (v : Fin N.n), ∀ r ∉ Set.Ico a b, r ∈ Y v ↔ r ∈ X v) (_ : N.agree X W (a - M) (b + M))
      (_ : A ≤ a - M) (_ : b + M ≤ B) (e : Fin N.m) (_ : ↑(N.delay e) ≤ M) (_ : ℝ), True := by
  exact ⟨twoPaths,pathCut,pathCut,pathCut,1,5,4,-10,10,fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,by norm_num,by norm_num,twoPaths.changed,
    by change ((1 : ℚ) : ℝ) ≤ 4; norm_num,0,trivial⟩

theorem witness_extensionStable :
    ∃ (N : Net) (X : Cut N) (c : ℚ) (_ : N.extension X c) (Y : Cut N) (_ : N.valid Y) (_ : ∃ (a
      : ℝ) (b : ℝ), a < b ∧ ∀ (v : Fin N.n), ∀ r ∉ Set.Ico a b, r ∈ Y v ↔ r ∈ X v), True := by
  exact ⟨twoPaths,pathCut,-14,pathExtension,pathCut,pathSurrounding.2.1,
    ⟨1,5,by norm_num,fun _ _ _ => Iff.rfl⟩,trivial⟩

theorem witness_nestedIncrease :
    ∃ (_ : Net) (p : ℚ) (q : ℚ) (_ : 0 ≤ p) (_ : p ≤ q), True := by
  exact ⟨chain,1,3,by norm_num,by norm_num,trivial⟩

theorem witness_nestedSides :
    ∃ (_ : Net), True := by
  exact ⟨chain,trivial⟩

theorem witness_scheduleDirection :
    ∃ (N : Net) (L : SourceSide N) (H : SourceSide N) (_ : L ⊆ H ∨ H ⊆ L), True := by
  obtain ⟨L,H,_,_,sub⟩ := nestedSides chain
  exact ⟨chain,L,H,sub,trivial⟩

theorem witness_instantMem :
    ∃ (N : Net) (_ : SourceSide N) (_ : SourceSide N) (_ : ℝ) (_ : Fin N.n), True := by
  exact ⟨chain,{chain.s},{chain.s},0,chain.s,trivial⟩

theorem witness_instantValid :
    ∃ (N : Net) (L : SourceSide N) (H : SourceSide N) (_ : N.admissible L) (_ : N.admissible H),
      True := by
  obtain ⟨L,H,lo,hi,_⟩ := nestedSides twoPaths
  exact ⟨twoPaths,L,H,lo.1,hi.1,trivial⟩

theorem witness_instantDensity :
    ∃ (N : Net) (_ : ∀ (e : Fin N.m), N.delay e = 0) (_ : ℝ) (_ : ℝ) (_ : ℝ) (_ : Cut N), True := by
  exact ⟨chain,fun _ => rfl,-1,1,0,instant chain {chain.s} {chain.s},trivial⟩

theorem witness_instantMinimum :
    ∃ (N : Net) (_ : ∀ (e : Fin N.m), N.delay e = 0) (L : SourceSide N) (H : SourceSide N) (_ :
      N.opt (N.cap N.changed) L) (_ : N.opt N.newCap H) (_ : ℝ) (_ : ℝ), True := by
  obtain ⟨L,H,lo,hi,_⟩ := nestedSides chain
  exact ⟨chain,fun _ => rfl,L,H,lo,hi,-1,1,trivial⟩

theorem witness_instantCost :
    ∃ (N : Net) (_ : ∀ (e : Fin N.m), N.delay e = 0) (L : SourceSide N) (H : SourceSide N) (_ :
      N.admissible L) (_ : N.admissible H) (A : ℝ) (B : ℝ) (_ : A ≤ ↑N.z) (_ : ↑N.z ≤ B), True := by
  obtain ⟨L,H,lo,hi,_⟩ := nestedSides chain
  exact ⟨chain,fun _ => rfl,L,H,lo.1,hi.1,-1,1,by norm_num [chain],by norm_num [chain],trivial⟩

theorem witness_instantExtension :
    ∃ (N : Net) (_ : ∀ (e : Fin N.m), N.delay e = 0) (L : SourceSide N) (H : SourceSide N) (_ :
      N.opt (N.cap N.changed) L) (_ : N.opt N.newCap H), True := by
  obtain ⟨L,H,lo,hi,_⟩ := nestedSides chain
  exact ⟨chain,fun _ => rfl,L,H,lo,hi,trivial⟩

theorem witness_zeroDelaySolution :
    ∃ (N : Net) (_ : ∀ (e : Fin N.m), N.delay e = 0), True := by
  exact ⟨chain,fun _ => rfl,trivial⟩

theorem witness_bestBill :
    ∃ (_ : ℝ) (_ : ℝ) (_ : ℝ) (_ : Prop) (_ : Prop) (_ : Prop), True := by
  exact ⟨-10,10,0,False,False,True,trivial⟩

theorem witness_planGroups :
    ∃ (_ : ℝ) (_ : ℝ) (_ : ℝ), True := by
  exact ⟨-10,10,0,trivial⟩

theorem witness_pathMinimum :
    ∃ (_ : ℝ) (_ : ℝ), True := by
  exact ⟨-10,10,trivial⟩

theorem witness_pathAffine :
    ∃ (A : ℝ) (B : ℝ) (_ : A ≤ 0) (_ : 6 ≤ B), True := by
  exact ⟨-10,10,by norm_num,by norm_num,trivial⟩

theorem witness_pathAgreement :
    ∃ (a : ℝ) (b : ℝ) (A : ℝ) (B : ℝ) (_ : A ≤ a - 5) (_ : b + 6 ≤ B) (_ : Fin twoPaths.n) (r :
      ℝ) (_ : r ∈ Set.Ico a b), True := by
  exact ⟨1,5,-10,16,by norm_num,by norm_num,twoPaths.s,2,by norm_num,trivial⟩

theorem lowMin : twoPaths.staticMin false 2 := pathStatic.1

theorem lowNotHigh : ¬ twoPaths.staticMin false 3 := by
  rintro h
  obtain ⟨S,hs,ht,c⟩ := lowMin.1
  linarith [h.2 S hs ht]

theorem sourceSide : twoPaths.admissible {twoPaths.s} := by
  simp [Net.admissible,twoPaths.distinct.symm]

theorem noSink : ¬ twoPaths.admissible {twoPaths.t} := fun h => h.2 (by simp)

theorem priced : twoPaths.atRate 1 {twoPaths.s} = 2 := by
  have eq : twoPaths.cap twoPaths.changed = 1 := rfl
  rw [← eq, originalRate]
  have expand (f : Fin twoPaths.m → ℚ) : (∑ e, f e) =
      f (0 : Fin 5) + (f (1 : Fin 5) + (f (2 : Fin 5) + (f (3 : Fin 5) + f (4 : Fin 5)))) := by
    change Fin 5 → ℚ at f
    change (∑ e : Fin 5, f e) = _
    simp [Fin.sum_univ_succ]
  simp only [Net.staticCost,expand]
  decide +kernel

theorem pricedNotFree : twoPaths.atRate 1 {twoPaths.s} ≠ 0 := by rw [priced]; norm_num

theorem oldValue : twoPaths.staticCost false {twoPaths.s} = 2 := by
  rw [← originalRate]
  exact priced

theorem oldValueNonzero : twoPaths.staticCost false {twoPaths.s} ≠ 0 := by
  rw [oldValue]
  norm_num

theorem sourceOpt : twoPaths.opt 1 {twoPaths.s} := by
  refine ⟨sourceSide,fun T h => ?_⟩
  rw [priced,← show twoPaths.cap twoPaths.changed = 1 from rfl,originalRate]
  exact lowMin.2 T h.1 h.2

theorem noEmptyOpt : ¬ twoPaths.opt 1 ∅ := fun h => (Finset.notMem_empty _) h.1.1

theorem validExample : twoPaths.valid pathCut := pathSurrounding.2.1

theorem invalidExample : ¬ twoPaths.valid (fun _ => ∅) := by
  intro h
  have e : (∅ : Set ℝ) = univ := h.2.1
  exact Set.empty_ne_univ e

theorem positiveCharge : twoPaths.charge pathCut twoPaths.changed (-1) = 1 := by
  have hd : twoPaths.delay twoPaths.changed = 1 := rfl
  have ht : pathCut (twoPaths.dst twoPaths.changed) = Ici ((1 : ℚ) : ℝ) := rfl
  have hs : pathCut (twoPaths.src twoPaths.changed) = univ := rfl
  norm_num [Net.charge,indicator,hd,ht,hs,rateBefore]

theorem changeNotLate : twoPaths.rate twoPaths.changed 0 ≠ 1 := by
  rw [rateAtChange]; norm_num

theorem fits : twoPaths.window (-1) 1 pathCut twoPaths.changed (-1) = 1 := by
  rw [Net.window,indicator_of_mem,positiveCharge]
  norm_num [show twoPaths.delay twoPaths.changed = 1 from rfl]

theorem arrivalAtEnd : twoPaths.window (-1) 0 pathCut twoPaths.changed (-1) ≠ 1 := by
  rw [Net.window,indicator_of_notMem]
  · norm_num
  · norm_num [show twoPaths.delay twoPaths.changed = 1 from rfl]

theorem compete : twoPaths.minimum (-10) 10 (pathPlan (-10) 10) := (pathMinimum _ _).1

theorem planCost : twoPaths.cost (-10) 10 (pathPlan (-10) 10) = 36 := by
  rw [pathAffine _ _ (by norm_num) (by norm_num)]; norm_num

theorem planDiscount : twoPaths.cost (-10) 10 (pathPlan (-10) 10) ≠ 50 := by
  rw [planCost]; norm_num

theorem priceTriple : bill (-10) 10 0 True True False = 3 := by norm_num [bill]

theorem wrongTriple : bill (-10) 10 0 False False False ≠ 3 := by norm_num [bill]

theorem groupValue : twoPaths.grouped (-10) 10 (pathPlan (-10) 10) offsets 0 = 3 := by
  rw [planGroups]; norm_num [pathValue]

theorem notEarly : twoPaths.grouped (-10) 10 (pathPlan (-10) 10) offsets 0 ≠ 2 := by
  rw [groupValue]; norm_num

theorem thirdOffset : offsets (2 : Fin 5) = 5 := rfl

theorem notSecond : offsets (2 : Fin 5) ≠ 1 := by rw [thirdOffset]; norm_num

theorem groupsShift : (1 : ℝ) ∈ fromGroups (Ici 0) ∅ ∅ (1 : Fin 5) := by
  change (0 : ℝ) ≤ 1 - 1
  norm_num

theorem groupsBefore : (0 : ℝ) ∉ fromGroups (Ici 0) ∅ ∅ (1 : Fin 5) := by
  change ¬ (0 : ℝ) ≤ 0 - 1
  norm_num

theorem cheapBefore : pathValue (-10) 10 (-1) = 2 := by norm_num [pathValue]

theorem noFullPath : pathValue (-10) 10 9 ≠ 2 := by norm_num [pathValue]

theorem planW : (9 : ℝ) ∈ pathPlan (-10) 10 (3 : Fin 5) := by
  change (-10 : ℝ) ≤ 9-1 ∧ 10-2 ≤ (9 : ℝ)-1
  norm_num

theorem wholeW : (9 : ℝ) ∉ pathCut (3 : Fin 5) := by simp [pathCut,pathSides,Side.times]

theorem center : twoPaths.agree pathCut (pathPlan (-10) 10) 0 4 :=
  pathAgreement _ _ _ _ (by norm_num) (by norm_num)

theorem outer : ¬ twoPaths.agree pathCut (pathPlan (-10) 10) 9 10 :=
  fun h => wholeW ((h (3 : Fin 5) 9 (by norm_num)).mpr planW)

theorem tailTest : twoPaths.tails pathCut 1 5 := pathSurrounding.2.2.1

theorem tailTooShort : ¬ twoPaths.tails pathCut 1 4 := by
  intro h
  have e := (h (2 : Fin 5)).2 4 le_rfl 5 (by norm_num)
  norm_num [pathCut,pathSides,Side.times] at e

theorem spliceIn : (9 : ℝ) ∈ splice twoPaths (pathPlan (-10) 10) pathCut 9 10 (3 : Fin 5) :=
  Or.inl ⟨planW, by norm_num⟩

theorem spliceOut : (9 : ℝ) ∉ splice twoPaths (pathPlan (-10) 10) pathCut 8 9 (3 : Fin 5) :=
  fun h => h.elim (fun x => lt_irrefl _ x.2.2) (fun x => wholeW x.1)

theorem freshPossible : ∃ X, Net.fresh chain X := by
  obtain ⟨_,_,_,⟨a,b,lt,t⟩,_,_,m⟩ := zeroDelaySolution chain (fun _ => rfl)
  refine ⟨_,a,b,lt.le,t,m a b,fun l r _ _ => ⟨l-1,r,by linarith,le_rfl,
    .inl (by linarith),_,m _ _,fun _ _ _ => Iff.rfl⟩⟩

theorem freshFails : ¬ twoPaths.fresh pathCut := fun h => freshImpossible ⟨_,h⟩

theorem stableExample : twoPaths.stable pathCut := pathSurrounding.2.2.2.1

theorem padded : twoPaths.extension pathCut (-14) := pathExtension

theorem wrongIntercept : ¬ twoPaths.extension pathCut 0 := by
  rintro ⟨l,h,lo,hi,pad⟩
  obtain ⟨S,s,t,c⟩ := lo.1
  obtain ⟨T,u,v,d⟩ := hi.1
  obtain ⟨R,hr,_,_,ext⟩ := pad 0 1 zero_lt_one
  obtain ⟨Y,y,_,cost⟩ := ext (-R) (R+6) le_rfl (by linarith)
  have le := y.2 _ (pathMinimum (-R) (R+6)).1.1
  rw [cost,pathAffine _ _ (by linarith) (by linarith)] at le
  have ll : (2 : ℝ) ≤ l := by exact_mod_cast (pathStatic.1.2 S s t).trans c.le
  have hh : (3 : ℝ) ≤ h := by exact_mod_cast (pathStatic.2.2 T u v).trans d.le
  rw [show twoPaths.z = 0 from rfl,Rat.cast_zero] at le
  linarith [mul_le_mul_of_nonneg_left ll hr.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ R+6 by linarith)]

theorem switches : pathSides 1 = .joins 1 := rfl

theorem noFall : pathSides 1 ≠ .leaves 1 := by rw [switches]; simp

theorem switchDirection : uniformDirection pathSides := pathSurrounding.1

theorem joinsNow : (1 : ℝ) ∈ (Side.joins 1).times := by norm_num [Side.times]

theorem leavesNow : (1 : ℝ) ∉ (Side.leaves 1).times := by norm_num [Side.times]

theorem scheduled : schedule chain ∅ {chain.s} chain.s = .joins chain.z := by simp [schedule]

theorem notFixed : schedule chain ∅ {chain.s} chain.s ≠ .always := by rw [scheduled]; simp

theorem after : (0 : ℝ) ∈ instant chain ∅ {chain.s} chain.s := by
  simp [instantMem,show chain.z = 0 from rfl]

theorem before : (-1 : ℝ) ∉ instant chain ∅ {chain.s} chain.s := by
  norm_num [instantMem,show chain.z = 0 from rfl]

theorem sliceIncludes : twoPaths.s ∈ slice twoPaths pathCut 0 := by
  simp [slice,validExample.2.1]

theorem sliceExcludes : twoPaths.t ∉ slice twoPaths pathCut 0 := by
  simp [slice,validExample.2.2]

/-- On the zero-delay chain, keeping the middle vertex out forever
costs one more per unit time before zero than admitting it. -/
theorem unstable : ¬ Net.stable chain ![univ,∅,∅] := by
  let X : Fin 3 → Set ℝ := ![univ,∅,∅]
  let Y : Fin 3 → Set ℝ := ![univ,Ico (-1) 0,∅]
  have vy : chain.valid Y := by
    refine ⟨?_,rfl,rfl⟩
    intro v
    change Fin 3 at v
    fin_cases v <;> simp [Y,measurableSet_Ico]
  have edit : ∀ v : Fin 3, ∀ r ∉ Ico (-1 : ℝ) 0, (r ∈ Y v ↔ r ∈ X v) := by
    intro v r h
    fin_cases v <;> simp [X,Y,h]
  have eq : (fun r => ∑ e, (chain.charge Y e r - chain.charge X e r)) =
      (Ico (-1 : ℝ) 0).indicator (fun _ => (-1 : ℝ)) := by
    funext r
    change (∑ e : Fin 2, (chain.charge Y e r - chain.charge X e r)) = _
    rw [Fin.sum_univ_two]
    by_cases h : r ∈ Ico (-1 : ℝ) 0
    · have l := h.1
      have u := h.2
      unfold Net.charge Net.rate chain; dsimp only; norm_num [indicator,X,Y,l,u,not_le.mpr u]
    · have same (e : Fin chain.m) : chain.charge Y e r = chain.charge X e r := by
        apply chargeCongr _ _ _ _ _ (edit _ r h)
        rw [show chain.delay e = 0 from rfl,Rat.cast_zero,add_zero]
        exact edit _ r h
      erw [same (0 : Fin 2),same (1 : Fin 2),indicator_of_notMem h]
      simp
  intro stable
  have bad := (stable Y vy ⟨-1,0,by norm_num,edit⟩).2
  change 0 ≤ ∫ r, ∑ e, (chain.charge Y e r - chain.charge X e r) at bad
  rw [eq,integral_indicator_const _ measurableSet_Ico] at bad
  norm_num [Measure.real,Real.volume_Ico] at bad

theorem lastExcludes : (0 : ℝ) ∉ pathPlan (-10) 10 (3 : Fin 5) := by
  change ¬ ((-10 : ℝ) ≤ 0-1 ∧ 10-2 ≤ (0 : ℝ)-1)
  norm_num

theorem witness_extensionPadded :
    ∃ (N : Net) (X : Cut N) (c : ℚ) (_ : N.extension X c) (_ _ : ℝ), True := by
  exact ⟨twoPaths,pathCut,-14,pathExtension,1,5,trivial⟩

theorem witness_paddedStable :
    ∃ (N : Net) (X : Cut N) (_ : N.padded X) (Y : Cut N) (_ : N.valid Y)
      (_ : ∃ a b : ℝ, a < b ∧ ∀ v, ∀ r ∉ Ico a b, (r ∈ Y v ↔ r ∈ X v)), True := by
  exact ⟨twoPaths,pathCut,extensionPadded _ _ _ pathExtension,pathCut,pathSurrounding.2.1,
    ⟨1,5,by norm_num,fun _ _ _ => Iff.rfl⟩,trivial⟩

theorem scheduleBits : encSchedule [] = natCode 0 := by simp [encSchedule]
theorem sideBits : encSchedule [.always] ≠ encSchedule [.never] := by
  simp [encSchedule,sideCode]

theorem natBits : natCode 2 = [true,true,false,false,true] := by
  have h : Nat.bits 2 = [false,true] := by simpa using Nat.bit0_bits 1 one_ne_zero
  simp [natCode,h]
private theorem natOne : natCode 1 = [true,false,true] := by simp [natCode]
private theorem natZero : natCode 0 = [false] := by simp [natCode]
private theorem natThree : natCode 3 = [true,true,false,true,true] := by
  have h : Nat.bits 3 = [true,true] := by simpa using Nat.bit1_bits 1
  simp [natCode,h]
theorem natDistinct : natCode 1 ≠ natCode 2 := by simp [natOne,natBits]

theorem ratBits : ratCode (-1/2) = [true,true,false,true,true,true,false,false,true] := by
  have hn : (-1/2 : ℚ).num = -1 := by norm_num
  have hd : (-1/2 : ℚ).den = 2 := by norm_num
  simp [ratCode,hn,hd,natOne,natBits]
theorem ratDistinct : ratCode 1 ≠ ratCode (-1) := by simp [ratCode]

theorem joinBits : sideCode (.joins (-1/2)) =
    [true,false,true,true,false,true,true,true,false,false,true] := by
  simp [sideCode,ratBits]
theorem sideDistinct (r : ℚ) : sideCode (.joins r) ≠ sideCode (.leaves r) := by
  simp [sideCode]

theorem outBits : encOut ([.always],-1/2) =
    [true,false,true,true,true,true,true,false,true,true,true,false,
      false,true] := by
  simp [encOut,encSchedule,sideCode,ratBits,natOne]
theorem outDistinct : encOut ([],1) ≠ encOut ([],-1) := by
  simp [encOut,encSchedule,ratCode]

theorem agreementExample : twoPaths.padded pathCut := extensionPadded _ _ _ pathExtension
theorem agreementObstruction : ¬ Net.padded chain (fun _ => ∅) := by
  intro hp
  obtain ⟨R,h⟩ := hp 0 1
  obtain ⟨Y,hy,eq⟩ := h (-R) R le_rfl le_rfl
  have bad := (eq chain.s 0 (by norm_num)).mpr (by rw [hy.1.2.1]; trivial)
  exact bad

/-! ### Integer-time transitions and general delays -/

/-- One arc from s to t with delay one. Its rate rises from one to three. -/
def gate : Net where
  n := 2
  m := 1
  s := 0
  t := 1
  distinct := of_decide_eq_true rfl
  src := ![0]
  dst := ![1]
  delay := ![1]
  delayNonneg := of_decide_eq_true rfl
  cap := ![1]
  capNonneg := of_decide_eq_true rfl
  changed := 0
  newCap := 3
  newNonneg := of_decide_eq_true rfl
  changes := of_decide_eq_true rfl
  z := 0

/-- Integer delay of the single arc. -/
def lag : Fin gate.m → ℕ := fun _ => 1

/-- The only source side of the single arc. -/
def left : SourceSide gate := {gate.s}

/-- The first arc drops from three to one and its successor keeps rate two. -/
def drop : Net where
  n := 3
  m := 2
  s := 0
  t := 2
  distinct := of_decide_eq_true rfl
  src := ![0,1]
  dst := ![1,2]
  delay := ![1/2,1/3]
  delayNonneg := fun e => by fin_cases e <;> norm_num
  cap := ![3,2]
  capNonneg := of_decide_eq_true rfl
  changed := 0
  newCap := 1
  newNonneg := of_decide_eq_true rfl
  changes := of_decide_eq_true rfl
  z := 1/5

/-- The full binary input of the one-arc network, bit by bit. -/
theorem netBits : encNet gate =
    [true,true,false,false,true,false,false,true,false,true,false,true,
      false,true,false,false,true,true,false,true,true,true,false,true,
      false,false,true,false,true,false,true,false,true,false,true,false,
      true,true,false,true,false,true,false,true,true,false,true] := by
  have arcs : (List.ofFn fun e : Fin gate.m =>
      natCode (gate.src e).val ++ natCode (gate.dst e).val ++
      ratCode (gate.delay e) ++ ratCode (gate.cap e)) =
      [natCode 0 ++ natCode 1 ++ ratCode 1 ++ ratCode 1] := by
    exact (List.ofFn_succ (n := 0)).trans (congrArg₂ List.cons rfl List.ofFn_zero)
  unfold encNet
  rw [arcs]
  change natCode 2 ++ List.replicate 2 false ++ natCode 1 ++ natCode 0 ++ natCode 1 ++
    natCode 0 ++ ratCode 3 ++ ratCode 0 ++ _ = _
  simp [ratCode,natZero,natOne,natBits,natThree,List.replicate]

private theorem netHead (N : Net) : ∃ rest, encNet N = natCode N.n ++ rest := by
  simp only [encNet, List.append_assoc]
  exact ⟨_, rfl⟩

theorem netDistinct : encNet gate ≠ encNet drop := by
  intro h
  obtain ⟨x, hx⟩ := netHead gate
  obtain ⟨y, hy⟩ := netHead drop
  rw [hx, hy] at h
  change natCode 2 ++ x = natCode 3 ++ y at h
  simp [natBits,natThree] at h

private theorem leftHas : gate.s ∈ left := Finset.mem_singleton_self _

private theorem leftLacks : gate.t ∉ left := fun h => gate.distinct (Finset.mem_singleton.mp h).symm

private theorem oneArc (f : Fin gate.m → ℚ) : ∑ e, f e = f gate.changed := by
  change Fin 1 → ℚ at f
  exact Fin.sum_univ_one f

private theorem gateSrc (e : Fin gate.m) : gate.src e = gate.s := by
  change Fin 1 at e; fin_cases e; rfl

private theorem gateDst (e : Fin gate.m) : gate.dst e = gate.t := by
  change Fin 1 at e; fin_cases e; rfl

private theorem gateArc (e : Fin gate.m) : e = gate.changed := by
  change Fin 1 at e; fin_cases e; rfl

theorem weightChanged : Net.weight gate 5 gate.changed = 5 := by simp [Net.weight]

theorem weightOther : Net.weight twoPaths 5 (1 : Fin 5) ≠ 5 := by
  have h : (1 : Fin 5) ≠ twoPaths.changed := by change (1 : Fin 5) ≠ 0; decide
  have c : twoPaths.cap (1 : Fin 5) = 4 := rfl
  rw [show twoPaths.weight 5 (1 : Fin 5) = 4 from (ite_eq_right h).trans c]; norm_num

theorem cutLeft : Net.cut gate left := ⟨by rw [gateSrc]; exact leftHas, by rw [gateDst]; exact leftLacks⟩

theorem noCut : ¬ Net.cut gate Finset.univ := fun h => h.2 (Finset.mem_univ _)

theorem fitsCheap : DynamicFlows.fits 2 1 True := ⟨fun _ => trivial, fun h => by norm_num at h⟩

theorem notFits : ¬ DynamicFlows.fits 2 3 True := fun h => h.2 (by norm_num) trivial

theorem crossesLeft : Net.crosses gate lag (fun _ => left) 0 := cutLeft

theorem noCross : ¬ Net.crosses gate lag (fun _ => Finset.univ) 0 := noCut

theorem fluxLeft (p : ℚ) (k : ℤ) : Net.flux gate lag p (fun _ => left) k = p := by
  rw [Net.flux, oneArc, ite_eq_left (by exact cutLeft)]; simp [Net.weight]

theorem fluxNone : Net.flux gate lag 5 (fun _ => Finset.univ) 0 ≠ 5 := by simp [Net.flux]

theorem goesLeft : goes (fun _ => left) left left := ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl⟩

theorem notGoes : ¬ goes (fun _ => left) ∅ left := by
  rintro ⟨a, _, h, _⟩
  exact (Finset.singleton_ne_empty gate.s) (h (a - 1) (by omega))

theorem rateLeft (p : ℚ) : Net.atRate gate p left = p := by
  rw [Net.atRate, oneArc, ite_eq_left (by exact cutLeft), ite_eq_left rfl]

theorem rateEmpty (p : ℚ) : Net.atRate gate p ∅ = 0 := by simp [Net.atRate]

theorem baseBefore : Net.base gate 5 ∅ left (-1) = 0 := by norm_num [Net.base, rateEmpty]

theorem baseAfter : Net.base gate 5 ∅ left 0 ≠ 0 := by norm_num [Net.base, rateLeft]

theorem riseIn : gate.s ∈ rise ∅ left (fun _ => 0) 0 := by simp [rise, leftHas]

theorem riseLate : gate.s ∉ rise ∅ left (fun _ => 0) (-1) := by simp [rise]

theorem fallIn : gate.s ∈ fall left ∅ (fun _ => 0) (-1) := by simp [fall, leftHas]

theorem fallOut : gate.s ∉ fall left ∅ (fun _ => 0) 0 := by simp [fall]

theorem epochBefore : Net.epoch gate (-1) = 1 := by
  rw [Net.epoch, ite_eq_left (by norm_num)]; rfl

theorem epochAfter : Net.epoch gate 0 ≠ 1 := by
  rw [Net.epoch, ite_eq_right (by norm_num)]
  change (3 : ℚ) ≠ 1
  norm_num

theorem stepBefore : step 1 3 (-1) = 1 := by norm_num [step]

theorem stepAfter : step 1 3 0 ≠ 1 := by norm_num [step]

theorem actualAfter : Net.actual gate lag (fun _ => left) 0 = 3 := by
  rw [Net.actual, fluxLeft, Net.epoch, ite_eq_right (by norm_num)]; rfl

theorem actualBefore : Net.actual gate lag (fun _ => left) (-1) ≠ 3 := by
  rw [Net.actual, fluxLeft, epochBefore]; norm_num

theorem middleStatic : Net.middle gate lag 1 3 (fun _ => left) = 0 := by
  have h (k : ℤ) : gate.actual lag (fun _ => left) k - step 1 3 k = 0 := by
    rw [Net.actual, fluxLeft, Net.epoch, step]
    by_cases hk : k < 0
    · rw [ite_eq_left hk, ite_eq_left hk]; exact sub_self (1 : ℚ)
    · rw [ite_eq_right hk, ite_eq_right hk]; exact sub_self (3 : ℚ)
  simp [Net.middle, h]

/-- A side that is empty for one unit after the change saves three. -/
theorem middleGap : Net.middle gate lag 1 3 (fun k => if k = 0 then ∅ else left) ≠ 0 := by
  have h (k : ℤ) (hk : k ≠ 0) :
      gate.actual lag (fun k => if k = 0 then ∅ else left) k - step 1 3 k =
        if k = -1 then (0 : ℚ) else 0 := by
    have lack : gate.t ∉ (if k + 1 = 0 then (∅ : SourceSide gate) else left) := by
      split_ifs
      · exact Finset.notMem_empty _
      · exact leftLacks
    have c : gate.src gate.changed ∈ (if k = 0 then (∅ : SourceSide gate) else left) ∧
        gate.dst gate.changed ∉
          (if k + ((lag gate.changed : ℕ) : ℤ) = 0 then (∅ : SourceSide gate) else left) := by
      rw [ite_eq_right hk, gateSrc, gateDst]
      exact ⟨leftHas, lack⟩
    rw [ite_self, Net.actual, Net.flux, oneArc, ite_eq_left (by exact c), Net.weight,
      ite_eq_left rfl, Net.epoch, step]
    by_cases s : k < 0
    · rw [ite_eq_left s, ite_eq_left s]; exact sub_self (1 : ℚ)
    · rw [ite_eq_right s, ite_eq_right s]; exact sub_self (3 : ℚ)
  rw [Net.middle, tsum_eq_single 0 (fun k hk => by rw [h k hk, ite_self])]
  simp [Net.actual, Net.flux, step]

theorem opensNow : Net.opening gate left (rise ∅ left fun _ => 0) := by
  refine ⟨⟨0, 0, fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · ext v; simp [rise, hk]
  · ext v; simp [rise, hk]
  · ext v; simp [rise, hk]
  · simp [rise, hk, leftHas]
  · intro v; simp +contextual [rise]

theorem notOpening : ¬ Net.opening gate left (fun _ => left) := fun h =>
  Finset.singleton_ne_empty gate.s (h.2.1 (-1) (by norm_num))

theorem closesNow : Net.closing gate left (rise left Finset.univ fun _ => 0) := by
  refine ⟨⟨0, 0, fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · ext v; simp [rise, hk]
  · ext v; simp [rise, hk]
  · intro v; simp +contextual [rise]
  · simp [rise, hk, leftLacks]
  · ext v; simp [rise, hk]

theorem notClosing : ¬ Net.closing gate left (fun _ => left) := fun h =>
  leftLacks (by
    have e : left = Finset.univ := h.2.2 0 le_rfl
    rw [e]; exact Finset.mem_univ _)

theorem pinTail : pin gate lag True (fun _ => 4) gate.s = 0 := by simp [pin]

theorem pinHead : pin gate lag False (fun _ => 4) gate.s ≠ 0 := by simp [pin, lag]

theorem coreHas : gate.s ∈ core gate lag left left (fun _ => 0) (fun _ => 0) 0 := by
  simp [core, rise, leftHas]

theorem coreLacks : gate.t ∉ core gate lag left left (fun _ => 0) (fun _ => 0) 0 := by
  simp [core, rise, leftLacks]

theorem startsZero : Net.starts gate left (fun _ => 0) := ⟨rfl, fun _ _ => le_rfl⟩

theorem startsLate : ¬ Net.starts gate left (fun _ => 1) := fun h => one_ne_zero h.1

theorem stopsZero : Net.stops gate left (fun _ => 0) := ⟨rfl, fun _ _ => le_rfl⟩

theorem stopsLate : ¬ Net.stops gate left (fun _ => 1) := fun h => one_ne_zero h.1

theorem layersReal : ∃ (q m lo hi : ℚ) (L H : SourceSide twoPaths)
    (first down up last : Fin twoPaths.n → ℤ), Balanced twoPaths q m lo hi L H ∧
      Layers twoPaths ![1,4,1,1,1] q L H first down up last := by
  obtain ⟨q, m, lo, hi, L, H, b⟩ := balancedExists twoPaths
  obtain ⟨first, down, up, last, y⟩ := layersExist (N := twoPaths) ![1,4,1,1,1] b
  exact ⟨q, m, lo, hi, L, H, first, down, up, last, b, y⟩

theorem layersLate (q : ℚ) (down up last : Fin gate.n → ℤ) :
    ¬ Layers gate lag q left left (fun _ => 1) down up last := fun h => startsLate h.starts

theorem notBalanced (m lo hi : ℚ) (L H : SourceSide gate) : ¬ Balanced gate (-1) m lo hi L H :=
  fun h => by linarith [h.nonneg]

theorem arcEnters : arcForm (∅ : Finset (Fin 2)) {0} 0 1 1 (fun _ => 3) = -3 := by
  simp [arcForm]

theorem arcInside : arcForm (∅ : Finset (Fin 2)) {0,1} 0 1 1 (fun _ => 3) ≠ -3 := by
  simp [arcForm]

theorem formEnters : Net.form gate 5 (fun e => lag e) ∅ left (fun _ => 3) = -15 := by
  rw [Net.form, oneArc, arcForm, gateSrc, gateDst]
  simp [Net.weight, leftHas, leftLacks]
  norm_num

theorem formNow : Net.form gate 5 (fun e => lag e) ∅ left (fun _ => 0) ≠ -15 := by
  rw [Net.form, oneArc, arcForm, gateSrc, gateDst]
  simp [Net.weight, leftHas, leftLacks]

/-- Opening three time units late at rate five lowers the cost by fifteen. -/
theorem excessLate : Net.excess gate lag 5 ∅ left (rise ∅ left fun _ => 3) = -15 := by
  rw [excessRise 5 (Finset.empty_subset _), formEnters]

theorem excessNow : Net.excess gate lag 5 ∅ left (rise ∅ left fun _ => 0) ≠ -15 := by
  rw [excessRise 5 (Finset.empty_subset _)]; exact formNow

theorem tightLeft : Tight gate 5 ∅ left gate.s := by
  have void (U : SourceSide gate) (u : U ⊆ left) (a : gate.s ∉ U) : U = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv => a ?_
    rw [← Finset.mem_singleton.mp (u hv)]; exact hv
  refine ⟨Finset.empty_subset _, fun U u _ a => ?_, fun U u _ a => ?_⟩
  · rw [void U u a, Finset.sdiff_empty]
  · rw [void U u a, Finset.union_empty]

theorem notTight : ¬ Tight gate 5 left ∅ gate.s := fun h =>
  Finset.notMem_empty _ (h.sub leftHas)

/-- The closing arc loses the last unit of departures at the final rate. -/
theorem chargesNow : Net.charges gate lag 2 left left (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) = -3 := by
  have c : gate.newCap = 3 := rfl
  rw [Net.charges, excessRise _ (Finset.empty_subset _), excessFall _ Finset.inter_subset_left,
    excessRise _ Finset.inter_subset_right, excessRise _ (Finset.subset_univ _)]
  simp only [Net.form, oneArc, arcForm, gateSrc, gateDst, Finset.inter_self]
  simp [Net.weight, leftHas, leftLacks, lag, c]

theorem chargesNotFree : Net.charges gate lag 2 left left (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) ≠ 0 := by rw [chargesNow]; norm_num

theorem sidesStay : sides gate lag 1 left left (fun _ => 0) (fun _ => 0) gate.s = .always := by
  simp [sides, leftHas]

theorem sidesOut : sides gate lag 1 left left (fun _ => 0) (fun _ => 0) gate.t ≠ .always := by
  simp [sides, leftLacks]

/-- With a falling rate the least old minimum cut need not lie in the greatest
new one: the middle vertex leaves the source side. -/
theorem dropLeaves : ∃ (q : ℚ) (L H : SourceSide drop), drop.newCap < q ∧
    q < drop.cap drop.changed ∧ drop.opt (drop.cap drop.changed) L ∧ drop.opt drop.newCap H ∧
      drop.opt q L ∧ drop.opt q H ∧ ¬ L ⊆ H := by
  let A : Finset (Fin 3) := {0,1}
  let B : Finset (Fin 3) := {0}
  have as : drop.admissible A := by
    change (0 : Fin 3) ∈ A ∧ (2 : Fin 3) ∉ A
    decide
  have bs : drop.admissible B := by
    change (0 : Fin 3) ∈ B ∧ (2 : Fin 3) ∉ B
    decide
  have pair (S : Finset (Fin 3)) (ok : drop.admissible S) : S = A ∨ S = B := by
    have h0 : (0 : Fin 3) ∈ S := ok.1
    have h2 : (2 : Fin 3) ∉ S := ok.2
    by_cases h : (1 : Fin 3) ∈ S
    · left
      ext i
      fin_cases i <;> simp [A,h0,h,h2]
    · right
      ext i
      fin_cases i <;> simp [B,h0,h,h2]
  have formula (S : Finset (Fin 3)) (p : ℚ) :
      drop.atRate p S = ∑ e : Fin 2,
        if (![0,1] e : Fin 3) ∈ S ∧ (![1,2] e : Fin 3) ∉ S then
          (if e = 0 then p else (![3,2] e : ℚ)) else 0 := by
    unfold Net.atRate
    refine Finset.sum_congr rfl fun e _ => ?_
    apply ite_congr <;> intros <;> rfl
  have ca (p : ℚ) : drop.atRate p A = 2 := by
    rw [formula]; norm_num [Fin.sum_univ_two,A]
  have cb (p : ℚ) : drop.atRate p B = p := by
    rw [formula]; norm_num [Fin.sum_univ_two,B]
  have old : drop.cap drop.changed = 3 := rfl
  have new : drop.newCap = 1 := rfl
  obtain ⟨q, L, H, _, _, oL, _, oH, _, qL, qH, far⟩ := tieSides drop
  have eL : L = A := (pair L oL.1).resolve_right fun e => by
    have := oL.2 A as
    rw [e, ca] at this
    erw [cb] at this
    rw [old] at this
    norm_num at this
  have eH : H = B := (pair H oH.1).resolve_left fun e => by
    have := oH.2 B bs
    rw [e, cb] at this
    erw [ca] at this
    rw [new] at this
    norm_num at this
  have apart : ¬ L ⊆ H := by
    rw [eL, eH]
    exact fun sub => (show (1 : Fin 3) ∉ B by decide) (sub (show (1 : Fin 3) ∈ A by decide))
  rcases far apart with ⟨a, b, _⟩ | ⟨a, b, _⟩
  · rw [old] at a; rw [new] at b; linarith
  · exact ⟨q, L, H, a, b, oL, oH, qL, qH, apart⟩

/-- A falling rate and fractional delays still give the exact affine cost. -/
theorem dropAnswer : ∃ (σ : Fin drop.n → Side) (c : ℚ), uniformDirection σ ∧
    drop.extension (fun v => (σ v).times) c ∧ drop.padded (fun v => (σ v).times) := by
  obtain ⟨σ, c, u, _, _, _, e, p⟩ := generalOptimum drop
  exact ⟨σ, c, u, e, p⟩

theorem witness_balance :
    ∃ (N : Net) (lo hi : ℚ)
      (_ : ∃ S, N.opt (N.cap N.changed) S ∧ N.atRate (N.cap N.changed) S = lo)
      (_ : ∃ S, N.opt N.newCap S ∧ N.atRate N.newCap S = hi), True := by
  obtain ⟨_, _, lo, hi, L, H, b⟩ := balancedExists twoPaths
  exact ⟨twoPaths, lo, hi, ⟨L, b.optL, b.valL⟩, ⟨H, b.optH, b.valH⟩, trivial⟩

theorem witness_balancedExists : ∃ (_ : Net), True := ⟨twoPaths, trivial⟩

theorem witness_tieSides : ∃ (_ : Net), True := ⟨drop, trivial⟩

theorem witness_riseSort :
    ∃ (N : Net) (_ : Fin N.m → ℕ) (p : ℚ) (_ : 0 ≤ p) (X : Path N) (R S : SourceSide N)
      (_ : goes X R S) (_ : ∀ k, R ⊆ X k) (_ : ∀ k, X k ⊆ S), True := by
  exact ⟨gate, lag, 5, by norm_num, _, ∅, left, opensNow.1, fun _ => Finset.empty_subset _,
    fun k v => by simp +contextual [rise], trivial⟩

theorem witness_fallSort :
    ∃ (N : Net) (_ : Fin N.m → ℕ) (p : ℚ) (_ : 0 ≤ p) (X : Path N) (R S : SourceSide N)
      (_ : goes X R S) (_ : ∀ k, S ⊆ X k) (_ : ∀ k, X k ⊆ R), True := by
  refine ⟨gate, lag, 5, by norm_num, fall left ∅ (fun _ => 0), left, ∅,
    ⟨0, 0, fun k hk => ?_, fun k hk => ?_⟩, fun _ => Finset.empty_subset _,
    fun k v => by simp +contextual [fall], trivial⟩
  · ext v; simp [fall, hk]
  · ext v; simp [fall, not_lt.mpr hk]

theorem witness_excessRise :
    ∃ (N : Net) (_ : Fin N.m → ℕ) (_ : ℚ) (R S : SourceSide N) (_ : R ⊆ S)
      (_ : Fin N.n → ℤ), True := by
  exact ⟨gate, lag, 5, ∅, left, Finset.empty_subset _, fun _ => 3, trivial⟩

theorem witness_excessFall :
    ∃ (N : Net) (_ : Fin N.m → ℕ) (_ : ℚ) (R S : SourceSide N) (_ : S ⊆ R)
      (_ : Fin N.n → ℤ), True := by
  exact ⟨gate, lag, 5, left, ∅, Finset.empty_subset _, fun _ => 3, trivial⟩

theorem witness_formMinimum :
    ∃ (N : Net) (p : ℚ) (d : Fin N.m → ℤ) (A B : SourceSide N) (a : Fin N.n)
      (_ : Tight N p A B a) (M : ℕ) (_ : ∀ e, |d e| ≤ M), True := by
  exact ⟨gate, 5, fun _ => 1, ∅, left, gate.s, tightLeft, 1, fun _ => by norm_num, trivial⟩

theorem witness_transitionCosts :
    ∃ (N : Net) (D : Fin N.m → ℕ) (q m lo hi : ℚ) (L H : SourceSide N)
      (_ : Balanced N q m lo hi L H) (M : ℕ) (_ : ∀ e, D e ≤ M), True := by
  obtain ⟨q, m, lo, hi, L, H, b⟩ := balancedExists gate
  exact ⟨gate, lag, q, m, lo, hi, L, H, b, 1, fun _ => le_rfl, trivial⟩

theorem witness_middleBound :
    ∃ (N : Net) (_ : Fin N.m → ℕ) (q m lo hi : ℚ) (L H : SourceSide N)
      (_ : Balanced N q m lo hi L H) (X : Path N) (_ : goes X L H), True := by
  obtain ⟨q, m, lo, hi, L, H, b⟩ := balancedExists drop
  refine ⟨drop, fun _ => 1, q, m, lo, hi, L, H, b, fun k => if k < 0 then L else H,
    ⟨0, 0, fun k hk => ite_eq_left hk, fun k hk => ite_eq_right (not_lt.mpr hk)⟩, trivial⟩

theorem witness_middleOptimum :
    ∃ (N : Net) (D : Fin N.m → ℕ) (q m lo hi : ℚ) (L H : SourceSide N)
      (_ : Balanced N q m lo hi L H) (first down up last : Fin N.n → ℤ)
      (_ : Layers N D q L H first down up last), True := by
  obtain ⟨q, m, lo, hi, L, H, first, down, up, last, b, y⟩ := layersReal
  exact ⟨twoPaths, _, q, m, lo, hi, L, H, b, first, down, up, last, y, trivial⟩

theorem witness_generalSchedule :
    ∃ (N : Net) (D : Fin N.m → ℕ) (q m lo hi : ℚ) (L H : SourceSide N)
      (_ : Balanced N q m lo hi L H) (first down up last : Fin N.n → ℤ)
      (_ : Layers N D q L H first down up last) (δ : ℚ) (_ : 0 < δ)
      (_ : ∀ e, N.delay e = D e * δ), True := by
  obtain ⟨q, m, lo, hi, L, H, first, down, up, last, b, y⟩ := layersReal
  refine ⟨twoPaths, _, q, m, lo, hi, L, H, b, first, down, up, last, y, 1, one_pos, ?_, trivial⟩
  intro e
  change Fin 5 at e
  fin_cases e
  all_goals first
    | exact (show (1 : ℚ) = ((1 : ℕ) : ℚ) * 1 by norm_num)
    | exact (show (4 : ℚ) = ((4 : ℕ) : ℚ) * 1 by norm_num)

theorem witness_generalOptimum : ∃ (_ : Net), True := ⟨drop, trivial⟩

end DynamicFlows.Sanity
end
end
