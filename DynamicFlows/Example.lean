/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Optimum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

theorem pathStatic : twoPaths.staticMin false 2 ∧ twoPaths.staticMin true 3 := by
  have formula (S : Finset (Fin 5)) (x : Bool) :
      twoPaths.staticCost x S = ∑ e : Fin 5,
        if (![0,1,2,0,3] e : Fin 5) ∈ S ∧ (![1,2,4,3,4] e : Fin 5) ∉ S then
          (if x = true ∧ e = 0 then 3 else (![1,4,2,1,2] e : ℚ)) else 0 := by
    unfold Net.staticCost
    refine Finset.sum_congr rfl fun e _ => ?_
    apply ite_congr <;> intros <;> rfl
  have lb (S : Finset (Fin 5)) (hs : (0 : Fin 5) ∈ S) (ht : (4 : Fin 5) ∉ S) :
      2 ≤ twoPaths.staticCost false S ∧ 3 ≤ twoPaths.staticCost true S := by
    rw [formula,formula]
    simp [Fin.sum_univ_succ,hs,ht]
    by_cases i : (1 : Fin 5) ∈ S <;> by_cases j : (2 : Fin 5) ∈ S <;>
      by_cases k : (3 : Fin 5) ∈ S <;> norm_num [i,j,k]
  have low : (0 : Fin 5) ∈ ({0} : Finset (Fin 5)) ∧
      (4 : Fin 5) ∉ ({0} : Finset (Fin 5)) := by decide
  have high : (0 : Fin 5) ∈ ({0,1,2} : Finset (Fin 5)) ∧
      (4 : Fin 5) ∉ ({0,1,2} : Finset (Fin 5)) := by decide
  refine ⟨⟨⟨({0} : Finset (Fin 5)),low.1,low.2,?_⟩,fun S hs ht => (lb S hs ht).1⟩,
    ⟨⟨({0,1,2} : Finset (Fin 5)),high.1,high.2,?_⟩,fun S hs ht => (lb S hs ht).2⟩⟩
  all_goals
    rw [formula]
    norm_num [Fin.sum_univ_succ]

theorem pathAffine (A B : ℝ) (left : A ≤ 0) (right : 6 ≤ B) :
    twoPaths.cost A B (pathPlan A B) = -A * 2 + B * 3 - 14 := by
  let f := (Ico A 0).indicator (fun _ => (1 : ℝ))
  let g := (Ico 0 (B-6)).indicator (fun _ => (2 : ℝ))
  let h := (Ico A (B-2)).indicator (fun _ => (1 : ℝ))
  have fi : Integrable f := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have gi : Integrable g := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have hi : Integrable h := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)
  have eq : pathValue A B = fun r => f r + g r + h r := by
    funext r
    by_cases p : 0 ≤ r
    · simp [pathValue,f,g,h,indicator,p,left.trans p,not_lt.mpr p]
    · simp [pathValue,f,g,h,indicator,p,lt_of_not_ge p,show r < B-6 by linarith]
  have fg : Integrable (fun r => f r + g r) := fi.add gi
  rw [(pathMinimum A B).2,eq,integral_add fg hi,integral_add fi gi]
  unfold f g h
  simp only [integral_indicator_const _ measurableSet_Ico,Measure.real,Real.volume_Ico,
    smul_eq_mul,ENNReal.toReal_ofReal (show 0 ≤ 0-A by linarith),
    ENNReal.toReal_ofReal (show 0 ≤ B-6-0 by linarith),
    ENNReal.toReal_ofReal (show 0 ≤ B-2-A by linarith)]
  linarith

def pathSides : Fin 5 → Side := ![.always,.joins 1,.joins 5,.never,.never]

def pathCut : Cut twoPaths := fun v => (pathSides v).times

theorem pathAgreement (a b A B : ℝ) (left : A ≤ a-5) (right : b+6 ≤ B) :
    twoPaths.agree pathCut (pathPlan A B) a b := by
  intro v r hr
  obtain ⟨l,u⟩ := hr
  have h1 : A ≤ r-1 := by linarith
  have h5 : A ≤ r-5 := by linarith
  have g1 : ¬ B-6 ≤ r-1 := by linarith
  have g5 : ¬ B-6 ≤ r-5 := by linarith
  have g2 : ¬ B-2 ≤ r-1 := by linarith
  change Fin 5 at v
  fin_cases v <;> norm_num [pathCut,pathSides,Side.times,pathPlan,fromGroups,h1,h5] <;>
    first | (intro z; linarith) | linarith

theorem pathExtension : twoPaths.extension pathCut (-14) := by
  refine ⟨2,3,pathStatic.1,pathStatic.2,fun a b _ => ?_⟩
  let R := |a| + |b| + 7
  have h : 6 ≤ R ∧ -R ≤ a-5 ∧ b+6 ≤ R := by
    unfold R
    refine ⟨?_,?_,?_⟩ <;> linarith [neg_le_abs a,le_abs_self b,abs_nonneg a,abs_nonneg b]
  obtain ⟨hr,l,u⟩ := h
  refine ⟨R,by linarith,by linarith,by linarith, fun A B ha hb =>
    ⟨_,(pathMinimum A B).1,pathAgreement a b A B (ha.trans l) (u.trans hb),?_⟩⟩
  rw [pathAffine A B (by linarith) (by linarith)]
  norm_num [twoPaths,sub_eq_add_neg]

/-- With the surrounding network retained, the same delayed example
has a stable one-direction solution and affine intercept -14. -/
theorem pathSurrounding :
    uniformDirection pathSides ∧ twoPaths.valid pathCut ∧ twoPaths.tails pathCut 1 5 ∧
      twoPaths.stable pathCut ∧ twoPaths.extension pathCut (-14) := by
  refine ⟨.inr ?_,⟨?_,rfl,rfl⟩,?_,extensionStable _ _ _ pathExtension,pathExtension⟩
  · intro v r
    fin_cases v <;> simp [pathSides]
  · intro v
    change Fin 5 at v
    fin_cases v <;> simp [pathCut,pathSides,Side.times,measurableSet_Ici]
  · intro v
    change Fin 5 at v
    fin_cases v <;> constructor <;> intro r hr u hu <;>
      norm_num [pathCut,pathSides,Side.times] <;> constructor <;> intro <;> linarith

end DynamicFlows
end
end
