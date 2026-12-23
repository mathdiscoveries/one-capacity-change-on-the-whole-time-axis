/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Transition
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Fin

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
  rw [Net.window, integrable_indicator_iff measurableSet_Ico]
  unfold Net.charge
  apply IntegrableOn.indicator
  · have const (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ico A (B - N.delay e)) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    by_cases h : e = N.changed
    · have eq : N.rate e = fun r => (N.cap e : ℝ) +
          (Ici (N.z : ℝ)).indicator (fun _ => (N.newCap : ℝ) - N.cap e) r := by
        funext r
        by_cases hr : (N.z : ℝ) ≤ r <;> simp [Net.rate, h, indicator, hr]
      rw [eq]
      exact (const _).add ((const _).indicator measurableSet_Ici)
    · have eq : N.rate e = fun _ => (N.cap e : ℝ) := by funext r; simp [Net.rate,h]
      rw [eq]
      exact const _
  · exact (hx.1 _).inter ((measurable_id.add_const (N.delay e : ℝ))
      ((hx.1 (N.dst e)).compl))

/-- Reindex each arc separately by a time translation. -/
def Net.grouped (N : Net) (A B : ℝ) (X : Cut N) (shift : Fin N.m → ℝ) (r : ℝ) : ℝ :=
  ∑ e, N.window A B X e (r + shift e)

theorem groupCost (N : Net) (A B : ℝ) (X : Cut N) (hx : N.valid X)
    (shift : Fin N.m → ℝ) :
    Integrable (N.grouped A B X shift) ∧
      (∫ r, N.grouped A B X shift r) = N.cost A B X := by
  have hi (e : Fin N.m) (_ : e ∈ Finset.univ) :
      Integrable (fun r => N.window A B X e (r + shift e)) :=
    ((measurePreserving_add_right volume (shift e)).integrable_comp_emb
      (MeasurableEquiv.addRight (shift e)).measurableEmbedding).mpr
        (windowIntegrable N A B X hx e)
  unfold Net.grouped Net.cost
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_add_right_eq_self, Net.window, integral_indicator measurableSet_Ico]

/-- If a valid cut, regrouped with the same shifts, costs nowhere more than a
minimum, the two regrouped costs tie almost everywhere. -/
theorem optimalGroups (N : Net) (A B : ℝ) (X Y : Cut N) (hx : N.minimum A B X)
    (hy : N.valid Y) (shift : Fin N.m → ℝ)
    (le : ∀ r, N.grouped A B Y shift r ≤ N.grouped A B X shift r) :
    N.grouped A B Y shift =ᵐ[volume] N.grouped A B X shift := by
  obtain ⟨iy,ey⟩ := groupCost N A B Y hy shift
  obtain ⟨ix,ex⟩ := groupCost N A B X hx.1 shift
  refine (integral_eq_iff_of_ae_le iy ix (Eventually.of_forall le)).mp
    (le_antisymm (integral_mono iy ix le) ?_)
  rw [ex,ey]
  exact hx.2 Y hy

end DynamicFlows
end
end
