/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Correct

/-! The two algorithmic theorems for arbitrary nonnegative rational delays. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

/-- The switch times computed from the network give every asserted property. -/
theorem answerSpec (N : Net) : ∃ σ : Fin N.n → Side, N.data.answer.1 = List.ofFn σ ∧
    uniformDirection σ ∧
    let X := fun v => (σ v).times
    N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧
      N.stable X ∧ N.extension X N.data.answer.2 := by
  have P : (0 : ℚ) < N.grid := by exact_mod_cast gridPos N
  obtain ⟨u, v, t, s, e⟩ := generalSchedule (balancedData N) (layersData N) (one_div_pos.mpr P)
    fun e => by rw [stepsCast]; field_simp
  refine ⟨_, congrArg Prod.fst (answerData N), u, v, t, s, ?_⟩
  rw [answerData]
  exact e

/-- General delays: a one-direction schedule agrees on each bounded interval
with optima of all sufficiently padded windows, at a cost affine in both ends. -/
theorem generalOptimum (N : Net) : ∃ (σ : Fin N.n → Side) (c : ℚ),
    uniformDirection σ ∧
    let X := fun v => (σ v).times
    N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧ N.stable X ∧ N.extension X c ∧
      N.padded X := by
  obtain ⟨σ, _, u, v, t, s, e⟩ := answerSpec N
  exact ⟨σ, _, u, v, t, s, e, extensionPadded N _ _ e⟩

/-- The stronger written target. -/
theorem surrounding : surroundingClaim :=
  ⟨fun N => N.data.answer, outMachine NetData.answer (PolyTime.answer PolyTime.id'), answerSpec⟩

/-- A minimum cut over time with one capacity change in polynomial time. -/
theorem oneChange : oneChangeMinCut := by
  refine ⟨fun N => N.data.answer.1,
    scheduleMachine _ (PolyTime.answer PolyTime.id').fst, fun N => ?_⟩
  obtain ⟨σ, l, _, v, _, _, e⟩ := answerSpec N
  exact ⟨σ, l, v, extensionPadded N _ _ e⟩

end DynamicFlows
end
end
