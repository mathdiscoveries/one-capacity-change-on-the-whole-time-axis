/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Slices

/-! The affine optimum for arbitrary nonnegative rational delays. Optimal layers
on the integer grid give one schedule and one intercept in continuous time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ} {q m lo hi : ℚ} {L H : SourceSide N}

/-- The cost is the integral over one cell of integer-time costs. -/
theorem foldCost {δ : ℝ} (hδ : 0 < δ) (dd : ∀ e, (N.delay e : ℝ) = D e * δ) {A B : ℝ}
    {X : Cut N} (hx : N.valid X)
    (le : ∀ f ∈ Ico 0 δ, edge δ N.z A f ≤ edge δ N.z B f) :
    Integrable ((Ico 0 δ).indicator fun f => (N.total D (frame δ N.z A B X f) : ℝ)) ∧
      ∫ f, (Ico 0 δ).indicator (fun f => (N.total D (frame δ N.z A B X f) : ℝ)) f =
        N.cost A B X := by
  obtain ⟨K, _, near, far⟩ := range hδ (N.z : ℝ) A B
  obtain ⟨ig, eg⟩ := groupCost N A B X hx fun _ => 0
  have out (r : ℝ) (hr : cell δ N.z r < -K ∨ K ≤ cell δ N.z r) :
      N.grouped A B X (fun _ => 0) r = 0 := by
    refine Finset.sum_eq_zero fun e _ => indicator_of_notMem (fun h => ?_) _
    have pos : (0 : ℝ) ≤ N.delay e := by exact_mod_cast N.delayNonneg e
    have h1 := h.1
    have h2 := h.2
    rcases far r hr with h | h <;> linarith
  have := slices hδ (N.z : ℝ) ig K out
  rw [eg] at this
  have same : (Ico 0 δ).indicator (fun f => (N.total D (frame δ N.z A B X f) : ℝ)) =
      (Ico 0 δ).indicator (fun f => ∑ k ∈ Finset.Ico (-(K : ℤ)) K,
        N.grouped A B X (fun _ => 0) (f + (N.z + k * δ))) := by
    funext f
    by_cases hf : f ∈ Ico 0 δ
    · rw [indicator_of_mem hf, indicator_of_mem hf]
      have fr := frameFramed δ N.z A B hx f (le f hf)
      obtain ⟨n1, n2⟩ := near f hf
      unfold Net.total
      have none (k : ℤ) (hk : k < -(K : ℤ) ∨ (K : ℤ) ≤ k) :
          N.actual D (frame δ N.z A B X f) k = 0 := framedZero fr _ k (by omega)
      rw [sumOut (-(K : ℤ)) K none, Rat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => (frameCharge hδ dd A B X hf k).symm
    · rw [indicator_of_notMem hf, indicator_of_notMem hf]
  rw [same]
  exact this

theorem foldReference {δ z A B : ℝ} (hδ : 0 < δ) (hA : A ≤ z) (hB : z + δ ≤ B) (lo hi c : ℚ)
    (eA : ∀ f ∈ Ico 0 δ, edge δ z A f ≤ 0) (eB : ∀ f ∈ Ico 0 δ, 0 ≤ edge δ z B f) :
    Integrable ((Ico 0 δ).indicator fun f =>
      ((-(edge δ z A f : ℚ) * lo + edge δ z B f * hi + c : ℚ) : ℝ)) ∧
      ∫ f, (Ico 0 δ).indicator (fun f =>
        ((-(edge δ z A f : ℚ) * lo + edge δ z B f * hi + c : ℚ) : ℝ)) f =
          (z - A) * lo + (B - z) * hi + δ * c := by
  obtain ⟨K, hK, near, far⟩ := range hδ z A B
  obtain ⟨ig, eg⟩ := referenceIntegral hδ hA (by linarith) (lo : ℝ) hi c
  have out (r : ℝ) (hr : cell δ z r < -K ∨ K ≤ cell δ z r) :
      level0 δ z A B lo hi c r = 0 := by
    unfold level0
    rw [indicator_of_notMem, indicator_of_notMem, indicator_of_notMem]
    · simp
    all_goals
      intro h
      have h1 := h.1
      have h2 := h.2
      rcases far r hr with h | h <;> linarith
  have := slices hδ z ig K out
  rw [eg] at this
  have same : (Ico 0 δ).indicator (fun f =>
      ((-(edge δ z A f : ℚ) * lo + edge δ z B f * hi + c : ℚ) : ℝ)) =
      (Ico 0 δ).indicator (fun f => ∑ k ∈ Finset.Ico (-(K : ℤ)) K,
        level0 δ z A B lo hi c (f + (z + k * δ))) := by
    funext f
    by_cases hf : f ∈ Ico 0 δ
    · rw [indicator_of_mem hf, indicator_of_mem hf]
      exact (referenceSlice hδ hf lo hi c hK (near f hf).1 (near f hf).2 (eA f hf)
        (eB f hf)).symm
    · rw [indicator_of_notMem hf, indicator_of_notMem hf]
  rw [same]
  exact this

/-- Assemble one cut from an integer-time cut for each pair of endpoints. -/
def assemble (N : Net) (δ A B : ℝ) (W : ℤ → ℤ → Path N) : Cut N := fun v =>
  if v = N.s then univ else if v = N.t then ∅ else
    {r | v ∈ W (edge δ N.z A (phase δ N.z r)) (edge δ N.z B (phase δ N.z r)) (cell δ N.z r)}

theorem assembleValid (δ A B : ℝ) (W : ℤ → ℤ → Path N) : N.valid (assemble N δ A B W) := by
  refine ⟨fun v => ?_, by simp [assemble], by simp [assemble, N.distinct.symm]⟩
  unfold assemble
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty
  · have f : Measurable fun r => ((edge δ N.z A (phase δ N.z r),
        edge δ N.z B (phase δ N.z r)), cell δ N.z r) :=
      (((edgeMeasurable δ N.z A).comp (phaseMeasurable δ N.z)).prodMk
        ((edgeMeasurable δ N.z B).comp (phaseMeasurable δ N.z))).prodMk (cellMeasurable δ N.z)
    exact f (MeasurableSet.of_discrete (s := {p : (ℤ × ℤ) × ℤ | v ∈ W p.1.1 p.1.2 p.2}))

theorem frameAssemble {δ : ℝ} (hδ : 0 < δ) (A B : ℝ) (W : ℤ → ℤ → Path N) {f : ℝ}
    (hf : f ∈ Ico 0 δ)
    (h : N.framed (edge δ N.z A f) (edge δ N.z B f) (W (edge δ N.z A f) (edge δ N.z B f))) :
    frame δ N.z A B (assemble N δ A B W) f = W (edge δ N.z A f) (edge δ N.z B f) := by
  funext k
  unfold frame
  by_cases a : k < edge δ N.z A f
  · rw [ite_eq_left a, h.1 k a]
  by_cases b : edge δ N.z B f ≤ k
  · rw [ite_eq_right a, ite_eq_left b, h.2.1 k b]
  rw [ite_eq_right a, ite_eq_right b]
  have ok := h.2.2 k (by omega) (by omega)
  ext v
  rw [Finset.mem_filter]
  unfold assemble
  by_cases vs : v = N.s
  · subst vs; simp [ok.1]
  by_cases vt : v = N.t
  · subst vt; simp [ok.2, N.distinct.symm]
  simp [vs, vt, phaseAt hδ _ hf, cellAt hδ _ hf]

/-- The single schedule read off from the two middle layers. -/
def sides (N : Net) (D : Fin N.m → ℕ) (δ : ℚ) (L H : SourceSide N) (down up : Fin N.n → ℤ) :
    Fin N.n → Side := fun v =>
  if L ⊆ H then
    if v ∈ L then .always else if v ∈ H then
      .joins (N.z + pin N D (N.newCap < N.cap N.changed) up v * δ) else .never
  else
    if v ∈ L ∩ H then .always else if v ∈ L then
      .leaves (N.z + pin N D (N.cap N.changed < N.newCap) down v * δ) else .never

theorem sidesUniform (δ : ℚ) (down up : Fin N.n → ℤ) :
    uniformDirection (sides N D δ L H down up) := by
  by_cases h : L ⊆ H
  · refine .inr fun i r => ?_
    unfold sides
    rw [ite_eq_left h]
    split_ifs <;> simp
  · refine .inl fun i r => ?_
    unfold sides
    rw [ite_eq_right h]
    split_ifs <;> simp

theorem sidesCore {δ : ℚ} (hδ : 0 < δ) (down up : Fin N.n → ℤ) (v : Fin N.n) (r : ℝ) :
    r ∈ (sides N D δ L H down up v).times ↔ v ∈ core N D L H down up (cell δ N.z r) := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  unfold sides core
  by_cases h : L ⊆ H
  · rw [ite_eq_left h, ite_eq_left h, memRise, ← cellLe hδ']
    by_cases a : v ∈ L <;> by_cases b : v ∈ H <;> simp [a, b, Side.times]
  · rw [ite_eq_right h, ite_eq_right h, memFall, ← not_le (a := pin _ _ _ _ _), ← cellLe hδ']
    by_cases a : v ∈ L <;> by_cases b : v ∈ H <;> simp [a, b, Side.times]

theorem sidesValid (b : Balanced N q m lo hi L H) {δ : ℚ} (hδ : 0 < δ) (down up : Fin N.n → ℤ) :
    N.valid fun v => (sides N D δ L H down up v).times := by
  have aL := b.optL.1
  have aH := b.optH.1
  refine ⟨fun v => ?_, ?_, ?_⟩
  · change MeasurableSet (sides N D δ L H down up v).times
    cases sides N D δ L H down up v with
    | always => exact MeasurableSet.univ
    | never => exact MeasurableSet.empty
    | joins r => exact measurableSet_Ici
    | leaves r => exact measurableSet_Iio
  · refine eq_univ_of_forall fun r => (sidesCore hδ down up _ r).mpr ?_
    unfold core
    split_ifs
    · exact memRise.mpr (.inl aL.1)
    · exact memFall.mpr (.inl (Finset.mem_inter.mpr ⟨aL.1, aH.1⟩))
  · refine eq_empty_of_forall_notMem fun r hr => ?_
    have := (sidesCore hδ down up _ r).mp hr
    unfold core at this
    split_ifs at this
    · exact (memRise.mp this).elim aL.2 fun z => aH.2 z.1
    · exact (memFall.mp this).elim (fun z => aL.2 (Finset.mem_inter.mp z).1) fun z => aL.2 z.1

theorem sidesTails {δ : ℚ} (hδ : 0 < δ) (down up : Fin N.n → ℤ) :
    ∃ a b : ℝ, a < b ∧ N.tails (fun v => (sides N D δ L H down up v).times) a b := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨K1, p1, h1⟩ := timesBound (pin N D (N.newCap < N.cap N.changed) up)
  obtain ⟨K2, p2, h2⟩ := timesBound (pin N D (N.cap N.changed < N.newCap) down)
  have pos : (0 : ℝ) < K1 := by exact_mod_cast p1
  have pos2 : (0 : ℝ) < K2 := by exact_mod_cast p2
  refine ⟨N.z + ((-((K1 : ℤ) + K2) : ℤ) : ℝ) * δ, N.z + (((K1 : ℤ) + K2 : ℤ) : ℝ) * δ, ?_, ?_⟩
  · push_cast
    nlinarith
  intro v
  have hv1 := h1 v
  have hv2 := h2 v
  constructor
  · intro r hr u hu
    dsimp only
    rw [sidesCore hδ, sidesCore hδ]
    rw [← not_le, cellLe hδ'] at hr hu
    unfold core
    split_ifs
    · rw [memRise, memRise]
      have a : ¬ pin N D (N.newCap < N.cap N.changed) up v ≤ cell δ N.z r := by omega
      have b : ¬ pin N D (N.newCap < N.cap N.changed) up v ≤ cell δ N.z u := by omega
      simp only [a, b]
    · rw [memFall, memFall]
      have a : cell δ N.z r < pin N D (N.cap N.changed < N.newCap) down v := by omega
      have b : cell δ N.z u < pin N D (N.cap N.changed < N.newCap) down v := by omega
      simp only [a, b]
  · intro r hr u hu
    dsimp only
    rw [sidesCore hδ, sidesCore hδ]
    rw [ge_iff_le, cellLe hδ'] at hr hu
    unfold core
    split_ifs
    · rw [memRise, memRise]
      have a : pin N D (N.newCap < N.cap N.changed) up v ≤ cell δ N.z r := by omega
      have b : pin N D (N.newCap < N.cap N.changed) up v ≤ cell δ N.z u := by omega
      simp only [a, b]
    · rw [memFall, memFall]
      have a : ¬ cell δ N.z r < pin N D (N.cap N.changed < N.newCap) down v := by omega
      have b : ¬ cell δ N.z u < pin N D (N.cap N.changed < N.newCap) down v := by omega
      simp only [a, b]

theorem cellMono {δ : ℝ} (hδ : 0 < δ) (z : ℝ) {r u : ℝ} (h : r ≤ u) : cell δ z r ≤ cell δ z u :=
  (cellLe hδ z u _).mp (((cellLe hδ z r _).mpr le_rfl).trans h)

/-- For arbitrary nonnegative rational delays, optimal layers give the exact
affine optimum on every sufficiently padded window. The rational number δ is any
common grid length of the delays. -/
theorem generalExtension (b : Balanced N q m lo hi L H) {first down up last : Fin N.n → ℤ}
    (y : Layers N D q L H first down up last) {δ : ℚ} (hδ : 0 < δ)
    (dd : ∀ e, N.delay e = D e * δ) :
    N.extension (fun v => (sides N D δ L H down up v).times)
      (δ * N.charges D q L H first down up last) := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have dd' (e) : (N.delay e : ℝ) = D e * (δ : ℝ) := by rw [dd e]; push_cast; rfl
  have vx := sidesValid (D := D) b hδ down up
  set c := N.charges D q L H first down up last with hc
  refine ⟨lo, hi, ⟨⟨L, b.optL.1.1, b.optL.1.2, ?_⟩, fun S hs ht => ?_⟩,
    ⟨⟨H, b.optH.1.1, b.optH.1.2, ?_⟩, fun S hs ht => ?_⟩, ?_⟩
  · rw [← originalRate]; exact b.valL
  · rw [← originalRate, ← b.valL]; exact b.optL.2 S ⟨hs, ht⟩
  · rw [← finalRate]; exact b.valH
  · rw [← finalRate, ← b.valH]; exact b.optH.2 S ⟨hs, ht⟩
  intro a e _
  obtain ⟨R, big⟩ := windows (D := D) b y (cell δ N.z a) (cell δ N.z e + 1)
  have Rδ : (0 : ℝ) ≤ R * δ := by positivity
  have za := abs_nonneg (N.z : ℝ)
  have z1 := le_abs_self (N.z : ℝ)
  have z2 := neg_abs_le (N.z : ℝ)
  have a1 := neg_abs_le a
  have a2 := abs_nonneg a
  have e1 := le_abs_self e
  have e2 := abs_nonneg e
  refine ⟨|(N.z : ℝ)| + R * δ + δ + |a| + |e| + 1, by positivity, by linarith, by linarith,
    fun A B hA hB => ?_⟩
  have eA (f : ℝ) (hf : f ∈ Ico 0 (δ : ℝ)) : edge δ N.z A f ≤ -R := by
    rw [← not_lt, edgeLt hδ', not_lt]
    push_cast
    linarith [hf.1]
  have eB (f : ℝ) (hf : f ∈ Ico 0 (δ : ℝ)) : (R : ℤ) ≤ edge δ N.z B f := by
    refine Int.le_of_sub_one_lt ((edgeLt hδ' _ _ _ _).mpr ?_)
    push_cast
    linarith [hf.2]
  obtain ⟨ir, er⟩ := foldReference (z := N.z) (A := A) (B := B) hδ' (by linarith) (by linarith)
    lo hi c (fun f hf => (eA f hf).trans (by omega)) fun f hf => le_trans (by omega) (eB f hf)
  have lower (X : Cut N) (hx : N.valid X) :
      ((N.z : ℝ) - A) * lo + (B - N.z) * hi + δ * c ≤ N.cost A B X := by
    have le (f : ℝ) (hf : f ∈ Ico 0 (δ : ℝ)) := show edge δ N.z A f ≤ edge δ N.z B f by
      have := eA f hf
      have := eB f hf
      omega
    obtain ⟨ix, ex⟩ := foldCost hδ' dd' (A := A) (B := B) hx le
    rw [← er, ← ex]
    refine integral_mono ir ix fun f => ?_
    by_cases hf : f ∈ Ico 0 (δ : ℝ)
    · dsimp only
      rw [indicator_of_mem hf, indicator_of_mem hf]
      exact_mod_cast (big _ _ (eA f hf) (eB f hf)).1 _ (frameFramed δ N.z A B hx f (le f hf))
    · dsimp only
      rw [indicator_of_notMem hf, indicator_of_notMem hf]
  let W (A' B' : ℤ) : Path N :=
    if h : A' ≤ -R ∧ (R : ℤ) ≤ B' then (big A' B' h.1 h.2).2.choose else fun _ => ∅
  have hW (A' B' : ℤ) (h1 : A' ≤ -R) (h2 : (R : ℤ) ≤ B') :
      N.framed A' B' (W A' B') ∧
        (∀ k, cell δ N.z a ≤ k → k < cell δ N.z e + 1 → W A' B' k = core N D L H down up k) ∧
        N.total D (W A' B') = -(A' : ℚ) * lo + B' * hi + c := by
    have : W A' B' = (big A' B' h1 h2).2.choose := dite_eq_left ⟨h1, h2⟩
    rw [this]
    exact (big A' B' h1 h2).2.choose_spec
  let Y := assemble N δ A B W
  have vY : N.valid Y := assembleValid δ A B W
  have cost : N.cost A B Y = ((N.z : ℝ) - A) * lo + (B - N.z) * hi + δ * c := by
    have le (f : ℝ) (hf : f ∈ Ico 0 (δ : ℝ)) := show edge δ N.z A f ≤ edge δ N.z B f by
      have := eA f hf
      have := eB f hf
      omega
    rw [← er, ← (foldCost hδ' dd' (A := A) (B := B) vY le).2]
    congr 1
    funext f
    by_cases hf : f ∈ Ico 0 (δ : ℝ)
    · rw [indicator_of_mem hf, indicator_of_mem hf]
      obtain ⟨w1, _, w3⟩ := hW _ _ (eA f hf) (eB f hf)
      rw [frameAssemble hδ' A B W hf w1, w3]
    · rw [indicator_of_notMem hf, indicator_of_notMem hf]
  refine ⟨Y, ⟨vY, fun Z hZ => cost ▸ lower Z hZ⟩, fun v r hr => ?_, by rw [cost]; push_cast; rfl⟩
  by_cases vs : v = N.s
  · subst vs
    rw [vx.2.1, vY.2.1]
  by_cases vt : v = N.t
  · subst vt
    rw [vx.2.2, vY.2.2]
  rw [sidesCore hδ]
  have ph := phaseMem hδ' (N.z : ℝ) r
  have near := (hW _ _ (eA _ ph) (eB _ ph)).2.1 (cell δ N.z r) (cellMono hδ' _ hr.1)
    (Int.lt_add_one_of_le (cellMono hδ' _ hr.2.le))
  rw [← near]
  simp [Y, assemble, vs, vt]

/-- Everything the written theorem asserts about the schedule and intercept,
for balanced data, optimal layer times and a grid step `δ > 0` of which every
delay is a multiple. -/
theorem generalSchedule (b : Balanced N q m lo hi L H) {first down up last : Fin N.n → ℤ}
    (y : Layers N D q L H first down up last) {δ : ℚ} (hδ : 0 < δ)
    (dd : ∀ e, N.delay e = D e * δ) :
    let σ := sides N D δ L H down up
    let X := fun v => (σ v).times
    uniformDirection σ ∧ N.valid X ∧ (∃ a b : ℝ, a < b ∧ N.tails X a b) ∧ N.stable X ∧
      N.extension X (δ * N.charges D q L H first down up last) :=
  have ext := generalExtension b y hδ dd
  ⟨sidesUniform δ down up, sidesValid b hδ down up, sidesTails hδ down up,
    extensionStable N _ _ ext, ext⟩

end DynamicFlows
end
end
