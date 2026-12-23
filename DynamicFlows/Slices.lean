/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Pins
public import DynamicFlows.Stability
public import Mathlib.MeasureTheory.Function.Floor

/-! When all delays are multiples of one positive grid length, the cost of a
valid cut on a window `[A, B)` with `A ≤ B` is an integral of integer-time costs
(`foldCost` in `General.lean`). The phase of a departure inside its grid cell is
preserved by every delay. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

/-- Index of the grid cell containing r. -/
def cell (δ z r : ℝ) : ℤ := ⌊(r - z) / δ⌋

def phase (δ z r : ℝ) : ℝ := r - z - cell δ z r * δ

/-- First grid index whose point with phase f is at least A. -/
def edge (δ z A f : ℝ) : ℤ := ⌈(A - z - f) / δ⌉

theorem edgeLt {δ : ℝ} (hδ : 0 < δ) (z A f : ℝ) (k : ℤ) :
    k < edge δ z A f ↔ f + (z + k * δ) < A := by
  unfold edge
  rw [Int.lt_ceil, lt_div_iff₀ hδ]
  constructor <;> intro <;> linarith

theorem phaseMem {δ : ℝ} (hδ : 0 < δ) (z r : ℝ) : phase δ z r ∈ Ico 0 δ := by
  have a := Int.floor_le ((r - z) / δ)
  have b := Int.lt_floor_add_one ((r - z) / δ)
  rw [le_div_iff₀ hδ] at a
  rw [div_lt_iff₀ hδ] at b
  unfold phase cell
  constructor <;> linarith

theorem phaseAdd (δ z r : ℝ) : phase δ z r + (z + cell δ z r * δ) = r := by
  unfold phase; ring

theorem cellAt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) {f : ℝ} (hf : f ∈ Ico 0 δ) (k : ℤ) :
    cell δ z (f + (z + k * δ)) = k := by
  unfold cell
  rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  have a := hf.1
  have b := hf.2
  constructor <;> linarith

theorem phaseAt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) {f : ℝ} (hf : f ∈ Ico 0 δ) (k : ℤ) :
    phase δ z (f + (z + k * δ)) = f := by
  unfold phase
  rw [cellAt hδ z hf]
  ring

/-- Compare a grid point with a cell. -/
theorem cellLe {δ : ℝ} (hδ : 0 < δ) (z r : ℝ) (j : ℤ) : z + j * δ ≤ r ↔ j ≤ cell δ z r := by
  unfold cell
  rw [Int.le_floor, le_div_iff₀ hδ]
  constructor <;> intro <;> linarith

theorem cellMeasurable (δ z : ℝ) : Measurable (cell δ z) :=
  Int.measurable_floor.comp ((measurable_id.sub_const z).div_const δ)

theorem phaseMeasurable (δ z : ℝ) : Measurable (phase δ z) :=
  (measurable_id.sub_const z).sub
    (((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp (cellMeasurable δ z)).mul_const δ)

theorem edgeMeasurable (δ z A : ℝ) : Measurable (edge δ z A) :=
  Int.measurable_ceil.comp ((measurable_const.sub measurable_id).div_const δ)

/-- Fold a compactly supported function onto one grid cell. -/
theorem slices {δ : ℝ} (hδ : 0 < δ) (z : ℝ) {g : ℝ → ℝ} (hg : Integrable g) (K : ℕ)
    (out : ∀ r, cell δ z r < -K ∨ K ≤ cell δ z r → g r = 0) :
    Integrable (fun f => (Ico 0 δ).indicator
      (fun f => ∑ k ∈ Finset.Ico (-(K : ℤ)) K, g (f + (z + k * δ))) f) ∧
    ∫ f, (Ico 0 δ).indicator (fun f => ∑ k ∈ Finset.Ico (-(K : ℤ)) K, g (f + (z + k * δ))) f =
      ∫ r, g r := by
  let part (k : ℤ) : ℝ → ℝ := (cell δ z ⁻¹' {k}).indicator g
  have ip (k : ℤ) : Integrable (part k) :=
    hg.indicator (cellMeasurable δ z (measurableSet_singleton k))
  have split : g = fun r => ∑ k ∈ Finset.Ico (-(K : ℤ)) K, part k r := by
    funext r
    by_cases h : cell δ z r ∈ Finset.Ico (-(K : ℤ)) K
    · rw [Finset.sum_eq_single_of_mem _ h]
      · simp [part]
      · intro k _ ne
        simp [part, ne.symm]
    · rw [out r (by rw [Finset.mem_Ico] at h; omega)]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have : cell δ z r ≠ k := fun e => h (e ▸ hk)
      simp [part, this]
  have move (k : ℤ) (f : ℝ) : part k (f + (z + k * δ)) =
      (Ico 0 δ).indicator (fun f => g (f + (z + k * δ))) f := by
    by_cases h : f ∈ Ico 0 δ
    · rw [indicator_of_mem h]
      exact indicator_of_mem (s := cell δ z ⁻¹' {k}) (show _ ∈ _ from cellAt hδ z h k) g
    · rw [indicator_of_notMem h]
      refine indicator_of_notMem (s := cell δ z ⁻¹' {k}) (fun e => h ?_) g
      have e : cell δ z (f + (z + k * δ)) = k := e
      have := phaseMem hδ z (f + (z + k * δ))
      unfold phase at this
      rw [e] at this
      convert this using 1
      ring
  have fold : (fun f => (Ico 0 δ).indicator
      (fun f => ∑ k ∈ Finset.Ico (-(K : ℤ)) K, g (f + (z + k * δ))) f) =
      fun f => ∑ k ∈ Finset.Ico (-(K : ℤ)) K, part k (f + (z + k * δ)) := by
    funext f
    simp only [move]
    by_cases h : f ∈ Ico 0 δ <;> simp [h]
  have im (k : ℤ) (_ : k ∈ Finset.Ico (-(K : ℤ)) K) :
      Integrable fun f => part k (f + (z + k * δ)) := (ip k).comp_add_right _
  rw [fold]
  refine ⟨integrable_finsetSum _ im, ?_⟩
  rw [integral_finsetSum _ im]
  conv_rhs => rw [split]
  rw [integral_finsetSum _ fun k _ => ip k]
  exact Finset.sum_congr rfl fun k _ => integral_add_right_eq_self (part k) _

/-- The integer-time cut seen at one phase. Points before the window count as
empty and points after it as full, so that nothing outside is charged. -/
def frame (δ z A B : ℝ) (X : Cut N) (f : ℝ) : Path N := fun k =>
  if k < edge δ z A f then ∅ else if edge δ z B f ≤ k then Finset.univ else
    Finset.univ.filter fun v => f + (z + k * δ) ∈ X v

theorem frameFramed (δ z A B : ℝ) {X : Cut N} (hx : N.valid X) (f : ℝ)
    (le : edge δ z A f ≤ edge δ z B f) :
    N.framed (edge δ z A f) (edge δ z B f) (frame δ z A B X f) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk hk' => ?_⟩
  · simp [frame, hk]
  · simp [frame, show ¬ k < edge δ z A f by omega, hk]
  · simp [frame, show ¬ k < edge δ z A f by omega, show ¬ edge δ z B f ≤ k by omega,
      Net.admissible, hx.2.1, hx.2.2]

/-- The departures of one phase are charged as the integer-time cut. -/
theorem frameCharge {δ : ℝ} (hδ : 0 < δ) (dd : ∀ e, (N.delay e : ℝ) = D e * δ) (A B : ℝ)
    (X : Cut N) {f : ℝ} (hf : f ∈ Ico 0 δ) (k : ℤ) :
    N.grouped A B X (fun _ => 0) (f + (N.z + k * δ)) =
      (N.actual D (frame δ N.z A B X f) k : ℝ) := by
  unfold Net.grouped Net.actual Net.flux
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  set r := f + (N.z + k * δ) with hr
  have shift : r + N.delay e = f + (N.z + ((k + D e : ℤ) : ℝ) * δ) := by
    rw [dd, hr]; push_cast; ring
  have late : (N.z : ℝ) ≤ r ↔ ¬ k < 0 := by
    have := cellLe hδ (N.z : ℝ) r 0
    rw [cellAt hδ _ hf] at this
    rw [← not_lt] at this ⊢
    simpa using this
  have cost : (N.weight (N.epoch k) e : ℝ) = N.rate e r := by
    unfold Net.weight Net.epoch Net.rate
    simp only [late]
    by_cases h1 : e = N.changed <;> by_cases h2 : k < 0 <;> simp [h1, h2]
  have srcIn : N.src e ∈ frame δ N.z A B X f k ↔ ¬ r < A ∧ (r < B → r ∈ X (N.src e)) := by
    unfold frame
    simp only [← not_lt, edgeLt hδ, ← hr]
    by_cases a : r < A <;> by_cases b : r < B <;> simp [a, b]
  have dstOut : N.dst e ∉ frame δ N.z A B X f (k + D e) ↔
      r + N.delay e < A ∨ r + N.delay e < B ∧ r + N.delay e ∉ X (N.dst e) := by
    unfold frame
    simp only [← not_lt, edgeLt hδ, ← shift]
    by_cases a : r + N.delay e < A <;> by_cases b : r + N.delay e < B <;> simp [a, b]
  have pos : (0 : ℝ) ≤ N.delay e := by exact_mod_cast N.delayNonneg e
  simp only [srcIn, dstOut, add_zero]
  unfold Net.window Net.charge
  simp only [indicator, mem_Ico, mem_inter_iff, mem_ofPred_eq, lt_sub_iff_add_lt]
  by_cases a : r < A
  · simp [a, not_le.mpr a]
  · have a' : ¬ r + N.delay e < A := by linarith
    by_cases b : r + N.delay e < B
    · have b' : r < B := by linarith
      simp only [a, a', b, b', not_lt.mp a, true_and, not_false_iff, false_or, forall_const,
        ite_true]
      split
      · exact cost.symm
      · simp
    · simp [a', b]

/-- Each window has a uniform range of relevant cells. -/
theorem range {δ : ℝ} (hδ : 0 < δ) (z A B : ℝ) : ∃ K : ℕ, 0 < K ∧
    (∀ f ∈ Ico 0 δ, -(K : ℤ) ≤ edge δ z A f ∧ edge δ z B f ≤ K) ∧
    ∀ r, cell δ z r < -K ∨ K ≤ cell δ z r → r < A ∨ B ≤ r := by
  obtain ⟨K1, h1⟩ := exists_nat_gt (-((A - z) / δ - 1))
  obtain ⟨K2, h2⟩ := exists_nat_gt ((B - z) / δ)
  have e1 : A - z = (A - z) / δ * δ := by field_simp
  have e2 : B - z = (B - z) / δ * δ := by field_simp
  have lower (k : ℤ) (h : k ≤ -((K1 : ℤ) + K2 + 1)) : ∀ f ∈ Ico 0 δ, f + (z + k * δ) < A := by
    intro f hf
    have h' : (k : ℝ) ≤ -((K1 : ℝ) + K2 + 1) := by exact_mod_cast h
    have : (k : ℝ) * δ ≤ ((A - z) / δ - 1) * δ :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ K2 := K2.cast_nonneg; linarith) hδ.le
    linarith [hf.2]
  have upper (k : ℤ) (h : (K1 : ℤ) + K2 + 1 ≤ k) : ∀ f ∈ Ico 0 δ, B ≤ f + (z + k * δ) := by
    intro f hf
    have h' : (K1 : ℝ) + K2 + 1 ≤ k := by exact_mod_cast h
    have : (B - z) / δ * δ ≤ (k : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ K1 := K1.cast_nonneg; linarith) hδ.le
    linarith [hf.1]
  refine ⟨K1 + K2 + 1, Nat.succ_pos _, fun f hf => ⟨?_, ?_⟩, fun r hr => ?_⟩
  · have := (edgeLt hδ z A f (-((K1 : ℤ) + K2 + 1))).mpr (lower _ le_rfl f hf)
    push_cast
    exact this.le
  · have := (edgeLt hδ z B f ((K1 : ℤ) + K2 + 1)).not.mpr (not_lt.mpr (upper _ le_rfl f hf))
    push_cast
    exact not_lt.mp this
  · push_cast at hr
    rw [← phaseAdd δ z r]
    rcases hr with hr | hr
    · exact .inl (lower _ hr.le _ (phaseMem hδ z r))
    · exact .inr (upper _ hr _ (phaseMem hδ z r))

/-- The affine reference value spread over the window. -/
def level0 (δ z A B lo hi c : ℝ) : ℝ → ℝ := fun r =>
  (Ico A z).indicator (fun _ => lo) r + (Ico z B).indicator (fun _ => hi) r +
    (Ico z (z + δ)).indicator (fun _ => c) r

theorem referenceIntegral {δ z A B : ℝ} (hδ : 0 < δ) (hA : A ≤ z) (hB : z ≤ B) (lo hi c : ℝ) :
    Integrable (level0 δ z A B lo hi c) ∧
      ∫ r, level0 δ z A B lo hi c r = (z - A) * lo + (B - z) * hi + δ * c := by
  have i (a b x : ℝ) : Integrable ((Ico a b).indicator fun _ : ℝ => x) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const measure_Ico_lt_top.ne)
  have v (a b x : ℝ) (h : a ≤ b) : ∫ r, (Ico a b).indicator (fun _ : ℝ => x) r = (b - a) * x := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le h]
  refine ⟨((i _ _ _).add (i _ _ _)).add (i _ _ _), ?_⟩
  unfold level0
  have s1 := integral_add ((i A z lo).add (i z B hi)) (i z (z + δ) c)
  have s2 := integral_add (i A z lo) (i z B hi)
  simp only [Pi.add_apply] at s1
  rw [s1, s2, v _ _ _ hA, v _ _ _ hB, v _ _ _ (by linarith)]
  ring

/-- At each phase the reference adds up to the integer affine value. -/
theorem referenceSlice {δ z A B : ℝ} (hδ : 0 < δ) {f : ℝ} (hf : f ∈ Ico 0 δ) (lo hi c : ℚ)
    {K : ℕ} (hK : 0 < K) (kA : -(K : ℤ) ≤ edge δ z A f) (kB : edge δ z B f ≤ K)
    (hA : edge δ z A f ≤ 0) (hB : 0 ≤ edge δ z B f) :
    ∑ k ∈ Finset.Ico (-(K : ℤ)) K, level0 δ z A B lo hi c (f + (z + k * δ)) =
      ((-(edge δ z A f : ℚ) * lo + edge δ z B f * hi + c : ℚ) : ℝ) := by
  have at0 (k : ℤ) : f + (z + k * δ) < z ↔ k < 0 := by
    have := (cellLe hδ z (f + (z + k * δ)) 0).not
    rw [cellAt hδ z hf] at this
    simpa using this
  have at1 (k : ℤ) : f + (z + k * δ) < z + δ ↔ k < 1 := by
    have := (cellLe hδ z (f + (z + k * δ)) 1).not
    rw [cellAt hδ z hf] at this
    simpa using this
  have val (k : ℤ) : level0 δ z A B lo hi c (f + (z + k * δ)) =
      ((rho (edge δ z A f) (edge δ z B f) lo hi k + if k = 0 then c else 0 : ℚ) : ℝ) := by
    unfold level0 rho
    simp only [indicator, mem_Ico, ← not_lt, at0, at1, ← edgeLt hδ]
    have : (¬ k < 0 ∧ k < 1) ↔ k = 0 := by omega
    simp only [this]
    push_cast
    split_ifs <;> simp
  simp only [val]
  rw [← Rat.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
    ← (rhoSum hA hB lo hi).tsum_eq, sumOut (-(K : ℤ)) K]
  intro k hk
  unfold rho
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

end DynamicFlows
end
end
