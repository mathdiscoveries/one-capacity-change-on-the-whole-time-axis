/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Middle

/-! A cut of nearly static cost on an integer window that extends far enough on
both sides splits, in two quiet stretches, into an opening layer, a middle
transition and a closing layer. The three parts can also be reassembled at no
cost. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

/-- Paths of a window with integer ends. Outside it nothing is charged. -/
def Net.framed (N : Net) (A B : ℤ) (X : Path N) : Prop :=
  (∀ k < A, X k = ∅) ∧ (∀ k ≥ B, X k = Finset.univ) ∧
    ∀ k, A ≤ k → k < B → N.admissible (X k)

def Net.total (N : Net) (D : Fin N.m → ℕ) (X : Path N) : ℚ := ∑' k, N.actual D X k

theorem fluxEmpty (p : ℚ) {X : Path N} {k : ℤ} (h : X k = ∅) : N.flux D p X k = 0 := by
  simp [Net.flux, h]

theorem fluxFull (p : ℚ) {X : Path N} {k : ℤ} (h : ∀ e, X (k + D e) = Finset.univ) :
    N.flux D p X k = 0 := by
  simp [Net.flux, h]

theorem rateEmpty (p : ℚ) : N.atRate p ∅ = 0 := by simp [Net.atRate]
theorem rateFull (p : ℚ) : N.atRate p Finset.univ = 0 := by simp [Net.atRate]

theorem framedZero {A B : ℤ} {X : Path N} (h : N.framed A B X) (p : ℚ) (k : ℤ)
    (hk : k < A ∨ B ≤ k) : N.flux D p X k = 0 := by
  rcases hk with hk | hk
  · exact fluxEmpty p (h.1 k hk)
  · exact fluxFull p fun e => h.2.1 _ (by omega)

theorem totalSummable {A B : ℤ} {X : Path N} (h : N.framed A B X) :
    Summable (N.actual D X) :=
  summableOut A B fun k hk => framedZero h _ k hk

theorem totalSplit {A B : ℤ} {X : Path N} (h : N.framed A B X) (hA : A ≤ 0) (hB : 0 ≤ B) :
    N.total D X = ∑ k ∈ Finset.Ico A 0, N.flux D (N.cap N.changed) X k +
      ∑ k ∈ Finset.Ico 0 B, N.flux D N.newCap X k := by
  change ∑' k, N.flux D (N.epoch k) X k = _
  rw [sumOut A B fun k hk => framedZero h _ k hk, ← Finset.Ico_union_Ico_eq_Ico hA hB,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_)
    (Finset.sum_congr rfl fun k hk => ?_) <;> rw [Finset.mem_Ico] at hk <;>
    unfold Net.epoch
  · rw [ite_eq_left hk.2]
  · rw [ite_eq_right (by omega)]

/-- The static cost of the two epochs inside a window. -/
def rho (A B : ℤ) (lo hi : ℚ) (k : ℤ) : ℚ :=
  (if A ≤ k ∧ k < 0 then lo else 0) + if 0 ≤ k ∧ k < B then hi else 0

theorem blockSum (a b : ℤ) (h : a ≤ b) (c : ℚ) :
    HasSum (fun k : ℤ => if a ≤ k ∧ k < b then c else 0) (((b : ℚ) - a) * c) := by
  have e : ((b : ℚ) - a) * c = ∑ k ∈ Finset.Ico a b, if a ≤ k ∧ k < b then c else 0 := by
    rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_Ico.mp hk), Finset.sum_const,
      Int.card_Ico, nsmul_eq_mul]
    congr 1
    have : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right fun z => hk ?_
  exact Finset.mem_Ico.mpr z

theorem rhoSum {A B : ℤ} (hA : A ≤ 0) (hB : 0 ≤ B) (lo hi : ℚ) :
    HasSum (rho A B lo hi) (-(A : ℚ) * lo + B * hi) := by
  have := (blockSum A 0 hA lo).add (blockSum 0 B hB hi)
  rw [show -(A : ℚ) * lo = (((0 : ℤ) : ℚ) - A) * lo by push_cast; ring,
    show (B : ℚ) * hi = ((B : ℚ) - ((0 : ℤ) : ℚ)) * hi by push_cast; ring]
  exact this

theorem sumAs {f g : ℤ → ℚ} {a : ℚ} (h : ∀ k, f k = g k) (s : HasSum g a) : HasSum f a :=
  (funext h : f = g) ▸ s

/-- Bookkeeping of the three parts of a window. -/
theorem accounts {lo hi : ℚ} {L H : SourceSide N}
    (vL : N.atRate (N.cap N.changed) L = lo) (vH : N.atRate N.newCap H = hi)
    {A B : ℤ} (hA : A ≤ 0) (hB : 0 ≤ B) {M : ℕ} (hM : ∀ e, D e ≤ M) (pM : 0 < M)
    {Y T Z : Path N} (gY : goes Y ∅ L) (gT : goes T L H) (gZ : goes Z H Finset.univ)
    (cY : ∀ k ≥ 0, Y (k - A) = L) (cZ : ∀ k < (M : ℤ), Z (k - B) = H) :
    HasSum (fun k => N.flux D (N.epoch k) (fun j => Y (j - A)) k + N.actual D T k +
        N.flux D (N.epoch k) (fun j => Z (j - B)) k - N.atRate (N.epoch k) L -
        N.atRate (N.epoch k) H)
      (N.excess D (N.cap N.changed) ∅ L Y + N.middle D lo hi T +
        N.excess D N.newCap H Finset.univ Z + (-(A : ℚ) * lo + B * hi)) := by
  have sY := (Equiv.subRight A).hasSum_iff.mpr (excessSummable (D := D) (N.cap N.changed) gY).hasSum
  have sZ := (Equiv.subRight B).hasSum_iff.mpr (excessSummable (D := D) N.newCap gZ).hasSum
  have sT := (actualSummable (D := D) gT).hasSum
  rw [vL, vH] at sT
  have all := ((sY.add sT).add sZ).add (rhoSum hA hB lo hi)
  refine sumAs (fun k => ?_) all
  have shY : N.flux D (N.cap N.changed) (fun j => Y (j - A)) k =
      N.flux D (N.cap N.changed) Y (k - A) :=
    fluxShift _ _ _ _
  have shZ : N.flux D N.newCap (fun j => Z (j - B)) k = N.flux D N.newCap Z (k - B) :=
    fluxShift _ _ _ _
  simp only [Function.comp_apply, Equiv.subRight_apply, ← shY, ← shZ, Net.base, rateEmpty,
    rateFull, vL, vH, rho, step, Net.epoch]
  by_cases h : k < 0
  · have eZ (p : ℚ) : N.flux D p (fun j => Z (j - B)) k = N.atRate p H :=
      fluxStatic p (cZ k (by omega)) fun e => cZ _ (by have := hM e; omega)
    have z1 : ¬ (0 : ℤ) ≤ k := by omega
    have z2 : k - B < 0 := by omega
    by_cases g : A ≤ k
    · have z3 : ¬ k - A < 0 := by omega
      simp only [h, g, eZ, vL, vH, z1, z2, z3, and_self, false_and, ite_true, ite_false]
      ring
    · have z3 : k - A < 0 := by omega
      simp only [h, g, eZ, vL, vH, z1, z2, z3, false_and, ite_true, ite_false]
      ring
  · have eY (p : ℚ) : N.flux D p (fun j => Y (j - A)) k = N.atRate p L :=
      fluxStatic p (cY k (by omega)) fun e => cY _ (by omega)
    have z1 : (0 : ℤ) ≤ k := by omega
    have z2 : ¬ k - A < 0 := by omega
    by_cases g : k < B
    · have z3 : k - B < 0 := by omega
      simp only [h, g, eY, vL, vH, z1, z2, z3, and_self, and_false, ite_true, ite_false]
      ring
    · have z3 : ¬ k - B < 0 := by omega
      simp only [h, g, eY, vL, vH, z1, z2, z3, and_false, ite_false]
      ring

/-- Splitting at a stretch where the path contains S. -/
theorem seamLeft {p : ℚ} (hp : 0 ≤ p) {M : ℕ} (hM : ∀ e, D e ≤ M) (X : Path N)
    (S : SourceSide N) (u : ℤ) (block : ∀ k, u ≤ k → k < u + M → S ⊆ X k) (k : ℤ) :
    N.flux D p (fun j => if j < u then X j ∩ S else S) k +
      N.flux D p (fun j => if j < u then X j ∪ S else X j) k ≤
        N.flux D p X k + N.atRate p S := by
  by_cases h : k < u
  · have sub := fluxSubmodular (D := D) hp X (fun _ => S) k
    rw [fluxConst] at sub
    refine le_trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)) sub
    · refine fluxCongr p (by simp [h]) fun e => ?_
      by_cases g : k + (D e : ℤ) < u
      · simp [g]
      · simp only [g, ite_false]
        exact (Finset.inter_eq_right.mpr
          (block _ (by omega) (by have := hM e; omega))).symm
    · refine fluxCongr p (by simp [h]) fun e => ?_
      by_cases g : k + (D e : ℤ) < u
      · simp [g]
      · simp only [g, ite_false]
        exact (Finset.union_eq_left.mpr
          (block _ (by omega) (by have := hM e; omega))).symm
  · rw [add_comm]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · refine fluxCongr p (by simp [h]) fun e => ?_
      simp [show ¬ k + (D e : ℤ) < u by omega]
    · refine fluxStatic p (by simp [h]) fun e => ?_
      simp [show ¬ k + (D e : ℤ) < u by omega]

/-- Splitting at a stretch where the path is contained in S. -/
theorem seamRight {p : ℚ} (hp : 0 ≤ p) {M : ℕ} (hM : ∀ e, D e ≤ M) (X : Path N)
    (S : SourceSide N) (v : ℤ) (block : ∀ k, v ≤ k → k < v + M → X k ⊆ S) (k : ℤ) :
    N.flux D p (fun j => if j < v then X j else X j ∩ S) k +
      N.flux D p (fun j => if j < v then S else X j ∪ S) k ≤
        N.flux D p X k + N.atRate p S := by
  by_cases h : k < v
  · refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · refine fluxCongr p (by simp [h]) fun e => ?_
      by_cases g : k + (D e : ℤ) < v
      · simp [g]
      · simp only [g, ite_false]
        exact Finset.inter_eq_left.mpr (block _ (by omega) (by have := hM e; omega))
    · refine fluxStatic p (by simp [h]) fun e => ?_
      by_cases g : k + (D e : ℤ) < v
      · simp [g]
      · simp only [g, ite_false]
        exact Finset.union_eq_right.mpr (block _ (by omega) (by have := hM e; omega))
  · have sub := fluxSubmodular (D := D) hp X (fun _ => S) k
    rw [fluxConst] at sub
    refine le_trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)) sub
    · refine fluxCongr p (by simp [h]) fun e => ?_
      simp [show ¬ k + (D e : ℤ) < v by omega]
    · refine fluxCongr p (by simp [h]) fun e => ?_
      simp [show ¬ k + (D e : ℤ) < v by omega]

/-- Admissible opening layers, starting at time zero. -/
def Net.opening (N : Net) (L : SourceSide N) (Y : Path N) : Prop :=
  goes Y ∅ L ∧ (∀ k < 0, Y k = ∅) ∧ ∀ k ≥ 0, N.s ∈ Y k ∧ Y k ⊆ L

/-- Admissible closing layers, ending at time zero. -/
def Net.closing (N : Net) (H : SourceSide N) (Z : Path N) : Prop :=
  goes Z H Finset.univ ∧ (∀ k < 0, H ⊆ Z k ∧ N.t ∉ Z k) ∧ ∀ k ≥ 0, Z k = Finset.univ

variable {q m lo hi : ℚ} {L H : SourceSide N}

/-- Every path whose cost is near the static value, on a window that extends
far enough on both sides, splits into the three parts. -/
theorem splitWindow (b : Balanced N q m lo hi L H) (C : ℚ) :
    ∃ R : ℕ, ∀ A B : ℤ, A ≤ -R → R ≤ B → ∀ X, N.framed A B X →
      N.total D X ≤ -(A : ℚ) * lo + B * hi + C →
      ∃ Y T Z, N.opening L Y ∧ goes T L H ∧ (∀ k, N.admissible (T k)) ∧ N.closing H Z ∧
        N.excess D (N.cap N.changed) ∅ L Y + N.middle D lo hi T +
          N.excess D N.newCap H Finset.univ Z + (-(A : ℚ) * lo + B * hi) ≤ N.total D X := by
  obtain ⟨M, pM, hM⟩ := delayBound D
  have hl := N.capNonneg N.changed
  have hh := N.newNonneg
  have lbL : ∀ S, N.admissible S → lo ≤ N.atRate (N.cap N.changed) S :=
    fun S s => b.valL ▸ b.optL.2 S s
  have lbH : ∀ S, N.admissible S → hi ≤ N.atRate N.newCap S := fun S s => b.valH ▸ b.optH.2 S s
  obtain ⟨T1, q1⟩ := quiet (D := D) hl (fun S => L ⊆ S) lbL
    (fun S s bad => (lbL S s).lt_of_ne fun e => bad (b.least S ⟨s, fun U hu => e ▸ lbL U hu⟩))
    (fun X c c' => by convert badLower X c c' L) (C + N.slack D N.newCap) M pM
  obtain ⟨T2, q2⟩ := quiet (D := D) hh (fun S => S ⊆ H) lbH
    (fun S s bad => (lbH S s).lt_of_ne fun e => bad (b.greatest S ⟨s, fun U hu => e ▸ lbH U hu⟩))
    (fun X c c' => by convert badUpper X c c' H) (C + N.slack D (N.cap N.changed)) M pM
  refine ⟨T1 + T2, fun A B hA hB X fr cheap => ?_⟩
  push_cast at hA hB
  have A0 : A ≤ 0 := by omega
  have B0 : 0 ≤ B := by omega
  have okA : ∀ k ∈ Finset.Ico A 0, N.admissible (X k) := fun k hk => by
    rw [Finset.mem_Ico] at hk; exact fr.2.2 k hk.1 (by omega)
  have okB : ∀ k ∈ Finset.Ico 0 B, N.admissible (X k) := fun k hk => by
    rw [Finset.mem_Ico] at hk; exact fr.2.2 k (by omega) hk.2
  have sp := totalSplit (D := D) fr A0 B0
  have s1 := intervalSum (D := D) hl lbL A0 okA
  have s2 := intervalSum (D := D) hh lbH B0 okB
  push_cast at s1 s2
  obtain ⟨u, u1, u2, hu⟩ := q1 X A 0 (by omega) okA (by push_cast; linarith)
  obtain ⟨v, v1, v2, hv⟩ := q2 X 0 B (by omega) okB (by push_cast; linarith)
  let Y0 : Path N := fun j => if j < u then X j ∩ L else L
  let W : Path N := fun j => if j < u then X j ∪ L else X j
  let T : Path N := fun j => if j < v then W j else W j ∩ H
  let Z0 : Path N := fun j => if j < v then H else W j ∪ H
  have Wv : ∀ k ≥ u, W k = X k := fun k hk => by simp [W, hk.not_gt]
  have okW : ∀ k < B, N.admissible (W k) := by
    intro k hk
    unfold W
    split
    · rename_i h
      by_cases g : k < A
      · rw [fr.1 k g, Finset.empty_union]; exact b.optL.1
      · exact admissibleJoin N (fr.2.2 k (by omega) hk) b.optL.1
    · exact fr.2.2 k (by omega) hk
  have r1 (k : ℤ) := seamLeft (D := D) (epochNonneg N k) hM X L u hu k
  have r2 (k : ℤ) := seamRight (D := D) (epochNonneg N k) hM W H v
    (fun j h1 h2 => by rw [Wv j (by omega)]; exact hv j h1 h2) k
  have op : N.opening L fun k => Y0 (k + A) := by
    refine ⟨⟨0, u - A, fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
    · simp [Y0, show k + A < u by omega, fr.1 (k + A) (by omega)]
    · simp [Y0, show ¬ k + A < u by omega]
    · simp [Y0, show k + A < u by omega, fr.1 (k + A) (by omega)]
    · by_cases g : k + A < u
      · have a := fr.2.2 (k + A) (by omega) (by omega)
        simp only [Y0, g, ite_true, Finset.mem_inter]
        exact ⟨⟨a.1, b.optL.1.1⟩, Finset.inter_subset_right⟩
      · simp only [Y0, g, ite_false]
        exact ⟨b.optL.1.1, subset_rfl⟩
  have cl : N.closing H fun k => Z0 (k + B) := by
    refine ⟨⟨v - B, 0, fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
    · simp [Z0, show k + B < v by omega]
    · simp [Z0, show ¬ k + B < v by omega, Wv (k + B) (by omega), fr.2.1 (k + B) (by omega)]
    · by_cases g : k + B < v
      · simp only [Z0, g, ite_true]
        exact ⟨subset_rfl, b.optH.1.2⟩
      · simp only [Z0, g, ite_false]
        exact ⟨Finset.subset_union_right, (admissibleJoin N (okW _ (by omega)) b.optH.1).2⟩
    · simp [Z0, show ¬ k + B < v by omega, Wv (k + B) (by omega), fr.2.1 (k + B) (by omega)]
  have gT : goes T L H := by
    refine ⟨A, B, fun k hk => ?_, fun k hk => ?_⟩
    · simp [T, W, show k < v by omega, show k < u by omega, fr.1 k hk]
    · simp [T, show ¬ k < v by omega, Wv k (by omega), fr.2.1 k hk]
  have okT : ∀ k, N.admissible (T k) := by
    intro k
    unfold T
    split
    · exact okW k (by omega)
    · by_cases g : k < B
      · exact admissibleMeet N (okW k g) b.optH.1
      · rw [Wv k (by omega), fr.2.1 k (by omega), Finset.univ_inter]
        exact b.optH.1
  have acc := accounts (D := D) b.valL b.valH A0 B0 hM pM op.1 gT cl.1
    (fun k hk => by simp [Y0, show ¬ k < u by omega])
    (fun k hk => by
      simp only [sub_add_cancel, Z0]
      split
      · rfl
      · rw [Wv k (by omega)]
        exact Finset.union_eq_right.mpr (hv k (by omega) (by omega)))
  refine ⟨_, T, _, op, gT, okT, cl, hasSum_le (fun k => ?_) acc (totalSummable fr).hasSum⟩
  simp only [sub_add_cancel]
  have x1 := r1 k
  have x2 := r2 k
  unfold Net.actual
  change N.flux D (N.epoch k) Y0 k + N.flux D (N.epoch k) W k ≤ _ at x1
  change N.flux D (N.epoch k) T k + N.flux D (N.epoch k) Z0 k ≤ _ at x2
  change N.flux D (N.epoch k) Y0 k + _ + N.flux D (N.epoch k) Z0 k - _ - _ ≤ _
  linarith

/-- The three parts can be joined on every window that extends far enough on
both sides, keeping the middle part on any prescribed observation interval. -/
theorem joinWindow (vL : N.atRate (N.cap N.changed) L = lo) (vH : N.atRate N.newCap H = hi)
    (aL : N.admissible L) (aH : N.admissible H) {Y T Z : Path N}
    (op : N.opening L Y) (gT : goes T L H) (okT : ∀ k, N.admissible (T k))
    (cl : N.closing H Z) (a c : ℤ) :
    ∃ R : ℕ, ∀ A B : ℤ, A ≤ -R → R ≤ B → ∃ W, N.framed A B W ∧
      (∀ k, a ≤ k → k < c → W k = T k) ∧
      N.total D W = N.excess D (N.cap N.changed) ∅ L Y + N.middle D lo hi T +
          N.excess D N.newCap H Finset.univ Z + (-(A : ℚ) * lo + B * hi) := by
  obtain ⟨M, pM, hM⟩ := delayBound D
  have ⟨_, h1, _, e1⟩ := op.1
  have ⟨l2, h2, e2, e2'⟩ := gT
  have ⟨l3, _, e3, _⟩ := cl.1
  let u := min (min l2 0) a - M
  let v := max (max h2 0) c
  refine ⟨(h1 - u).toNat + (v + M - l3).toNat + (-u).toNat + (v + M).toNat, fun A B hA hB => ?_⟩
  have a1 : A + h1 ≤ u := by omega
  have a2 : v + M ≤ B + l3 := by omega
  have a3 : A ≤ u := by omega
  have a4 : v + M ≤ B := by omega
  have cY : ∀ k ≥ u, Y (k - A) = L := fun k hk => e1 _ (by omega)
  have cZ : ∀ k < v + M, Z (k - B) = H := fun k hk => e3 _ (by omega)
  let I := glue v T fun j => Z (j - B)
  let W := glue u (fun j => Y (j - A)) I
  have cI : ∀ k < u + M, I k = L := fun k hk => by
    simp only [I, glue, show k < v by omega, ite_true]
    exact e2 k (by omega)
  refine ⟨W, ⟨fun k hk => ?_, fun k hk => ?_, fun k hk hk' => ?_⟩, fun k hk hk' => ?_, ?_⟩
  · simp only [W, glue, show k < u by omega, ite_true]
    exact op.2.1 _ (by omega)
  · simp only [W, I, glue, show ¬ k < u by omega, show ¬ k < v by omega, ite_false]
    exact cl.2.2 _ (by omega)
  · by_cases g : k < u
    · simp only [W, glue, g, ite_true]
      have := op.2.2 (k - A) (by omega)
      exact ⟨this.1, fun z => aL.2 (this.2 z)⟩
    · by_cases g' : k < v
      · simp only [W, I, glue, g, g', ite_true, ite_false]
        exact okT k
      · simp only [W, I, glue, g, g', ite_false]
        have := cl.2.1 (k - B) (by omega)
        exact ⟨this.1 aH.1, this.2⟩
  · simp only [W, I, glue, show ¬ k < u by omega, show k < v by omega, ite_true, ite_false]
  · refine (sumAs (fun k => ?_) (accounts (D := D) vL vH (by omega) (by omega) hM pM
      op.1 gT cl.1 (fun k hk => cY k (by omega)) fun k hk => cZ k (by omega))).tsum_eq
    unfold Net.actual
    rw [fluxGlue _ hM cY cI, fluxGlue _ hM (fun k hk => e2' k (by omega)) cZ]
    ring

end DynamicFlows
end
end
