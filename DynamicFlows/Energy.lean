/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Pins

/-! The four transition problems have explicit piecewise-linear objectives.
The excess of a sorted transition is a weighted sum of linear terms in single
switch times and positive parts of shifted time differences, with one integer
variable per moving vertex. Closing long gaps between switch times never raises
the objective, so optimal integer times exist in a fixed box. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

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

/-- Occupation count of one arc against its two static values. -/
theorem arcCount (p : ℤ → Prop) (x y : Prop) (K : ℕ) (a b : ℤ) (ha : -(K : ℤ) ≤ a) (hb : b ≤ K)
    (hab : a ≤ b) (near : ∀ k, -(K : ℤ) ≤ k → k < K → (p k ↔ a ≤ k ∧ k < b))
    (left : ∀ k < -(K : ℤ), (p k ↔ x)) (right : ∀ k ≥ (K : ℤ), (p k ↔ y)) :
    (Summable fun k : ℤ => bit (p k) - bit (if k < 0 then x else y)) ∧
      ∑' k : ℤ, (bit (p k) - bit (if k < 0 then x else y)) =
        (b - a : ℤ) - K * (bit x + bit y) := by
  have zero (k : ℤ) (hk : k < -(K : ℤ) ∨ (K : ℤ) ≤ k) :
      bit (p k) - bit (if k < 0 then x else y) = 0 := by
    rcases hk with hk | hk
    · rw [ite_eq_left (by omega : k < 0), propext (left k hk), sub_self]
    · rw [ite_eq_right (by omega : ¬ k < 0), propext (right k hk), sub_self]
  refine ⟨summableOut _ _ zero, ?_⟩
  rw [sumOut _ _ zero, Finset.sum_sub_distrib]
  have e1 : ∑ k ∈ Finset.Ico (-(K : ℤ)) K, bit (p k) = (b - a : ℤ) := by
    rw [bitSum]
    have : (Finset.Ico (-(K : ℤ)) K).filter p = Finset.Ico a b := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h, h'⟩, z⟩
        exact (near k h h').mp z
      · rintro ⟨h, h'⟩
        exact ⟨⟨by omega, by omega⟩, (near k (by omega) (by omega)).mpr ⟨h, h'⟩⟩
    rw [this, Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have e2 : ∑ k ∈ Finset.Ico (-(K : ℤ)) K, bit (if k < 0 then x else y) =
      K * (bit x + bit y) := by
    rw [← Finset.Ico_union_Ico_eq_Ico (by omega : -(K : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ K),
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    rw [Finset.sum_congr rfl (g := fun _ => bit x) fun k hk => by
        rw [ite_eq_left (Finset.mem_Ico.mp hk).2],
      Finset.sum_congr rfl (s₁ := Finset.Ico (0 : ℤ) K) (g := fun _ => bit y) fun k hk => by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hk).1)]]
    simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    have a1 : (0 - -(K : ℤ)).toNat = K := by omega
    have a2 : ((K : ℤ) - 0).toNat = K := by omega
    rw [a1, a2]
    ring
  rw [e1, e2]

/-- Excess as a sum of arc counts. -/
theorem excessArcs (p : ℚ) (R S : SourceSide N) (X : Path N) (v : Fin N.m → ℤ)
    (h : ∀ e, (Summable fun k : ℤ => bit (N.src e ∈ X k ∧ N.dst e ∉ X (k + D e)) -
        bit (if k < 0 then N.src e ∈ R ∧ N.dst e ∉ R else N.src e ∈ S ∧ N.dst e ∉ S)) ∧
      ∑' k : ℤ, (bit (N.src e ∈ X k ∧ N.dst e ∉ X (k + D e)) -
        bit (if k < 0 then N.src e ∈ R ∧ N.dst e ∉ R else N.src e ∈ S ∧ N.dst e ∉ S)) =
          (v e : ℚ)) :
    N.excess D p R S X = ∑ e, N.weight p e * (v e : ℚ) := by
  unfold Net.excess
  have term (k : ℤ) : N.flux D p X k - N.base p R S k = ∑ e, N.weight p e *
      (bit (N.src e ∈ X k ∧ N.dst e ∉ X (k + D e)) -
        bit (if k < 0 then N.src e ∈ R ∧ N.dst e ∉ R else N.src e ∈ S ∧ N.dst e ∉ S)) := by
    have stat (T : SourceSide N) : N.atRate p T =
        ∑ e, N.weight p e * bit (N.src e ∈ T ∧ N.dst e ∉ T) := by
      rw [← fluxConst (D := D) p T k, fluxBits]
    rw [fluxBits]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    unfold Net.base
    by_cases z : k < 0
    · simp only [z, ite_true, stat]
    · simp only [z, ite_false, stat]
  simp only [term]
  rw [Summable.tsum_finsetSum fun e _ => (h e).1.mul_left _]
  exact Finset.sum_congr rfl fun e _ => by rw [tsum_mul_left, (h e).2]

/-- Objective of a rising transition from `R` to `S`, where `R ⊆ S`. -/
theorem excessRise (p : ℚ) {R S : SourceSide N} (sub : R ⊆ S) (t : Fin N.n → ℤ) :
    N.excess D p R S (rise R S t) = N.form p (fun e => D e) R S t := by
  obtain ⟨C, _, hC⟩ := timesBound t
  obtain ⟨M, _, hM⟩ := delayBound D
  refine excessArcs p R S _ _ fun e => ?_
  have hi := hC (N.src e)
  have hj := hC (N.dst e)
  have hd := hM e
  have si := @sub (N.src e)
  have sj := @sub (N.dst e)
  simp only [memRise]
  unfold arcForm
  generalize N.src e = i at *
  generalize N.dst e = j at *
  have key (a b : ℤ) (ha : -((C + M : ℕ) : ℤ) ≤ a) (hb : b ≤ (C + M : ℕ)) (hab : a ≤ b) near left right :=
    arcCount (fun k => (i ∈ R ∨ i ∈ S ∧ t i ≤ k) ∧ ¬(j ∈ R ∨ j ∈ S ∧ t j ≤ k + D e))
      (i ∈ R ∧ j ∉ R) (i ∈ S ∧ j ∉ S) (C + M) a b ha hb hab near left right
  by_cases iR : i ∈ R
  · have iS := si iR
    by_cases jR : j ∈ R
    · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl (by simp [jR] <;> intros <;> omega) (by simp [jR] <;> intros <;> omega)
        (by simp [jR, sj jR] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, jR, sj jR, bit]
    by_cases jS : j ∈ S
    · obtain ⟨u, w⟩ := key (-((C + M : ℕ) : ℤ)) (t j - D e) le_rfl (by omega) (by omega)
        (by simp [iR, jR, jS] <;> intros <;> omega) (by simp [iR, jR, jS] <;> intros <;> omega) (by simp [iR, jR, jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, jR, jS, bit]
      ring
    · obtain ⟨u, w⟩ := key (-((C + M : ℕ) : ℤ)) (C + M : ℕ) le_rfl le_rfl (by omega)
        (by simp [iR, jR, jS] <;> intros <;> omega) (by simp [iR, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, iS, jR, jS, bit]
      ring
  by_cases iS : i ∈ S
  · by_cases jR : j ∈ R
    · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl (by simp [jR] <;> intros <;> omega) (by simp [jR] <;> intros <;> omega)
        (by simp [jR, sj jR] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, iS, jR, sj jR, bit]
    by_cases jS : j ∈ S
    · rcases le_total (t i) (t j - D e) with le | le
      · obtain ⟨u, w⟩ := key (t i) (t j - D e) (by omega) (by omega) le
          (by simp [iR, iS, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
          (by simp [iR, iS, jR, jS] <;> intros <;> omega)
        refine ⟨u, w.trans ?_⟩
        rw [ite_eq_right iR, ite_eq_left iS, ite_eq_right jR, ite_eq_left jS,
          max_eq_right (by omega)]
        simp [iR, jS, bit]
        ring
      · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl
          (by simp [iR, iS, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
          (by simp [iR, iS, jR, jS] <;> intros <;> omega)
        refine ⟨u, w.trans ?_⟩
        rw [ite_eq_right iR, ite_eq_left iS, ite_eq_right jR, ite_eq_left jS,
          max_eq_left (by omega)]
        simp [iR, jS, bit]
    · obtain ⟨u, w⟩ := key (t i) (C + M : ℕ) (by omega) le_rfl (by omega)
        (by simp [iR, iS, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
        (by simp [iR, iS, jR, jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, iS, jR, jS, bit]
      try ring
  · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl (by simp [iR, iS] <;> intros <;> omega)
      (by simp [iR, iS] <;> intros <;> omega) (by simp [iR, iS] <;> intros <;> omega)
    refine ⟨u, w.trans ?_⟩
    simp [iR, iS, bit]

/-- Objective of a falling transition from `R` to `S`, where `S ⊆ R`: a rising
one with negated times and delays. -/
theorem excessFall (p : ℚ) {R S : SourceSide N} (sub : S ⊆ R) (t : Fin N.n → ℤ) :
    N.excess D p R S (fall R S t) = N.form p (fun e => -(D e : ℤ)) S R (fun v => -t v) := by
  obtain ⟨C, _, hC⟩ := timesBound t
  obtain ⟨M, _, hM⟩ := delayBound D
  refine excessArcs p R S _ _ fun e => ?_
  have hi := hC (N.src e)
  have hj := hC (N.dst e)
  have hd := hM e
  have si := @sub (N.src e)
  have sj := @sub (N.dst e)
  simp only [memFall]
  unfold arcForm
  generalize N.src e = i at *
  generalize N.dst e = j at *
  have key (a b : ℤ) (ha : -((C + M : ℕ) : ℤ) ≤ a) (hb : b ≤ (C + M : ℕ)) (hab : a ≤ b) near left right :=
    arcCount (fun k => (i ∈ S ∨ i ∈ R ∧ k < t i) ∧ ¬(j ∈ S ∨ j ∈ R ∧ k + D e < t j))
      (i ∈ R ∧ j ∉ R) (i ∈ S ∧ j ∉ S) (C + M) a b ha hb hab near left right
  by_cases iS : i ∈ S
  · have iR := si iS
    by_cases jS : j ∈ S
    · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl (by simp [jS] <;> intros <;> omega)
        (by simp [jS, sj jS] <;> intros <;> omega) (by simp [jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iS, jS, sj jS, bit]
    by_cases jR : j ∈ R
    · obtain ⟨u, w⟩ := key (t j - D e) (C + M : ℕ) (by omega) le_rfl (by omega)
        (by simp [iS, jR, jS] <;> intros <;> omega) (by simp [iS, jR, jS] <;> intros <;> omega) (by simp [iS, jR, jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iS, jR, jS, bit]
      ring
    · obtain ⟨u, w⟩ := key (-((C + M : ℕ) : ℤ)) (C + M : ℕ) le_rfl le_rfl (by omega)
        (by simp [iS, jR, jS] <;> intros <;> omega) (by simp [iS, iR, jR, jS] <;> intros <;> omega) (by simp [iS, jR, jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iS, iR, jR, jS, bit]
      ring
  by_cases iR : i ∈ R
  · by_cases jS : j ∈ S
    · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl (by simp [jS] <;> intros <;> omega)
        (by simp [jS, sj jS] <;> intros <;> omega) (by simp [jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, iS, jS, sj jS, bit]
    by_cases jR : j ∈ R
    · rcases le_total (t j - D e) (t i) with le | le
      · obtain ⟨u, w⟩ := key (t j - D e) (t i) (by omega) (by omega) le
          (by simp [iR, iS, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
          (by simp [iR, iS, jR, jS] <;> intros <;> omega)
        refine ⟨u, w.trans ?_⟩
        rw [ite_eq_right iS, ite_eq_left iR, ite_eq_right jS, ite_eq_left jR,
          max_eq_right (by dsimp only; omega)]
        simp [iS, jR, bit]
        ring
      · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl
          (by simp [iR, iS, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
          (by simp [iR, iS, jR, jS] <;> intros <;> omega)
        refine ⟨u, w.trans ?_⟩
        rw [ite_eq_right iS, ite_eq_left iR, ite_eq_right jS, ite_eq_left jR,
          max_eq_left (by dsimp only; omega)]
        simp [iS, jR, bit]
    · obtain ⟨u, w⟩ := key (-((C + M : ℕ) : ℤ)) (t i) le_rfl (by omega) (by omega)
        (by simp [iR, iS, jR, jS] <;> intros <;> omega) (by simp [iR, iS, jR, jS] <;> intros <;> omega)
        (by simp [iR, iS, jR, jS] <;> intros <;> omega)
      refine ⟨u, w.trans ?_⟩
      simp [iR, iS, jR, jS, bit]
      try ring
  · obtain ⟨u, w⟩ := key 0 0 (by omega) (by omega) le_rfl (by simp [iR, iS] <;> intros <;> omega)
      (by simp [iR, iS] <;> intros <;> omega) (by simp [iR, iS] <;> intros <;> omega)
    refine ⟨u, w.trans ?_⟩
    simp [iR, iS, bit]

/-! ### Long gaps can be closed -/

/-- Only the times of moving vertices matter. -/
theorem formCongr (p : ℚ) (d : Fin N.m → ℤ) {A B : SourceSide N} {t u : Fin N.n → ℤ}
    (h : ∀ v ∈ B, v ∉ A → t v = u v) : N.form p d A B t = N.form p d A B u := by
  refine Finset.sum_congr rfl fun e _ => ?_
  have hi := h (N.src e)
  have hj := h (N.dst e)
  congr 2
  unfold arcForm
  split_ifs <;> simp_all

/-- Neither end of the transition can be improved by moving a set that avoids
the anchor. -/
structure Tight (N : Net) (p : ℚ) (A B : SourceSide N) (a : Fin N.n) : Prop where
  sub : A ⊆ B
  upper : ∀ U ⊆ B, Disjoint U A → a ∉ U → N.atRate p B ≤ N.atRate p (B \ U)
  lower : ∀ U ⊆ B, Disjoint U A → a ∉ U → N.atRate p A ≤ N.atRate p (A ∪ U)

theorem staticBits (p : ℚ) (T : SourceSide N) : N.atRate p T =
    ∑ e, N.weight p e * ((if N.src e ∈ T ∧ N.dst e ∉ T then 1 else 0 : ℤ) : ℚ) := by
  rw [← fluxConst (D := fun _ => 0) p T 0, fluxBits]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold bit
  split_ifs <;> simp

/-- An empty band of width M + 1 above a nonnegative level lies below any
value that exceeds n such bands. -/
theorem emptyBand {n : ℕ} (P : Fin n → Prop) (t : Fin n → ℤ) (M : ℕ) (v : Fin n)
    (hv : n * ((M : ℤ) + 1) < t v) :
    ∃ l : ℤ, 0 ≤ l ∧ l + (M + 1) < t v ∧ ∀ u, P u → t u ≤ l ∨ l + (M + 1) < t u := by
  by_contra bad
  push Not at bad
  have le (c : Fin n) : ((c : ℕ) : ℤ) * ((M : ℤ) + 1) + (M + 1) ≤ n * ((M : ℤ) + 1) := by
    have : ((c : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast c.2
    nlinarith
  have pick (c : Fin n) := bad (((c : ℕ) : ℤ) * ((M : ℤ) + 1)) (by positivity)
    ((le c).trans_lt hv)
  choose f _ low high using pick
  have inj : Function.Injective f := by
    intro c c' h
    have a1 := low c
    have a2 := high c
    have b1 := low c'
    have b2 := high c'
    rw [h] at a1 a2
    have x : ((c : ℕ) : ℤ) < (c' : ℕ) + 1 := by
      have : ((c : ℕ) : ℤ) * ((M : ℤ) + 1) < ((c' : ℕ) + 1) * ((M : ℤ) + 1) := by linarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    have y : ((c' : ℕ) : ℤ) < (c : ℕ) + 1 := by
      have : ((c' : ℕ) : ℤ) * ((M : ℤ) + 1) < ((c : ℕ) + 1) * ((M : ℤ) + 1) := by linarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    exact Fin.ext (by omega)
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj v
  have := high c
  rw [hc] at this
  have := le c
  omega

theorem formStep {p : ℚ} {d : Fin N.m → ℤ} {A B X Y : SourceSide N} {t u : Fin N.n → ℤ}
    (le : N.atRate p X ≤ N.atRate p Y)
    (h : ∀ e, arcForm A B (N.src e) (N.dst e) (d e) u - arcForm A B (N.src e) (N.dst e) (d e) t =
      (if N.src e ∈ X ∧ N.dst e ∉ X then 1 else 0) -
        if N.src e ∈ Y ∧ N.dst e ∉ Y then 1 else 0) :
    N.form p d A B u ≤ N.form p d A B t := by
  rw [staticBits, staticBits] at le
  rw [← sub_nonpos] at le ⊢
  unfold Net.form
  rw [← Finset.sum_sub_distrib] at le ⊢
  refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_) le
  rw [← mul_sub, ← mul_sub, ← Int.cast_sub, h e, Int.cast_sub]

/-- Moving times that lie far above a gap one unit down does not raise the objective. -/
theorem squeezeTop {p : ℚ} {d : Fin N.m → ℤ} {A B : SourceSide N} {a : Fin N.n}
    (h : Tight N p A B a) {M : ℕ} (hd : ∀ e, |d e| ≤ M) (t : Fin N.n → ℤ) (l : ℤ)
    (ha : t a ≤ l) (gap : ∀ u, u ∈ B ∧ u ∉ A → t u ≤ l ∨ l + (M + 1) < t u) :
    N.form p d A B (fun v => if v ∈ B ∧ v ∉ A ∧ l < t v then t v - 1 else t v) ≤
      N.form p d A B t := by
  set U := Finset.univ.filter fun v => v ∈ B ∧ v ∉ A ∧ l < t v with hU
  have mU (v : Fin N.n) : v ∈ U ↔ v ∈ B ∧ v ∉ A ∧ l < t v := by simp [hU]
  refine formStep (X := B) (Y := B \ U) (h.upper U (fun v hv => ((mU v).mp hv).1)
    (Finset.disjoint_left.mpr fun v hv => ((mU v).mp hv).2.1) fun z => ?_) fun e => ?_
  · have := ((mU a).mp z).2.2
    omega
  have gi := gap (N.src e)
  have gj := gap (N.dst e)
  have de := abs_le.mp (hd e)
  have si := @h.sub (N.src e)
  have sj := @h.sub (N.dst e)
  simp only [Finset.mem_sdiff, mU]
  unfold arcForm
  generalize N.src e = i at *
  generalize N.dst e = j at *
  by_cases iA : i ∈ A <;> by_cases iB : i ∈ B <;> by_cases jA : j ∈ A <;> by_cases jB : j ∈ B <;>
    simp only [iA, iB, jA, jB, not_true, not_false_iff, true_and, and_true, false_and, and_false,
      ite_true, ite_false, true_implies, false_implies, sub_self, not_and, not_lt,
      forall_const] at * <;>
    (try omega) <;>
    by_cases ci : l < t i <;> by_cases cj : l < t j <;> simp [ci, cj] <;> omega

/-- The same with times far below a gap. -/
theorem squeezeLow {p : ℚ} {d : Fin N.m → ℤ} {A B : SourceSide N} {a : Fin N.n}
    (h : Tight N p A B a) {M : ℕ} (hd : ∀ e, |d e| ≤ M) (t : Fin N.n → ℤ) (l : ℤ)
    (ha : l ≤ t a) (gap : ∀ u, u ∈ B ∧ u ∉ A → l ≤ t u ∨ t u < l - (M + 1)) :
    N.form p d A B (fun v => if v ∈ B ∧ v ∉ A ∧ t v < l then t v + 1 else t v) ≤
      N.form p d A B t := by
  set U := Finset.univ.filter fun v => v ∈ B ∧ v ∉ A ∧ t v < l with hU
  have mU (v : Fin N.n) : v ∈ U ↔ v ∈ B ∧ v ∉ A ∧ t v < l := by simp [hU]
  refine formStep (X := A) (Y := A ∪ U) (h.lower U (fun v hv => ((mU v).mp hv).1)
    (Finset.disjoint_left.mpr fun v hv => ((mU v).mp hv).2.1) fun z => ?_) fun e => ?_
  · have := ((mU a).mp z).2.2
    omega
  have gi := gap (N.src e)
  have gj := gap (N.dst e)
  have de := abs_le.mp (hd e)
  have si := @h.sub (N.src e)
  have sj := @h.sub (N.dst e)
  simp only [Finset.mem_union, mU]
  unfold arcForm
  generalize N.src e = i at *
  generalize N.dst e = j at *
  by_cases iA : i ∈ A <;> by_cases iB : i ∈ B <;> by_cases jA : j ∈ A <;> by_cases jB : j ∈ B <;>
    simp only [iA, iB, jA, jB, not_true, not_false_iff, true_and, and_true, false_and, and_false,
      ite_true, ite_false, true_implies, false_implies, sub_self, not_lt, true_or, or_true,
      false_or, or_false, forall_const] at * <;>
    (try omega) <;>
    by_cases ci : t i < l <;> by_cases cj : t j < l <;> simp [ci, cj] <;> omega

/-- Every choice of times can be replaced by one in a fixed box with the same anchor. -/
theorem compress {p : ℚ} {d : Fin N.m → ℤ} {A B : SourceSide N} {a : Fin N.n}
    (h : Tight N p A B a) {M : ℕ} (hd : ∀ e, |d e| ≤ M) (t : Fin N.n → ℤ) (ha : t a = 0) :
    ∃ u : Fin N.n → ℤ, u a = 0 ∧ (∀ v, |u v| ≤ N.n * ((M : ℤ) + 1)) ∧
      N.form p d A B u ≤ N.form p d A B t := by
  induction z : ∑ v, (t v).natAbs using Nat.strong_induction_on generalizing t with | _ c ih =>
  by_cases out : ∃ v, v ∈ B ∧ v ∉ A ∧ N.n * ((M : ℤ) + 1) < |t v|
  · obtain ⟨v, vB, vA, hv⟩ := out
    rcases le_total 0 (t v) with s | s
    · rw [abs_of_nonneg s] at hv
      obtain ⟨l, l0, lv, gap⟩ := emptyBand (fun u => u ∈ B ∧ u ∉ A) t M v hv
      have le := squeezeTop h hd t l (by omega) gap
      set w : Fin N.n → ℤ := fun v => if v ∈ B ∧ v ∉ A ∧ l < t v then t v - 1 else t v with hw
      have small : ∑ v, (w v).natAbs < c := by
        rw [← z]
        refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · simp only [hw]
          split <;> omega
        · simp only [hw]
          rw [ite_eq_left ⟨vB, vA, by omega⟩]
          omega
      obtain ⟨u, u0, ub, ul⟩ := ih _ small w (by
        simp only [hw]
        rw [ite_eq_right (by omega), ha]) rfl
      exact ⟨u, u0, ub, ul.trans le⟩
    · rw [abs_of_nonpos s] at hv
      obtain ⟨l, l0, lv, gap⟩ := emptyBand (fun u => u ∈ B ∧ u ∉ A) (fun u => -t u) M v hv
      have le := squeezeLow h hd t (-l) (by omega) (fun u hu => by have := gap u hu; omega)
      set w : Fin N.n → ℤ := fun v => if v ∈ B ∧ v ∉ A ∧ t v < -l then t v + 1 else t v with hw
      have small : ∑ v, (w v).natAbs < c := by
        rw [← z]
        refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩
        · simp only [hw]
          split <;> omega
        · simp only [hw]
          rw [ite_eq_left ⟨vB, vA, by omega⟩]
          omega
      obtain ⟨u, u0, ub, ul⟩ := ih _ small w (by
        simp only [hw]
        rw [ite_eq_right (by omega), ha]) rfl
      exact ⟨u, u0, ub, ul.trans le⟩
  · push Not at out
    refine ⟨fun v => if v ∈ B ∧ v ∉ A then t v else 0, by simp [ha], fun v => ?_,
      (formCongr p d fun v b c => by simp [b, c]).le⟩
    dsimp only
    split
    · next k => exact out v k.1 k.2
    · rw [abs_zero]
      positivity

/-- For a tight pair of ends, an optimal choice of integer times with the
anchor at zero exists and lies in the box. -/
theorem formMinimum {p : ℚ} {d : Fin N.m → ℤ} {A B : SourceSide N} {a : Fin N.n}
    (h : Tight N p A B a) {M : ℕ} (hd : ∀ e, |d e| ≤ M) :
    ∃ u : Fin N.n → ℤ, u a = 0 ∧ (∀ v, |u v| ≤ N.n * ((M : ℤ) + 1)) ∧
      ∀ t, t a = 0 → N.form p d A B u ≤ N.form p d A B t := by
  set b : ℤ := N.n * ((M : ℤ) + 1)
  have b0 : 0 ≤ b := by positivity
  let I := (Fintype.piFinset fun _ : Fin N.n => Finset.Icc (-b) b).filter fun u => u a = 0
  have mem (u : Fin N.n → ℤ) : u ∈ I ↔ (∀ v, |u v| ≤ b) ∧ u a = 0 := by
    simp [I, abs_le]
  obtain ⟨u, hu, best⟩ := Finset.exists_min_image I (N.form p d A B)
    ⟨fun _ => 0, (mem _).mpr ⟨fun v => by simpa using b0, rfl⟩⟩
  obtain ⟨ub, u0⟩ := (mem u).mp hu
  refine ⟨u, u0, ub, fun t ht => ?_⟩
  obtain ⟨w, w0, wb, le⟩ := compress h hd t ht
  exact (best w ((mem w).mpr ⟨wb, w0⟩)).trans le

/-- Raising times that precede the anchor does not raise the first objective. -/
theorem clampFirst {p : ℚ} (hp : 0 ≤ p) (L : SourceSide N) (t : Fin N.n → ℤ) :
    N.form p (fun e => D e) ∅ L (fun v => max (t v) 0) ≤ N.form p (fun e => D e) ∅ L t := by
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (weightNonneg hp e)
  refine Int.cast_le.mpr ?_
  unfold arcForm
  simp only [Finset.notMem_empty, ite_false]
  split_ifs <;> omega

/-- Lowering times that follow the anchor does not raise the last objective. -/
theorem clampLast {p : ℚ} (hp : 0 ≤ p) (H : SourceSide N) (t : Fin N.n → ℤ) :
    N.form p (fun e => D e) H Finset.univ (fun v => min (t v) 0) ≤
      N.form p (fun e => D e) H Finset.univ t := by
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (weightNonneg hp e)
  refine Int.cast_le.mpr ?_
  unfold arcForm
  simp only [Finset.mem_univ, true_and, ite_true]
  split_ifs <;> omega

/-! ### The four problems -/

variable {q m lo hi : ℚ} {L H : SourceSide N}

theorem rateUniv (p : ℚ) : N.atRate p Finset.univ = 0 := by simp [Net.atRate]

theorem rateNonneg {p : ℚ} (hp : 0 ≤ p) (S : SourceSide N) : 0 ≤ N.atRate p S := by
  rw [← fluxConst (D := fun _ => 0) p S 0]
  exact fluxNonneg hp _ _

theorem tightFirst (o : N.opt (N.cap N.changed) L) :
    Tight N (N.cap N.changed) ∅ L N.s := by
  refine ⟨Finset.empty_subset L, fun U _ _ a => o.2 _ ⟨?_, fun z => ?_⟩, fun U _ _ _ => ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨o.1.1, a⟩
  · exact o.1.2 (Finset.mem_sdiff.mp z).1
  · rw [rateEmpty]
    exact rateNonneg (N.capNonneg _) _

theorem tightLast (o : N.opt N.newCap H) : Tight N N.newCap H Finset.univ N.t := by
  refine ⟨Finset.subset_univ H, fun U _ _ _ => ?_, fun U _ _ a => o.2 _ ⟨?_, fun z => ?_⟩⟩
  · rw [rateUniv]
    exact rateNonneg N.newNonneg _
  · exact Finset.mem_union.mpr (.inl o.1.1)
  · exact (Finset.mem_union.mp z).elim o.1.2 a

theorem tightMiddle {A B : SourceSide N} (sub : A ⊆ B) (oA : N.opt q A) (oB : N.opt q B) :
    Tight N q A B N.s := by
  refine ⟨sub, fun U _ d _ => oB.2 _ ⟨?_, fun z => ?_⟩, fun U hU _ _ => oA.2 _ ⟨?_, fun z => ?_⟩⟩
  · exact Finset.mem_sdiff.mpr ⟨oB.1.1, fun z => Finset.disjoint_left.mp d z oA.1.1⟩
  · exact oB.1.2 (Finset.mem_sdiff.mp z).1
  · exact Finset.mem_union.mpr (.inl oA.1.1)
  · exact (Finset.mem_union.mp z).elim oA.1.2 fun z => oB.1.2 (hU z)

/-- Anchoring at a vertex that does not move is no restriction. -/
theorem anchorFree {p : ℚ} {d : Fin N.m → ℤ} {A B : SourceSide N} {u : Fin N.n → ℤ}
    (s : N.s ∈ A) (h : ∀ t, t N.s = 0 → N.form p d A B u ≤ N.form p d A B t)
    (t : Fin N.n → ℤ) : N.form p d A B u ≤ N.form p d A B t :=
  (h (fun v => if v = N.s then 0 else t v) (by simp)).trans_eq
    (formCongr p d fun v _ b => ite_eq_right (fun e => b (by rw [e]; exact s)))

/-- Optimal integer times of the four transition objectives give the optimal
layers. -/
theorem layersOf (b : Balanced N q m lo hi L H) {first down up last : Fin N.n → ℤ}
    (s1 : first N.s = 0) (s2 : last N.t = 0)
    (h1 : ∀ t, t N.s = 0 → N.form (N.cap N.changed) (fun e => D e) ∅ L first ≤
      N.form (N.cap N.changed) (fun e => D e) ∅ L t)
    (h2 : ∀ t, t N.s = 0 → N.form q (fun e => -(D e : ℤ)) (L ∩ H) L down ≤
      N.form q (fun e => -(D e : ℤ)) (L ∩ H) L t)
    (h3 : ∀ t, t N.s = 0 → N.form q (fun e => D e) (L ∩ H) H up ≤
      N.form q (fun e => D e) (L ∩ H) H t)
    (h4 : ∀ t, t N.t = 0 → N.form N.newCap (fun e => D e) H Finset.univ last ≤
      N.form N.newCap (fun e => D e) H Finset.univ t) :
    Layers N D q L H (fun v => max (first v) 0) (fun v => -down v) up
      (fun v => min (last v) 0) := by
  have PL : L ∩ H ⊆ L := Finset.inter_subset_left
  have PH : L ∩ H ⊆ H := Finset.inter_subset_right
  have s : N.s ∈ L ∩ H := b.meetJoin.1.1
  refine ⟨⟨by simp [s1], fun v _ => le_max_right _ _⟩, ⟨by simp [s2], fun v _ => min_le_right _ _⟩,
    fun t ht => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [excessRise _ (Finset.empty_subset L), excessRise _ (Finset.empty_subset L)]
    exact (clampFirst (N.capNonneg _) L first).trans (h1 t ht.1)
  · rw [excessFall _ PL, excessFall _ PL]
    simp only [neg_neg]
    exact anchorFree s h2 _
  · rw [excessRise _ PH, excessRise _ PH]
    exact anchorFree s h3 _
  · rw [excessRise _ (Finset.subset_univ H), excessRise _ (Finset.subset_univ H)]
    exact (clampLast N.newNonneg H last).trans (h4 t ht.1)

/-- The four transition problems have integral optimal solutions. -/
theorem layersExist (D : Fin N.m → ℕ) (b : Balanced N q m lo hi L H) :
    ∃ first down up last, Layers N D q L H first down up last := by
  obtain ⟨M, _, hM⟩ := delayBound D
  have a1 (e : Fin N.m) : |(D e : ℤ)| ≤ M := by
    have := hM e
    rw [abs_of_nonneg (by omega)]
    exact_mod_cast this
  have a2 (e : Fin N.m) : |-(D e : ℤ)| ≤ M := by rw [abs_neg]; exact a1 e
  obtain ⟨mA, mV, _⟩ := b.meetJoin
  have oP := b.optAt mA mV
  obtain ⟨first, f0, _, f⟩ := formMinimum (tightFirst b.optL) a1
  obtain ⟨down, _, _, g⟩ := formMinimum (tightMiddle Finset.inter_subset_left oP
    (b.optAt b.optL.1 b.atL)) a2
  obtain ⟨up, _, _, h⟩ := formMinimum (tightMiddle Finset.inter_subset_right oP
    (b.optAt b.optH.1 b.atH)) a1
  obtain ⟨last, l0, _, l⟩ := formMinimum (tightLast b.optH) a1
  exact ⟨_, _, _, _, layersOf b f0 l0 f g h l⟩

end DynamicFlows
end
end
