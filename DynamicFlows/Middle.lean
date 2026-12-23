/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Level
public import DynamicFlows.Balance

/-! Cost of the middle interval. Any admissible transition between the two
extreme sides costs at least one falling and one rising transition at the
balancing rate. `middleCost` in `Pins.lean` shows that optimal layers, suitably
shifted in time, attain this bound. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

/-- Rate of the changed arc for departures at integer time k. -/
def Net.epoch (N : Net) (k : ℤ) : ℚ := if k < 0 then N.cap N.changed else N.newCap

theorem epochNonneg (N : Net) (k : ℤ) : 0 ≤ N.epoch k := by
  unfold Net.epoch
  split
  · exact N.capNonneg _
  · exact N.newNonneg

/-- Delayed crossing cost with the actual rate at each departure. -/
def Net.actual (N : Net) (D : Fin N.m → ℕ) (X : Path N) (k : ℤ) : ℚ :=
  N.flux D (N.epoch k) X k

/-- The static minimum in force at integer time k. -/
def step (lo hi : ℚ) (k : ℤ) : ℚ := if k < 0 then lo else hi

/-- Excess over the two static epochs. -/
def Net.middle (N : Net) (D : Fin N.m → ℕ) (lo hi : ℚ) (X : Path N) : ℚ :=
  ∑' k, (N.actual D X k - step lo hi k)

theorem actualSummable {X : Path N} {L H : SourceSide N} (h : goes X L H) :
    Summable fun k => N.actual D X k -
      step (N.atRate (N.cap N.changed) L) (N.atRate N.newCap H) k := by
  obtain ⟨a, b, a0, b0, ha, _⟩ := fluxTails (D := D) (N.cap N.changed) h
  obtain ⟨a', b', a0', b0', _, hb⟩ := fluxTails (D := D) N.newCap h
  refine summableOut a b' fun k hk => ?_
  unfold Net.actual Net.epoch step
  rcases hk with hk | hk
  · have : k < 0 := by omega
    simp only [this, ite_true, ha k hk, sub_self]
  · have : ¬ k < 0 := by omega
    simp only [this, ite_false, hb k hk, sub_self]

/-- Follow `X` before time `w` and `Y` from `w` on. If `X` is a constant side `S`
from `w` on, `Y` is `S` before `w + M` and no delay exceeds `M`, then by
`fluxGlue` the flux is that of `X` plus that of `Y` minus the static cost of
`S`. -/
def glue (w : ℤ) (X Y : Path N) : Path N := fun k => if k < w then X k else Y k

theorem fluxGlue (p : ℚ) {X Y : Path N} {S : SourceSide N} {w : ℤ} {M : ℕ}
    (hM : ∀ e, D e ≤ M) (hx : ∀ k ≥ w, X k = S) (hy : ∀ k < w + M, Y k = S) (k : ℤ) :
    N.flux D p (glue w X Y) k = N.flux D p X k + N.flux D p Y k - N.atRate p S := by
  by_cases h : k < w
  · have e : N.flux D p Y k = N.atRate p S :=
      fluxStatic p (hy k (by omega)) fun e => hy _ (by have := hM e; omega)
    rw [e, add_sub_cancel_right]
    refine fluxCongr p (by simp [glue, h]) fun e => ?_
    unfold glue
    split
    · rfl
    · rw [hx _ (by omega), hy _ (by have := hM e; omega)]
  · have e : N.flux D p X k = N.atRate p S :=
      fluxStatic p (hx k (by omega)) fun e => hx _ (by omega)
    rw [e, add_sub_cancel_left]
    refine fluxCongr p (by simp [glue, h]) fun e => ?_
    simp [glue, show ¬ k + (D e : ℤ) < w by omega]

theorem goesGlue {X Y : Path N} {R S T : SourceSide N} {w : ℤ} (h : goes X R S)
    (h' : goes Y S T) : goes (glue w X Y) R T := by
  obtain ⟨a, b, ha, hb⟩ := h
  obtain ⟨a', b', ha', hb'⟩ := h'
  refine ⟨min a w, max b' w, fun k hk => ?_, fun k hk => ?_⟩
  · simp only [glue, show k < w by omega, ite_true]
    exact ha k (by omega)
  · simp only [glue, show ¬ k < w by omega, ite_false]
    exact hb' k (by omega)

/-- Take a path between `L ∩ H` and `L ∪ H`, a nonnegative rate and zero weight
between the two differences. The meets of the path with `L` and with `H` together
cost at most the path itself plus the static cost of `L ∩ H`. -/
theorem fluxSplit {p : ℚ} (hp : 0 ≤ p) {L H : SourceSide N}
    (eq : N.atRate p L + N.atRate p H = N.atRate p (L ∩ H) + N.atRate p (L ∪ H))
    (X : Path N) (lower : ∀ k, L ∩ H ⊆ X k) (upper : ∀ k, X k ⊆ L ∪ H) (k : ℤ) :
    N.flux D p (fun j => X j ∩ L) k + N.flux D p (fun j => X j ∩ H) k ≤
      N.flux D p X k + N.atRate p (L ∩ H) := by
  have each : ∀ e, N.weight p e * bit (N.src e ∈ L ∧ N.dst e ∉ L) +
      N.weight p e * bit (N.src e ∈ H ∧ N.dst e ∉ H) =
      N.weight p e * bit (N.src e ∈ L ∩ H ∧ N.dst e ∉ L ∩ H) +
      N.weight p e * bit (N.src e ∈ L ∪ H ∧ N.dst e ∉ L ∪ H) := by
    have le : ∀ e ∈ Finset.univ, N.weight p e * bit (N.src e ∈ L ∩ H ∧ N.dst e ∉ L ∩ H) +
        N.weight p e * bit (N.src e ∈ L ∪ H ∧ N.dst e ∉ L ∪ H) ≤
        N.weight p e * bit (N.src e ∈ L ∧ N.dst e ∉ L) +
        N.weight p e * bit (N.src e ∈ H ∧ N.dst e ∉ H) := by
      intro e _
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (weightNonneg hp e)
      have := bitSort (N.src e ∈ L) (N.src e ∈ H) (N.dst e ∈ L) (N.dst e ∈ H) 1 zero_le_one
      simp only [bit, Finset.mem_inter, Finset.mem_union]
      convert this
    have tot := (Finset.sum_eq_sum_iff_of_le le).mp (by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← rateBits, ← rateBits, ← rateBits,
        ← rateBits, eq])
    exact fun e => (tot e (Finset.mem_univ e)).symm
  rw [fluxBits, fluxBits, fluxBits, rateBits, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := each e
  rw [← mul_add, ← mul_add] at h ⊢
  rcases (weightNonneg hp e).eq_or_lt with z | z
  · rw [← z, zero_mul, zero_mul]
  · have h := mul_left_cancel₀ z.ne' h
    refine mul_le_mul_of_nonneg_left ?_ z.le
    have a1 := @lower k (N.src e)
    have a2 := @upper k (N.src e)
    have b1 := @lower (k + D e) (N.dst e)
    have b2 := @upper (k + D e) (N.dst e)
    unfold bit at h ⊢
    simp only [Finset.mem_inter, Finset.mem_union] at h a1 a2 b1 b2 ⊢
    by_cases c1 : N.src e ∈ L <;> by_cases c2 : N.src e ∈ H <;> by_cases c3 : N.dst e ∈ L <;>
      by_cases c4 : N.dst e ∈ H <;> by_cases c5 : N.src e ∈ X k <;>
      by_cases c6 : N.dst e ∈ X (k + D e) <;>
      simp [c1, c2, c3, c4, c5, c6] at h a1 a2 b1 b2 ⊢

theorem admissibleBetween {P Q S : SourceSide N} (p : N.admissible P) (q : N.admissible Q)
    (a : P ⊆ S) (b : S ⊆ Q) : N.admissible S := ⟨a p.1, fun h => q.2 (b h)⟩

variable {q m lo hi : ℚ} {L H : SourceSide N}

/-- At the balancing rate every admissible transition from L to H costs at
least a falling transition to the meet and a rising transition from it. -/
theorem excessPieces (b : Balanced N q m lo hi L H) {X : Path N} (h : goes X L H)
    (ok : ∀ k, N.admissible (X k)) :
    ∃ t u : Fin N.n → ℤ, N.excess D q L (L ∩ H) (fall L (L ∩ H) t) +
      N.excess D q (L ∩ H) H (rise (L ∩ H) H u) ≤ N.excess D q L H X := by
  obtain ⟨aP, eP, aQ, eQ⟩ := b.meetJoin
  have hq := b.nonneg
  set P := L ∩ H with hP
  set Q := L ∪ H with hQ
  have PL : P ⊆ L := Finset.inter_subset_left
  have PH : P ⊆ H := Finset.inter_subset_right
  have LQ : L ⊆ Q := Finset.subset_union_left
  have HQ : H ⊆ Q := Finset.subset_union_right
  have PQ : P ⊆ Q := PL.trans LQ
  have eL := b.atL
  have eH := b.atH
  have lbP : ∀ S, N.admissible S → N.atRate q P ≤ N.atRate q S := fun S s => eP ▸ b.bound S s
  have lbQ : ∀ S, N.admissible S → N.atRate q Q ≤ N.atRate q S := fun S s => eQ ▸ b.bound S s
  -- join with P
  have one := excessUncross (D := D) hq h (goesConst P)
    (by rw [Finset.inter_eq_right.mpr PL, Finset.union_eq_left.mpr PL, add_comm])
    (by rw [Finset.inter_eq_right.mpr PH, Finset.union_eq_left.mpr PH, add_comm])
  have g1 := goesJoin h (goesConst P)
  have g1' := goesMeet h (goesConst P)
  rw [Finset.inter_eq_right.mpr PL, Finset.union_eq_left.mpr PL, Finset.inter_eq_right.mpr PH,
    Finset.union_eq_left.mpr PH, excessConst, add_zero] at one
  rw [Finset.union_eq_left.mpr PL, Finset.union_eq_left.mpr PH] at g1
  rw [Finset.inter_eq_right.mpr PL, Finset.inter_eq_right.mpr PH] at g1'
  have p1 := excessLoop (D := D) hq g1' (fun k => admissibleMeet N (ok k) aP) lbP
  -- meet with Q
  have two := excessUncross (D := D) hq g1 (goesConst Q)
    (by rw [Finset.inter_eq_left.mpr LQ, Finset.union_eq_right.mpr LQ])
    (by rw [Finset.inter_eq_left.mpr HQ, Finset.union_eq_right.mpr HQ])
  have g2 := goesMeet g1 (goesConst Q)
  have g2' := goesJoin g1 (goesConst Q)
  rw [Finset.inter_eq_left.mpr LQ, Finset.union_eq_right.mpr LQ, Finset.inter_eq_left.mpr HQ,
    Finset.union_eq_right.mpr HQ, excessConst, add_zero] at two
  rw [Finset.inter_eq_left.mpr LQ, Finset.inter_eq_left.mpr HQ] at g2
  rw [Finset.union_eq_right.mpr LQ, Finset.union_eq_right.mpr HQ] at g2'
  have p2 := excessLoop (D := D) hq g2'
    (fun k => admissibleJoin N (admissibleJoin N (ok k) aP) aQ) lbQ
  set Y : Path N := fun k => (X k ∪ P) ∩ Q with hY
  have lower : ∀ k, P ⊆ Y k := fun k =>
    Finset.subset_inter Finset.subset_union_right PQ
  have upper : ∀ k, Y k ⊆ Q := fun k => Finset.inter_subset_right
  -- split between L and H
  have gL := goesMeet g2 (goesConst L)
  have gH := goesMeet g2 (goesConst H)
  rw [Finset.inter_self, Finset.inter_comm H L, ← hP] at gL
  rw [Finset.inter_self, ← hP] at gH
  have three : N.excess D q L P (fun k => Y k ∩ L) + N.excess D q P H (fun k => Y k ∩ H) ≤
      N.excess D q L H Y := by
    unfold Net.excess
    rw [← (excessSummable q gL).tsum_add (excessSummable q gH)]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((excessSummable q gL).add (excessSummable q gH)) (excessSummable q g2)
    have s := fluxSplit (D := D) hq (L := L) (H := H)
      (by rw [← hP, ← hQ, eL, eH, eP, eQ]) Y lower upper k
    rw [← hP, eP] at s
    unfold Net.base
    simp only [eL, eH, eP, ite_self]
    linarith
  obtain ⟨t, ht⟩ := fallSort (D := D) hq gL
    (fun k => Finset.subset_inter (lower k) PL) fun k => Finset.inter_subset_right
  obtain ⟨u, hu, _⟩ := riseSort (D := D) hq gH
    (fun k => Finset.subset_inter (lower k) PH) fun k => Finset.inter_subset_right
  exact ⟨t, u, by linarith⟩

/-- For balanced data, the actual middle excess dominates the balanced one,
with equality when the changed arc is used exactly as each epoch requires. -/
theorem middleBound (b : Balanced N q m lo hi L H) {X : Path N} (h : goes X L H) :
    N.excess D q L H X ≤ N.middle D lo hi X ∧
      ((∀ k, fits q (N.epoch k) (N.crosses D X k)) →
        N.middle D lo hi X = N.excess D q L H X) := by
  have key (k : ℤ) : step lo hi k = m + min 0 (N.epoch k - q) := by
    unfold step Net.epoch
    split
    · exact b.loEq
    · exact b.hiEq
  have base (k : ℤ) : N.base q L H k = m := by unfold Net.base; rw [b.atL, b.atH, ite_self]
  constructor
  · unfold Net.excess Net.middle
    have s := actualSummable (D := D) h
    rw [b.valL, b.valH] at s
    refine Summable.tsum_le_tsum (fun k => ?_) (excessSummable q h) s
    unfold Net.actual
    rw [key, base, fluxRate (N.epoch k) q]
    have := (fitsSum (q := q) (r := N.epoch k) (N.crosses D X k)).1
    linarith
  · intro good
    unfold Net.excess Net.middle
    refine tsum_congr fun k => ?_
    unfold Net.actual
    rw [key, base, fluxRate (N.epoch k) q, (fitsSum _).2.mpr (good k)]
    ring

end DynamicFlows
end
end
