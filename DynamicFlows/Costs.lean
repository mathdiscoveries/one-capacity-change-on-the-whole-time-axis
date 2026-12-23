/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Energy

/-! The static tie, the four transition costs and the middle cost as exact
minima over all admissible integer-time transitions, for either sign of the
capacity change. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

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
  obtain ⟨q, m, lo, hi, L, H, b⟩ := balancedExists N
  exact ⟨q, L, H, b.below, b.above, b.optL, b.least, b.optH, b.greatest,
    b.optAt b.optL.1 b.atL, b.optAt b.optH.1 b.atH, b.ends⟩

/-- Between two nested minimum cuts, a rising transition may be kept between
its ends without raising the excess. -/
theorem squeezeRise {p : ℚ} (hp : 0 ≤ p) {R S : SourceSide N} (sub : R ⊆ S)
    (oR : N.opt p R) (oS : N.opt p S) {X : Path N} (h : goes X R S)
    (ok : ∀ k, N.admissible (X k)) :
    ∃ t, N.excess D p R S (rise R S t) ≤ N.excess D p R S X := by
  have one := excessUncross (D := D) hp h (goesConst R)
    (by rw [Finset.inter_self, Finset.union_self])
    (by rw [Finset.inter_eq_right.mpr sub, Finset.union_eq_left.mpr sub, add_comm])
  have g := goesJoin h (goesConst R)
  have g' := goesMeet h (goesConst R)
  rw [Finset.inter_self, Finset.union_self, Finset.inter_eq_right.mpr sub,
    Finset.union_eq_left.mpr sub, excessConst, add_zero] at one
  rw [Finset.union_self, Finset.union_eq_left.mpr sub] at g
  rw [Finset.inter_self, Finset.inter_eq_right.mpr sub] at g'
  have p1 := excessLoop (D := D) hp g' (fun k => admissibleMeet N (ok k) oR.1) oR.2
  have two := excessUncross (D := D) hp g (goesConst S)
    (by rw [Finset.inter_eq_left.mpr sub, Finset.union_eq_right.mpr sub])
    (by rw [Finset.inter_self, Finset.union_self])
  have k := goesMeet g (goesConst S)
  have k' := goesJoin g (goesConst S)
  rw [Finset.inter_eq_left.mpr sub, Finset.union_eq_right.mpr sub, Finset.inter_self,
    Finset.union_self, excessConst, add_zero] at two
  rw [Finset.inter_eq_left.mpr sub, Finset.inter_self] at k
  rw [Finset.union_eq_right.mpr sub, Finset.union_self] at k'
  have p2 := excessLoop (D := D) hp k'
    (fun k => admissibleJoin N (admissibleJoin N (ok k) oR.1) oS.1) oS.2
  obtain ⟨t, ht, _⟩ := riseSort (D := D) hp k
    (fun _ => Finset.subset_inter Finset.subset_union_right sub) fun _ => Finset.inter_subset_right
  exact ⟨t, by linarith⟩

/-- The falling case. -/
theorem squeezeFall {p : ℚ} (hp : 0 ≤ p) {R S : SourceSide N} (sub : S ⊆ R)
    (oR : N.opt p R) (oS : N.opt p S) {X : Path N} (h : goes X R S)
    (ok : ∀ k, N.admissible (X k)) :
    ∃ t, N.excess D p R S (fall R S t) ≤ N.excess D p R S X := by
  have one := excessUncross (D := D) hp h (goesConst S)
    (by rw [Finset.inter_eq_right.mpr sub, Finset.union_eq_left.mpr sub, add_comm])
    (by rw [Finset.inter_self, Finset.union_self])
  have g := goesJoin h (goesConst S)
  have g' := goesMeet h (goesConst S)
  rw [Finset.inter_self, Finset.union_self, Finset.inter_eq_right.mpr sub,
    Finset.union_eq_left.mpr sub, excessConst, add_zero] at one
  rw [Finset.union_self, Finset.union_eq_left.mpr sub] at g
  rw [Finset.inter_self, Finset.inter_eq_right.mpr sub] at g'
  have p1 := excessLoop (D := D) hp g' (fun k => admissibleMeet N (ok k) oS.1) oS.2
  have two := excessUncross (D := D) hp g (goesConst R)
    (by rw [Finset.inter_self, Finset.union_self])
    (by rw [Finset.inter_eq_left.mpr sub, Finset.union_eq_right.mpr sub])
  have k := goesMeet g (goesConst R)
  have k' := goesJoin g (goesConst R)
  rw [Finset.inter_eq_left.mpr sub, Finset.union_eq_right.mpr sub, Finset.inter_self,
    Finset.union_self, excessConst, add_zero] at two
  rw [Finset.inter_eq_left.mpr sub, Finset.inter_self] at k
  rw [Finset.union_eq_right.mpr sub, Finset.union_self] at k'
  have p2 := excessLoop (D := D) hp k'
    (fun k => admissibleJoin N (admissibleJoin N (ok k) oS.1) oR.1) oR.2
  obtain ⟨t, ht⟩ := fallSort (D := D) hp k
    (fun _ => Finset.subset_inter Finset.subset_union_right sub) fun _ => Finset.inter_subset_right
  exact ⟨t, by linarith⟩

variable {q m lo hi : ℚ} {L H : SourceSide N}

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
  have a1 (e : Fin N.m) : |(D e : ℤ)| ≤ M := by
    have := hM e
    rw [abs_of_nonneg (by omega)]
    exact_mod_cast this
  have a2 (e : Fin N.m) : |-(D e : ℤ)| ≤ M := by rw [abs_neg]; exact a1 e
  obtain ⟨mA, mV, _⟩ := b.meetJoin
  have oP := b.optAt mA mV
  have oL := b.optAt b.optL.1 b.atL
  have oH := b.optAt b.optH.1 b.atH
  have PL : L ∩ H ⊆ L := Finset.inter_subset_left
  have PH : L ∩ H ⊆ H := Finset.inter_subset_right
  obtain ⟨first, f0, f1, f⟩ := formMinimum (tightFirst b.optL) a1
  obtain ⟨down, _, g1, g⟩ := formMinimum (tightMiddle PL oP oL) a2
  obtain ⟨up, _, h1, h⟩ := formMinimum (tightMiddle PH oP oH) a1
  obtain ⟨last, l0, l1, l⟩ := formMinimum (tightLast b.optH) a1
  have y := layersOf b f0 l0 f g h l
  refine ⟨_, _, _, _, fun v => ⟨?_, ?_, h1 v, ?_⟩, y, ?_, ?_, ?_, ?_⟩
  · have := abs_le.mp (f1 v)
    exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [abs_neg]; exact g1 v
  · have := abs_le.mp (l1 v)
    exact abs_le.mpr ⟨by omega, by omega⟩
  · rw [← excessRise _ (Finset.empty_subset L)]
    refine ⟨⟨_, startsOpening b.optL.1 y.starts, rfl⟩, ?_⟩
    rintro c ⟨Y, hY, rfl⟩
    exact openingBound y b.optL.1 hY
  · rw [← excessFall _ PL]
    refine ⟨⟨_, fallGoes PL _, fun k => admissibleBetween mA b.optL.1 (fun v hv =>
      memFall.mpr (.inl hv)) fun v hv => (memFall.mp hv).elim (fun z => PL z) (·.1), rfl⟩, ?_⟩
    rintro c ⟨X, hX, ok, rfl⟩
    obtain ⟨t, ht⟩ := squeezeFall (D := D) b.nonneg PL oL oP hX ok
    exact (y.downMin t).trans ht
  · rw [← excessRise _ PH]
    refine ⟨⟨_, riseGoes PH _, fun k => admissibleBetween mA b.optH.1 (fun v hv =>
      memRise.mpr (.inl hv)) fun v hv => (memRise.mp hv).elim (fun z => PH z) (·.1), rfl⟩, ?_⟩
    rintro c ⟨X, hX, ok, rfl⟩
    obtain ⟨t, ht⟩ := squeezeRise (D := D) b.nonneg PH oP oH hX ok
    exact (y.upMin t).trans ht
  · rw [← excessRise _ (Finset.subset_univ H)]
    refine ⟨⟨_, stopsClosing b.optH.1 y.stops, rfl⟩, ?_⟩
    rintro c ⟨Z, hZ, rfl⟩
    exact closingBound y b.optH.1 hZ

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
  intro c
  have near := middleCost (D := D) b down up
  refine ⟨⟨?_, ?_⟩, near⟩
  · obtain ⟨T, g, ok, e, _⟩ := near 0 0
    exact ⟨T, g, ok, e⟩
  · rintro r ⟨X, g, ok, rfl⟩
    obtain ⟨t, u, h⟩ := excessPieces (D := D) b g ok
    have := y.downMin t
    have := y.upMin u
    have := (middleBound (D := D) b g).1
    change N.excess D q L (L ∩ H) (fall L (L ∩ H) down) +
      N.excess D q (L ∩ H) H (rise (L ∩ H) H up) ≤ _
    linarith

end DynamicFlows
end
end
