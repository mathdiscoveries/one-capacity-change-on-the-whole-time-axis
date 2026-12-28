/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Seam

/-! Placing the switches so that the changed arc is used exactly as each epoch
requires. This attains the balanced cost of the middle interval for rate
increases and rate decreases. Then the four layer problems determine the
optimal cost of every integer window that extends far enough on both sides. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace DynamicFlows

variable {N : Net} {D : Fin N.m → ℕ}

theorem riseShift (R S : SourceSide N) (t : Fin N.n → ℤ) (a : ℤ) :
    (rise R S fun v => t v + a) = fun k => rise R S t (k - a) := by
  funext k
  ext v
  simp only [memRise, le_sub_iff_add_le]

theorem fallShift (R S : SourceSide N) (t : Fin N.n → ℤ) (a : ℤ) :
    (fall R S fun v => t v + a) = fun k => fall R S t (k - a) := by
  funext k
  ext v
  simp only [memFall, sub_lt_iff_lt_add]

/-- Shift all times by one constant, so that the tail of the changed arc has
time zero if `tail` holds, and its head has the delay as its time otherwise. An
end that the layer does not move has no switch there. -/
def pin (N : Net) (D : Fin N.m → ℕ) (tail : Prop) (t : Fin N.n → ℤ) : Fin N.n → ℤ :=
  fun v => t v + if tail then -t (N.src N.changed) else D N.changed - t (N.dst N.changed)

theorem pinTail {tail : Prop} (h : tail) (t : Fin N.n → ℤ) :
    pin N D tail t (N.src N.changed) = 0 := by simp [pin, h]

theorem pinHead {tail : Prop} (h : ¬ tail) (t : Fin N.n → ℤ) :
    pin N D tail t (N.dst N.changed) = D N.changed := by simp [pin, h]

theorem excessRisePin (p : ℚ) {R S : SourceSide N} (eq : N.atRate p R = N.atRate p S)
    (tail : Prop) (t : Fin N.n → ℤ) :
    N.excess D p R S (rise R S (pin N D tail t)) = N.excess D p R S (rise R S t) := by
  unfold pin
  rw [riseShift, excessShift p _ eq]

theorem excessFallPin (p : ℚ) {R S : SourceSide N} (eq : N.atRate p R = N.atRate p S)
    (tail : Prop) (t : Fin N.n → ℤ) :
    N.excess D p R S (fall R S (pin N D tail t)) = N.excess D p R S (fall R S t) := by
  unfold pin
  rw [fallShift, excessShift p _ eq]

theorem excessGlue {p m : ℚ} {X Y : Path N} {R S T : SourceSide N} {w : ℤ} {M : ℕ}
    (hM : ∀ e, D e ≤ M) (hx : ∀ k ≥ w, X k = S) (hy : ∀ k < w + M, Y k = S)
    (gX : goes X R S) (gY : goes Y S T) (r : N.atRate p R = m) (s : N.atRate p S = m)
    (t : N.atRate p T = m) :
    N.excess D p R T (glue w X Y) = N.excess D p R S X + N.excess D p S T Y := by
  unfold Net.excess
  rw [← (excessSummable p gX).tsum_add (excessSummable p gY)]
  refine tsum_congr fun k => ?_
  rw [fluxGlue p hM hx hy]
  unfold Net.base
  simp only [r, s, t, ite_self]
  ring

/-- The part of the middle transition that stays near the change. -/
def core (N : Net) (D : Fin N.m → ℕ) (L H : SourceSide N) (t u : Fin N.n → ℤ) : Path N :=
  if L ⊆ H then rise L H (pin N D (N.newCap < N.cap N.changed) u)
  else fall L (L ∩ H) (pin N D (N.cap N.changed < N.newCap) t)

variable {q m lo hi : ℚ} {L H : SourceSide N}

/-- One middle transition attains the falling plus the rising cost and equals
the core on any prescribed interval. -/
theorem middleCost (b : Balanced N q m lo hi L H) (t u : Fin N.n → ℤ) (a c : ℤ) :
    ∃ T : Path N, goes T L H ∧ (∀ k, N.admissible (T k)) ∧
      N.middle D lo hi T = N.excess D q L (L ∩ H) (fall L (L ∩ H) t) +
        N.excess D q (L ∩ H) H (rise (L ∩ H) H u) ∧
      ∀ k, a ≤ k → k < c → T k = core N D L H t u k := by
  have mj := b.meetJoin
  have fL := ((b.low L).mp b.optL).2.2
  have fH := ((b.high H).mp b.optH).2.2
  have lohi := b.below
  have hilo := b.above
  have ne := N.changes
  unfold core
  by_cases sub : L ⊆ H
  · have P : L ∩ H = L := Finset.inter_eq_left.mpr sub
    rw [ite_eq_left sub, P]
    set w := pin N D (N.newCap < N.cap N.changed) u with hw
    have g := riseGoes sub w
    have still : fall L L t = fun _ => L := by
      funext k
      ext v
      rw [memFall]
      tauto
    refine ⟨rise L H w, g, fun k => ?_, ?_, fun k _ _ => rfl⟩
    · refine admissibleBetween b.optL.1 b.optH.1 (fun v hv => memRise.mpr (.inl hv)) fun v hv => ?_
      exact (memRise.mp hv).elim (@sub v) fun z => z.1
    · rw [still, excessConst, zero_add, ← excessRisePin (D := D) q (b.atL.trans b.atH.symm)
        (N.newCap < N.cap N.changed) u]
      refine (middleBound b g).2 fun k => ?_
      unfold Net.crosses Net.epoch fits
      rw [memRise, memRise]
      unfold fits Net.cut at fL fH
      rcases lt_or_gt_of_ne ne with dec | inc
      · have p1 : w (N.src N.changed) = 0 := pinTail dec u
        rw [min_eq_right dec.le] at lohi
        rw [max_eq_left dec.le] at hilo
        split
        · refine ⟨fun z => absurd z (by linarith), fun z => ?_⟩
          have := fL.2 z
          rw [p1]
          rintro ⟨x | x, y⟩
          · exact this ⟨x, fun z => y (.inl z)⟩
          · omega
        · refine ⟨fun z => ?_, fun z => absurd z (by linarith)⟩
          have := fH.1 z
          rw [p1]
          exact ⟨.inr ⟨this.1, by omega⟩, fun y => this.2 (y.elim (@sub _) fun z => z.1)⟩
      · have p1 : w (N.dst N.changed) = D N.changed := pinHead (not_lt.mpr inc.le) u
        rw [min_eq_left inc.le] at lohi
        rw [max_eq_right inc.le] at hilo
        split
        · refine ⟨fun z => ?_, fun z => absurd z (by linarith)⟩
          have := fL.1 z
          rw [p1]
          exact ⟨.inl this.1, fun y => y.elim this.2 fun z => by omega⟩
        · refine ⟨fun z => absurd z (by linarith), fun z => ?_⟩
          have := fH.2 z
          rw [p1]
          rintro ⟨x, y⟩
          refine this ⟨x.elim (@sub _) fun z => z.1, fun z => y (.inr ⟨z, by omega⟩)⟩
  · rw [ite_eq_right sub]
    have PL : L ∩ H ⊆ L := Finset.inter_subset_left
    have PH : L ∩ H ⊆ H := Finset.inter_subset_right
    set w := pin N D (N.cap N.changed < N.newCap) t with hw
    obtain ⟨M, _, hM⟩ := delayBound D
    have gf := fallGoes PL w
    have gr := riseGoes PH u
    obtain ⟨_, f1, _, f2⟩ := id gf
    obtain ⟨r1, _, r2, _⟩ := id gr
    let v := max (max f1 c) M
    let r := v + M - r1
    let Y : Path N := fun k => rise (L ∩ H) H u (k - r)
    have gY : goes Y (L ∩ H) H := by
      have := riseGoes PH fun v => u v + r
      rwa [riseShift] at this
    have hY : ∀ k < v + M, Y k = L ∩ H := fun k hk => r2 _ (by omega)
    have hX : ∀ k ≥ v, fall L (L ∩ H) w k = L ∩ H := fun k hk => f2 k (by omega)
    have g : goes (glue v (fall L (L ∩ H) w) Y) L H := goesGlue gf gY
    have inL (k : ℤ) : fall L (L ∩ H) w k ⊆ L := fun x hx =>
      (memFall.mp hx).elim (@PL x) fun z => z.1
    have inH (k : ℤ) : Y k ⊆ H := fun x hx => (memRise.mp hx).elim (@PH x) fun z => z.1
    refine ⟨_, g, fun k => ?_, ?_, fun k _ hk => ?_⟩
    · unfold glue
      split
      · exact admissibleBetween mj.1 b.optL.1 (fun x hx => memFall.mpr (.inl hx)) (inL k)
      · exact admissibleBetween mj.1 b.optH.1 (fun x hx => memRise.mpr (.inl hx)) (inH k)
    · rw [← excessFallPin (D := D) q (b.atL.trans mj.2.1.symm) (N.cap N.changed < N.newCap) t,
        ← excessShift (D := D) q (rise (L ∩ H) H u) (mj.2.1.trans b.atH.symm) r,
        ← excessGlue hM hX hY gf gY b.atL mj.2.1 b.atH]
      refine (middleBound b g).2 fun k => ?_
      unfold Net.crosses Net.epoch
      have dM := hM N.changed
      rcases b.ends sub with ⟨x1, x2, aL, bL, aH, bH⟩ | ⟨x1, x2, aL, aH, bL, bH⟩
      · have p1 : w (N.src N.changed) = 0 := pinTail (x1.trans x2) t
        have out : N.dst N.changed ∉ glue v (fall L (L ∩ H) w) Y (k + D N.changed) := by
          unfold glue
          split
          · exact fun z => bL (inL _ z)
          · exact fun z => bH (inH _ z)
        unfold fits
        split
        · refine ⟨fun _ => ⟨?_, out⟩, fun z => absurd z (by linarith)⟩
          simp only [glue, show k < v by omega, ite_true]
          exact memFall.mpr (.inr ⟨aL, by omega⟩)
        · refine ⟨fun z => absurd z (by linarith), fun _ => ?_⟩
          rintro ⟨y, _⟩
          unfold glue at y
          split at y
          · rcases memFall.mp y with z | z
            · exact aH (PH z)
            · omega
          · exact aH (inH _ y)
      · have p1 : w (N.dst N.changed) = D N.changed := pinHead (not_lt.mpr (x1.trans x2).le) t
        have aP : N.src N.changed ∈ L ∩ H := Finset.mem_inter.mpr ⟨aL, aH⟩
        have ins : N.src N.changed ∈ glue v (fall L (L ∩ H) w) Y k := by
          unfold glue
          split
          · exact memFall.mpr (.inl aP)
          · exact memRise.mpr (.inl aP)
        unfold fits
        split
        · refine ⟨fun z => absurd z (by linarith), fun _ => ?_⟩
          rintro ⟨_, y⟩
          refine y ?_
          simp only [glue, show k + (D N.changed : ℤ) < v by omega, ite_true]
          exact memFall.mpr (.inr ⟨bL, by omega⟩)
        · refine ⟨fun _ => ⟨ins, fun y => ?_⟩, fun z => absurd z (by linarith)⟩
          unfold glue at y
          split at y
          · rcases memFall.mp y with z | z
            · exact bH (PH z)
            · omega
          · exact bH (inH _ y)
    · simp only [glue, show k < v by omega, ite_true]

/-- Switch times of an opening layer. -/
def Net.starts (N : Net) (L : SourceSide N) (t : Fin N.n → ℤ) : Prop :=
  t N.s = 0 ∧ ∀ v ∈ L, 0 ≤ t v

/-- Switch times of a closing layer. -/
def Net.stops (N : Net) (H : SourceSide N) (t : Fin N.n → ℤ) : Prop :=
  t N.t = 0 ∧ ∀ v ∉ H, t v ≤ 0

/-- Optimal switch times of the four layers. The first and last layers use
the original and final rates, respectively. The middle layers use the balancing rate. -/
structure Layers (N : Net) (D : Fin N.m → ℕ) (q : ℚ) (L H : SourceSide N)
    (first down up last : Fin N.n → ℤ) : Prop where
  starts : N.starts L first
  stops : N.stops H last
  firstMin : ∀ t, N.starts L t → N.excess D (N.cap N.changed) ∅ L (rise ∅ L first) ≤
    N.excess D (N.cap N.changed) ∅ L (rise ∅ L t)
  downMin : ∀ t, N.excess D q L (L ∩ H) (fall L (L ∩ H) down) ≤
    N.excess D q L (L ∩ H) (fall L (L ∩ H) t)
  upMin : ∀ t, N.excess D q (L ∩ H) H (rise (L ∩ H) H up) ≤
    N.excess D q (L ∩ H) H (rise (L ∩ H) H t)
  lastMin : ∀ t, N.stops H t → N.excess D N.newCap H Finset.univ (rise H Finset.univ last) ≤
    N.excess D N.newCap H Finset.univ (rise H Finset.univ t)

/-- The sum of the four excesses at the supplied times. With balanced cuts,
minimizing layers and compatible delays on a positive grid, this is the affine
intercept in grid units. -/
def Net.charges (N : Net) (D : Fin N.m → ℕ) (q : ℚ) (L H : SourceSide N)
    (first down up last : Fin N.n → ℤ) : ℚ :=
  N.excess D (N.cap N.changed) ∅ L (rise ∅ L first) +
    (N.excess D q L (L ∩ H) (fall L (L ∩ H) down) +
      N.excess D q (L ∩ H) H (rise (L ∩ H) H up)) +
    N.excess D N.newCap H Finset.univ (rise H Finset.univ last)

theorem startsOpening {t : Fin N.n → ℤ} (aL : N.admissible L) (h : N.starts L t) :
    N.opening L (rise ∅ L t) := by
  refine ⟨riseGoes (Finset.empty_subset L) t, fun k hk => ?_, fun k hk => ⟨?_, fun v hv => ?_⟩⟩
  · refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    rcases memRise.mp hv with z | z
    · exact absurd z (Finset.notMem_empty v)
    · have := h.2 v z.1
      omega
  · exact memRise.mpr (.inr ⟨aL.1, by rw [h.1]; exact hk⟩)
  · exact (memRise.mp hv).elim (fun z => absurd z (Finset.notMem_empty v)) fun z => z.1

theorem stopsClosing {t : Fin N.n → ℤ} (aH : N.admissible H) (h : N.stops H t) :
    N.closing H (rise H Finset.univ t) := by
  refine ⟨riseGoes (Finset.subset_univ H) t, fun k hk => ⟨fun v hv => memRise.mpr (.inl hv),
    fun z => ?_⟩, fun k hk => Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
  · rcases memRise.mp z with z | z
    · exact aH.2 z
    · have := h.1
      omega
  · by_cases z : v ∈ H
    · exact memRise.mpr (.inl z)
    · have := h.2 v z
      exact memRise.mpr (.inr ⟨Finset.mem_univ v, by omega⟩)

theorem openingBound {first down up last : Fin N.n → ℤ} (y : Layers N D q L H first down up last)
    (aL : N.admissible L) {Y : Path N} (h : N.opening L Y) :
    N.excess D (N.cap N.changed) ∅ L (rise ∅ L first) ≤ N.excess D (N.cap N.changed) ∅ L Y := by
  obtain ⟨t, le, ht⟩ := riseSort (D := D) (N.capNonneg N.changed) h.1
    (fun k => Finset.empty_subset _) fun k => by
      by_cases z : k < 0
      · rw [h.2.1 k z]; exact Finset.empty_subset L
      · exact (h.2.2 k (by omega)).2
  have pos : ∀ v ∈ L, 0 ≤ t v := fun v hv => (ht v hv (Finset.notMem_empty v)).1 fun k hk => by
    rw [h.2.1 k hk]; exact Finset.notMem_empty v
  exact (y.firstMin t ⟨le_antisymm ((ht _ aL.1 (Finset.notMem_empty _)).2 fun k hk =>
    (h.2.2 k hk).1) (pos _ aL.1), pos⟩).trans le

theorem closingBound {first down up last : Fin N.n → ℤ} (y : Layers N D q L H first down up last)
    (aH : N.admissible H) {Z : Path N} (h : N.closing H Z) :
    N.excess D N.newCap H Finset.univ (rise H Finset.univ last) ≤
      N.excess D N.newCap H Finset.univ Z := by
  obtain ⟨t, le, ht⟩ := riseSort (D := D) N.newNonneg h.1
    (fun k => by
      by_cases z : k < 0
      · exact (h.2.1 k z).1
      · rw [h.2.2 k (by omega)]; exact Finset.subset_univ H)
    fun k => Finset.subset_univ _
  have neg : ∀ v ∉ H, t v ≤ 0 := fun v hv => (ht v (Finset.mem_univ v) hv).2 fun k hk => by
    rw [h.2.2 k hk]; exact Finset.mem_univ v
  exact (y.lastMin t ⟨le_antisymm (neg _ aH.2) ((ht _ (Finset.mem_univ _) aH.2).1 fun k hk =>
    (h.2.1 k hk).2), neg⟩).trans le

/-- Every integer window that extends far enough on both sides has the affine
optimal cost, and an optimum equal to the core on any prescribed interval. -/
theorem windows (b : Balanced N q m lo hi L H) {first down up last : Fin N.n → ℤ}
    (y : Layers N D q L H first down up last) (a c : ℤ) :
    ∃ R : ℕ, ∀ A B : ℤ, A ≤ -R → R ≤ B →
      (∀ X, N.framed A B X →
        -(A : ℚ) * lo + B * hi + N.charges D q L H first down up last ≤ N.total D X) ∧
      ∃ W, N.framed A B W ∧ (∀ k, a ≤ k → k < c → W k = core N D L H down up k) ∧
        N.total D W = -(A : ℚ) * lo + B * hi + N.charges D q L H first down up last := by
  obtain ⟨T, gT, okT, eT, near⟩ := middleCost (D := D) b down up a c
  obtain ⟨R1, h1⟩ := splitWindow (D := D) b (N.charges D q L H first down up last)
  obtain ⟨R2, h2⟩ := joinWindow (D := D) b.valL b.valH b.optL.1 b.optH.1
    (startsOpening b.optL.1 y.starts) gT okT (stopsClosing b.optH.1 y.stops) a c
  refine ⟨R1 + R2, fun A B hA hB => ⟨fun X fr => ?_, ?_⟩⟩
  · by_contra bad
    push Not at bad
    obtain ⟨Y, T', Z, oY, gT', okT', cZ, le⟩ := h1 A B (by omega) (by omega) X fr bad.le
    have x1 := openingBound y b.optL.1 oY
    have x2 := closingBound y b.optH.1 cZ
    obtain ⟨t, u, x3⟩ := excessPieces (D := D) b gT' okT'
    have x4 := (middleBound (D := D) b gT').1
    have x5 := y.downMin t
    have x6 := y.upMin u
    unfold Net.charges at bad
    linarith
  · obtain ⟨W, fr, eq, cost⟩ := h2 A B (by omega) (by omega)
    refine ⟨W, fr, fun k h h' => (eq k h h').trans (near k h h'), ?_⟩
    rw [cost, eT]
    unfold Net.charges
    ring

end DynamicFlows
end
end
