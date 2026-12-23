/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DynamicFlows.Descent
public import DynamicFlows.Arith

/-!
# The minimum cut and descent routines run in polynomial time

Every loop is a list fold whose accumulator grows by a polynomially bounded
amount per step, so the fold rule for `PolyTime` applies to each of them.
-/

@[expose] public section
noncomputable section
namespace DynamicFlows

/-! ### Polynomially bounded numbers -/

/-- A number bounded by a polynomial in the size of the argument. -/
def PolyBound {α : Type*} [Enc α] (G : α → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ a, G a ≤ q.eval (size a)

namespace PolyBound
variable {α β γ : Type*} [Enc α] [Enc β] [Enc γ] {F G : α → ℕ}

theorem const (c : ℕ) : PolyBound fun _ : α => c := ⟨.C c, by simp⟩

theorem of_le (hG : PolyBound G) (h : ∀ a, F a ≤ G a) : PolyBound F :=
  let ⟨q, hq⟩ := hG
  ⟨q, fun a => (h a).trans (hq a)⟩

theorem add (hF : PolyBound F) (hG : PolyBound G) : PolyBound fun a => F a + G a :=
  let ⟨p, hp⟩ := hF
  let ⟨q, hq⟩ := hG
  ⟨p + q, fun a => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp a) (hq a)⟩

theorem mul (hF : PolyBound F) (hG : PolyBound G) : PolyBound fun a => F a * G a :=
  let ⟨p, hp⟩ := hF
  let ⟨q, hq⟩ := hG
  ⟨p * q, fun a => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp a) (hq a)⟩

theorem size {f : α → β} (hf : PolyTime f) : PolyBound fun a => size (f a) := hf.size_le

theorem length {l : α → List β} (hl : PolyTime l) : PolyBound fun a => (l a).length :=
  (size hl).of_le fun _ => (length_le_size _).le

end PolyBound

section folds
variable {α β γ : Type*}

theorem size_foldl_le [Enc γ] (f : γ → β → γ) (G : ℕ) (l : List β)
    (h : ∀ b ∈ l, ∀ s, size (f s b) ≤ size s + G) :
    ∀ s, size (l.foldl f s) ≤ size s + l.length * G := by
  induction l with
  | nil => intro s; simp
  | cons b l ih =>
    intro s
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (f s b)
    have h2 := h b List.mem_cons_self s
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Folds whose accumulator grows by a polynomially bounded amount. -/
theorem PolyTime.foldl_grow [Enc α] [Enc β] [Enc γ] {l : α → List β} {i : α → γ} {g : α → γ → β → γ}
    (hg : PolyTime fun p : α × γ × β => g p.1 p.2.1 p.2.2) (hl : PolyTime l)
    (hi : PolyTime i) {G : α → ℕ} (hG : PolyBound G)
    (h : ∀ a, ∀ b ∈ l a, ∀ s, size (g a s b) ≤ size s + G a) :
    PolyTime fun a => (l a).foldl (g a) (i a) := by
  obtain ⟨q, hq⟩ := (PolyBound.size hi).add ((PolyBound.length hl).mul hG)
  refine PolyTime.foldl_of_prefix hg hl hi q fun a t ht => le_trans ?_ (hq a)
  refine (size_foldl_le (g a) (G a) t (fun b hb => h a b (ht.subset hb)) _).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht.length_le) _

theorem foldl_congr_mem {f g : γ → β → γ} (l : List β)
    (h : ∀ b ∈ l, ∀ s, f s b = g s b) : ∀ s, l.foldl f s = l.foldl g s := by
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih =>
    intro s
    rw [List.foldl_cons, List.foldl_cons, h b List.mem_cons_self]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

end folds

/-! ### Matrices and vectors rebuilt over a range -/

theorem size_map_range {β γ : Type*} [Enc β] [Enc γ] (d : β) (b : ℕ) (l : List β) :
    ∀ (n : ℕ) (f : ℕ → γ), (∀ j, size (f j) ≤ size (l.getD j d) + b) →
      size ((List.range n).map f) ≤ size l + n * (1 + size d + b) := by
  induction l with
  | nil =>
    intro n f h
    have key : ∀ m : List ℕ, size (m.map f) ≤ 1 + m.length * (1 + size d + b) := by
      intro m
      induction m with
      | nil => simp
      | cons x m ih =>
        have := h x
        simp only [List.getD_nil] at this
        rw [List.map_cons, size_cons, List.length_cons, Nat.succ_mul]
        omega
    simpa using key (List.range n)
  | cons x l ih =>
    intro n f h
    cases n with
    | zero => simp; omega
    | succ n =>
      have h0 := h 0
      have h1 := ih n (fun j => f (j + 1)) fun j => by simpa using h (j + 1)
      simp only [List.getD_cons_zero] at h0
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, size_cons, size_cons,
        Nat.succ_mul]
      simp only [Function.comp_def, Nat.succ_eq_add_one]
      omega

/-- Growth of an `n` by `n` matrix whose entries grow by at most `b`. -/
def spread (n b : ℕ) : ℕ :=
  n * (1 + size ([] : List ℕ) + n * (1 + size (0 : ℕ) + b))

theorem size_table {n b : ℕ} (r : List (List ℕ)) (f : ℕ → ℕ → ℕ)
    (h : ∀ i j, size (f i j) ≤ size (at2 r i j) + b) :
    size (table n f) ≤ size r + spread n b :=
  size_map_range [] _ r n _ fun i => size_map_range 0 b (r.getD i []) n _ (h i)

theorem spread_mono {n b b' : ℕ} (h : b ≤ b') : spread n b ≤ spread n b' := by
  unfold spread; gcongr

/-! ### Growth in the minimum cut routine -/

/-- The edges tried by the search, `n` rounds over all pairs. -/
def tries (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun _ => pairs n

/-- Size bound for the search tree, independent of the matrix. -/
def treeBound (n s : ℕ) : ℕ :=
  size [(s, s)] + (tries n).length * (1 + size (tries n))

theorem size_grow (r : List (List ℕ)) (a : ℕ) (L : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    size (grow r a L e) ≤ size L + (1 + size e) := by
  have := size_prod e
  unfold grow
  split
  · rw [size_cons, size_pair]; omega
  · omega

theorem size_reach (n : ℕ) (r : List (List ℕ)) (a s : ℕ) :
    size (reach n r a s) ≤ treeBound n s :=
  size_foldl_le _ _ _ (fun e he L => (size_grow r a L e).trans (by
    have := size_mem he; unfold tries; omega)) _

theorem size_reroute (n a : ℕ) (r : List (List ℕ)) (u v : ℕ) :
    size (reroute n a r u v) ≤ size r + spread n (size a) := by
  refine size_table r _ fun i j => ?_
  have h1 := size_nat_mono (Nat.sub_le (at2 r i j) a)
  have h2 := size_add_le (at2 r i j) a
  split
  · omega
  · split <;> omega

theorem size_pull (n a : ℕ) (p : ℕ × List (List ℕ)) (e : ℕ × ℕ) :
    size (pull n a p e) ≤ size p + (size e + spread n (size a)) := by
  have h1 := size_reroute n a p.2 e.2 e.1
  have h2 := size_prod e
  have h3 := size_prod p
  unfold pull
  split
  · rw [size_pair]; omega
  · omega

/-- Growth of the residual matrix in one augmentation. -/
def augBound (n s t b : ℕ) : ℕ :=
  1 + size t + treeBound n s * (treeBound n s + spread n b)

theorem size_aug {n s t k K : ℕ} (r : List (List ℕ)) (h : k ≤ K) :
    size (aug n s t r k) ≤ size r + augBound n s t (size (2 ^ K)) := by
  unfold aug
  split
  · have h0 := size_reach n r (2 ^ k) s
    have h1 := size_foldl_le (pull n (2 ^ k)) (treeBound n s + spread n (size (2 ^ K)))
      (reach n r (2 ^ k) s) (fun e he p => (size_pull n _ p e).trans (by
        have := size_mem he
        have := spread_mono (n := n) (size_nat_mono (Nat.pow_le_pow_right two_pos h))
        omega)) (t, r)
    have h2 := Nat.mul_le_mul_right (treeBound n s + spread n (size (2 ^ K)))
      ((length_le_size (reach n r (2 ^ k) s)).le.trans h0)
    have h3 := size_prod ((reach n r (2 ^ k) s).foldl (pull n (2 ^ k)) (t, r))
    have h5 := size_pair t r
    have h4 := size_pos ((reach n r (2 ^ k) s).foldl (pull n (2 ^ k)) (t, r)).1
    unfold augBound
    generalize treeBound n s * (treeBound n s + spread n (size (2 ^ K))) = A at *
    generalize (reach n r (2 ^ k) s).length *
      (treeBound n s + spread n (size (2 ^ K))) = B at *
    omega
  · omega

/-! ### The minimum cut routine -/

section cuts
variable {α : Type*} [Enc α] {n B K : α → Unary} {r w : α → List (List ℕ)} {s t k : α → ℕ}

theorem PolyTime.table {f : α → ℕ → ℕ → ℕ} (hn : PolyTime n)
    (hf : PolyTime fun p : α × ℕ × ℕ => f p.1 p.2.1 p.2.2) :
    PolyTime fun a => DynamicFlows.table (n a).val (f a) := by
  unfold DynamicFlows.table
  refine PolyTime.map (f := fun a i => (List.range (n a).val).map fun j => f a i j) (hf := ?_)
    (hl := by fun_prop)
  exact PolyTime.map (f := fun (p : α × ℕ) j => f p.1 p.2 j)
    (hf := hf.comp' (f := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) (by fun_prop))
    (hl := by fun_prop)

@[fun_prop]
theorem PolyTime.at2 {i j : α → ℕ} (hr : PolyTime r) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun a => DynamicFlows.at2 (r a) (i a) (j a) := by
  unfold DynamicFlows.at2; fun_prop

@[fun_prop]
theorem PolyTime.pairs (hn : PolyTime n) : PolyTime fun a => DynamicFlows.pairs (n a).val := by
  unfold DynamicFlows.pairs
  refine PolyTime.flatMap (f := fun a u => (List.range (n a).val).map fun v => (u, v)) (hf := ?_)
    (hl := by fun_prop)
  exact PolyTime.map (f := fun (p : α × ℕ) v => (p.2, v)) (hf := by fun_prop) (hl := by fun_prop)

@[fun_prop]
theorem PolyTime.tries (hn : PolyTime n) : PolyTime fun a => DynamicFlows.tries (n a).val := by
  unfold DynamicFlows.tries
  exact PolyTime.flatMap (f := fun a _ => DynamicFlows.pairs (n a).val) (hf := by fun_prop)
    (hl := by fun_prop)

theorem PolyBound.val (hn : PolyTime n) : PolyBound fun a => (n a).val :=
  (PolyBound.length (l := fun a => List.range (n a).val) (by fun_prop)).of_le (by simp)

theorem PolyBound.treeBound (hn : PolyTime n) (hs : PolyTime s) :
    PolyBound fun a => DynamicFlows.treeBound (n a).val (s a) :=
  (PolyBound.size (f := fun a => [(s a, s a)]) (by fun_prop)).add
    ((PolyBound.length hn.tries).mul ((PolyBound.const 1).add (PolyBound.size hn.tries)))

theorem PolyBound.spread {b : α → ℕ} (hn : PolyTime n) (hb : PolyBound b) :
    PolyBound fun a => DynamicFlows.spread (n a).val (b a) :=
  (PolyBound.val hn).mul ((PolyBound.const _).add
    ((PolyBound.val hn).mul ((PolyBound.const _).add hb)))

theorem PolyTime.grow {L : α → List (ℕ × ℕ)} {e : α → ℕ × ℕ} (hr : PolyTime r)
    (hk : PolyTime k) (hL : PolyTime L) (he : PolyTime e) :
    PolyTime fun a => DynamicFlows.grow (r a) (k a) (L a) (e a) := by
  have h : PolyTime fun a => (L a).map Prod.fst :=
    hL.map (f := fun _ p => p.1) (hf := PolyTime.id'.snd.fst)
  exact PolyTime.ite ((PolyTime.decide_mem he.fst h).decide_and
    ((PolyTime.decide_mem he.snd h).decide_not.decide_and
      (hk.decide_le (hr.at2 he.fst he.snd)))) ((he.snd.pair he.fst).cons hL) hL

@[fun_prop]
theorem PolyTime.reach (hn : PolyTime n) (hr : PolyTime r) (hk : PolyTime k)
    (hs : PolyTime s) :
    PolyTime fun a => DynamicFlows.reach (n a).val (r a) (k a) (s a) := by
  refine PolyTime.foldl_grow (l := fun a => DynamicFlows.tries (n a).val)
    (i := fun a => [(s a, s a)]) (g := fun a => DynamicFlows.grow (r a) (k a))
    (G := fun a => 1 + DynamicFlows.size (DynamicFlows.tries (n a).val))
    ?_ hn.tries (by fun_prop) ((PolyBound.const 1).add (PolyBound.size hn.tries)) ?_
  · exact (hr.comp' PolyTime.id'.fst).grow (hk.comp' PolyTime.id'.fst)
      PolyTime.id'.snd.fst PolyTime.id'.snd.snd
  · intro a e he L
    have := size_mem he
    exact (size_grow _ _ L e).trans (by omega)

@[fun_prop]
theorem PolyTime.reroute {u v : α → ℕ} (hn : PolyTime n) (hk : PolyTime k) (hr : PolyTime r)
    (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun a => DynamicFlows.reroute (n a).val (k a) (r a) (u a) (v a) := by
  unfold DynamicFlows.reroute
  exact PolyTime.table hn (by fun_prop)

/-- One augmentation with threshold `m`. -/
theorem PolyTime.walk {m : α → ℕ} (hn : PolyTime n) (hs : PolyTime s) (ht : PolyTime t)
    (hr : PolyTime r) (hm : PolyTime m) :
    PolyTime fun a => if t a ∈ (DynamicFlows.reach (n a).val (r a) (m a) (s a)).map Prod.fst then
      ((DynamicFlows.reach (n a).val (r a) (m a) (s a)).foldl (pull (n a).val (m a))
        (t a, r a)).2 else r a := by
  have hT := hn.reach hr hm hs
  have hf : PolyTime fun a =>
      (DynamicFlows.reach (n a).val (r a) (m a) (s a)).foldl (pull (n a).val (m a))
        (t a, r a) := by
    refine PolyTime.foldl_grow (g := fun a => pull (n a).val (m a))
      (i := fun a => (t a, r a)) ?_ hT (by fun_prop)
      ((PolyBound.size hT).add (PolyBound.spread hn (PolyBound.size hm))) ?_
    · unfold pull
      have h := PolyTime.reroute (α := α × (ℕ × List (List ℕ)) × ℕ × ℕ)
        (n := fun p => n p.1) (k := fun p => m p.1) (r := fun p => p.2.1.2)
        (u := fun p => p.2.2.2) (v := fun p => p.2.2.1) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop)
      exact PolyTime.ite (PolyTime.decide_eq (by fun_prop) (by fun_prop))
        (PolyTime.pair (by fun_prop) h) (by fun_prop)
    · intro a e he p
      have := size_mem he
      exact (size_pull _ _ p e).trans (by omega)
  exact PolyTime.ite (PolyTime.decide_mem ht (hT.map (f := fun _ p => p.1) (hf := by fun_prop)))
    hf.snd hr

theorem PolyTime.aug (hn : PolyTime n) (hs : PolyTime s) (ht : PolyTime t) (hr : PolyTime r)
    (hk : PolyTime k) (hK : PolyTime K) :
    PolyTime fun a =>
      DynamicFlows.aug (n a).val (s a) (t a) (r a) (min (k a) (K a).val) :=
  PolyTime.walk hn hs ht hr (PolyTime.two_pow (hk.mk_min hK))

theorem PolyTime.scales (hn : PolyTime n) (hK : PolyTime K) :
    PolyTime fun a => DynamicFlows.scales (n a).val (K a).val := by
  unfold DynamicFlows.scales
  refine PolyTime.flatMap
    (f := fun a k => (List.range (2 * (n a).val * (n a).val)).map fun _ => (K a).val - 1 - k)
    (hf := ?_)
    (hl := by fun_prop)
  have h : PolyTime fun p : α × ℕ => n p.1 := hn.comp' PolyTime.id'.fst
  exact PolyTime.map (f := fun (p : α × ℕ) (_ : ℕ) => (K p.1).val - 1 - p.2) (hf := by fun_prop)
    (hl := PolyTime.range (((PolyTime.const' (Unary.mk 2)).mk_mul h).mk_mul h))

theorem PolyBound.augBound {b : α → ℕ} (hn : PolyTime n) (hs : PolyTime s) (ht : PolyTime t)
    (hb : PolyBound b) :
    PolyBound fun a => DynamicFlows.augBound (n a).val (s a) (t a) (b a) :=
  ((PolyBound.const 1).add (PolyBound.size ht)).add ((PolyBound.treeBound hn hs).mul
    ((PolyBound.treeBound hn hs).add (PolyBound.spread hn hb)))

theorem PolyTime.residual (hn : PolyTime n) (hK : PolyTime K) (hw : PolyTime w)
    (hs : PolyTime s) (ht : PolyTime t) :
    PolyTime fun a => DynamicFlows.residual (n a).val (K a).val (w a) (s a) (t a) := by
  have hp : PolyTime fun a => 2 ^ (K a).val := PolyTime.two_pow hK
  have hg := PolyTime.aug (α := α × List (List ℕ) × ℕ) (n := fun p => n p.1)
    (s := fun p => s p.1) (t := fun p => t p.1) (r := fun p => p.2.1) (k := fun p => p.2.2)
    (K := fun p => K p.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  have h := PolyTime.foldl_grow
    (g := fun a r k => DynamicFlows.aug (n a).val (s a) (t a) r (min k (K a).val))
    hg (hn.scales hK) hw (PolyBound.augBound hn hs ht (PolyBound.size hp))
    fun a k _ r => size_aug r (min_le_right k (K a).val)
  refine h.congr fun a => foldl_congr_mem _ (fun k hk r => ?_) _
  simp only [DynamicFlows.scales, List.mem_flatMap, List.mem_map, List.mem_range] at hk
  obtain ⟨j, _, _, _, rfl⟩ := hk
  rw [min_eq_left (by omega)]

/-- The minimum cut routine runs in polynomial time when the number of
vertices and the number of bits are given in unary. -/
theorem PolyTime.minCut (hn : PolyTime n) (hK : PolyTime K) (hw : PolyTime w)
    (hs : PolyTime s) (ht : PolyTime t) :
    PolyTime fun a => DynamicFlows.minCut (n a).val (K a).val (w a) (s a) (t a) := by
  have hT := hn.reach (hn.residual hK hw hs ht) (PolyTime.const' 1) hs
  have hL := hT.map (f := fun _ p => p.1) (hf := by fun_prop)
  exact PolyTime.map (hl := hn.range)
    (hf := PolyTime.decide_mem PolyTime.id'.snd (hL.comp' PolyTime.id'.fst))

end cuts

/-! ### The descent routine -/

section descent
variable {α : Type*} [Enc α] {n B K R : α → Unary} {E : α → List Arc} {t : α → List ℤ}
  {k : α → ℕ}

@[fun_prop]
theorem PolyTime.pot {i : α → ℕ} (ht : PolyTime t) (hi : PolyTime i) :
    PolyTime fun a => DynamicFlows.pot (t a) (i a) := by
  unfold DynamicFlows.pot; fun_prop

@[fun_prop]
theorem PolyTime.energy (hE : PolyTime E) (ht : PolyTime t) :
    PolyTime fun a => DynamicFlows.energy (E a) (DynamicFlows.pot (t a)) := by
  unfold DynamicFlows.energy
  exact (PolyTime.map (f := fun a (e : Arc) => (e.2.2.1 : ℤ) * max 0
    (DynamicFlows.pot (t a) e.2.1 - DynamicFlows.pot (t a) e.1 - e.2.2.2))
    (hf := by fun_prop) (hl := hE)).int_sum

@[fun_prop]
theorem PolyTime.hinge {c : α → ℕ} {d x : α → ℤ} (hc : PolyTime c) (hd : PolyTime d)
    (hx : PolyTime x) : PolyTime fun a => DynamicFlows.hinge (c a) (d a) (x a) := by
  unfold DynamicFlows.hinge; fun_prop

theorem PolyTime.dip {e : α → Arc} {m : α → ℤ} (he : PolyTime e) (ht : PolyTime t)
    (hm : PolyTime m) : PolyTime fun a => DynamicFlows.dip (e a) (t a) (m a) := by
  unfold DynamicFlows.dip; fun_prop

theorem PolyTime.bend {e : α → Arc} {m : α → ℤ} (he : PolyTime e) (ht : PolyTime t)
    (hm : PolyTime m) : PolyTime fun a => DynamicFlows.bend (e a) (t a) (m a) := by
  unfold DynamicFlows.bend; fun_prop

theorem PolyTime.share {e : α → Arc} {m : α → ℤ} {u v : α → ℕ} (hn : PolyTime n)
    (ht : PolyTime t) (hm : PolyTime m) (he : PolyTime e) (hu : PolyTime u) (hv : PolyTime v) :
    PolyTime fun a => DynamicFlows.share (n a).val (t a) (m a) (e a) (u a) (v a) :=
  have h0 : PolyTime fun _ : α => 0 := PolyTime.const' 0
  have h1 := he.dip ht hm
  ((PolyTime.ite ((hu.decide_eq he.snd.fst).decide_and (hv.decide_eq he.fst))
    (he.bend ht hm) h0).add
  (PolyTime.ite ((hu.decide_eq he.snd.fst).decide_and
    (hv.decide_eq (hn.val.add (PolyTime.const' 1)))) h1 h0)).add
  (PolyTime.ite ((hu.decide_eq hn.val).decide_and (hv.decide_eq he.fst)) h1 h0)

/-- Rebuild a matrix whose entries are sums over a list. -/
theorem PolyTime.table_sum {β : Type*} [Enc β] {l : α → List β} {g : α → β → ℕ → ℕ → ℕ}
    (hn : PolyTime n) (hl : PolyTime l)
    (hg : PolyTime fun q : (α × ℕ × ℕ) × β => g q.1.1 q.2 q.1.2.1 q.1.2.2) :
    PolyTime fun a => DynamicFlows.table (n a).val
      fun u v => ((l a).map fun e => g a e u v).sum :=
  PolyTime.table (f := fun a u v => ((l a).map fun e => g a e u v).sum) hn
    (PolyTime.sum (PolyTime.map (l := fun p : α × ℕ × ℕ => l p.1)
      (f := fun p e => g p.1 e p.2.1 p.2.2) (hf := hg) (hl := hl.comp' PolyTime.id'.fst)))

theorem PolyTime.weight {m : α → ℤ} (hn : PolyTime n) (hE : PolyTime E) (ht : PolyTime t)
    (hm : PolyTime m) :
    PolyTime fun a => DynamicFlows.weight (n a).val (E a) (t a) (m a) := by
  have h1 : PolyTime fun q : (α × ℕ × ℕ) × Arc => q.1.1 := by fun_prop
  have h2 : PolyTime fun q : (α × ℕ × ℕ) × Arc => q.1.2.1 := by fun_prop
  have h3 : PolyTime fun q : (α × ℕ × ℕ) × Arc => q.1.2.2 := by fun_prop
  have h4 : PolyTime fun q : (α × ℕ × ℕ) × Arc => q.2 := by fun_prop
  have h := PolyTime.share (hn.comp' h1) (ht.comp' h1) (hm.comp' h1) h4 h2 h3
  exact PolyTime.table_sum (n := fun a => ⟨(n a).val + 2⟩)
    (g := fun a e u v => DynamicFlows.share (n a).val (t a) (m a) e u v)
    (hn.mk_add (PolyTime.const' (Unary.mk 2))) hE h

/-- Growth of the potential in one candidate move. -/
def moveBound (n K : ℕ) : ℕ :=
  n * (1 + size (0 : ℤ) + (size (2 ^ K) + size (0 : ℤ) + 20))

theorem size_cand {n B k K : ℕ} (E : List Arc) (t : List ℤ) (h : k ≤ K) :
    size (cand n B E t k) ≤ size t + moveBound n K := by
  refine size_map_range 0 _ t n _ fun i => ?_
  have h0 : ∀ x : ℤ, size x ≤ size (2 ^ K) + size (0 : ℤ) + 10 →
      size (pot t i + x) ≤ size (t.getD i 0) + (size (2 ^ K) + size (0 : ℤ) + 20) := by
    intro x hx
    have := size_int_add_le (t.getD i 0) x
    unfold pot
    omega
  apply h0
  split
  · have h1 : size (((2 ^ k : ℕ)) : ℤ) = 6 + size (2 ^ k) := size_int _
    have h2 := size_nat_mono (Nat.pow_le_pow_right two_pos h)
    push_cast at h1
    omega
  · omega

theorem size_improve (n K B : ℕ) (E : List Arc) (t : List ℤ) :
    size (improve n K B E t) ≤ size t + moveBound n K := by
  have key : ∀ (l : List ℕ), (∀ k ∈ l, k ≤ K) → ∀ b, size b ≤ size t + moveBound n K →
      size (l.foldl (better n B E t) b) ≤ size t + moveBound n K := by
    intro l
    induction l with
    | nil => exact fun _ b hb => hb
    | cons k l ih =>
      intro h b hb
      refine ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _ ?_
      unfold better
      split
      · exact size_cand E t (h k List.mem_cons_self)
      · exact hb
  exact key _ (fun k hk => (List.mem_range.mp hk).le) t (Nat.le_add_right _ _)

/-- Raise a set of vertices by `m`. -/
theorem PolyTime.lift {S : α → List Bool} {m : α → ℤ} (hn : PolyTime n) (ht : PolyTime t)
    (hS : PolyTime S) (hm : PolyTime m) :
    PolyTime fun a => (List.range (n a).val).map fun i =>
      DynamicFlows.pot (t a) i + if (S a).getD i false = true then m a else 0 := by
  refine PolyTime.map (f := fun a i => DynamicFlows.pot (t a) i +
    if (S a).getD i false = true then m a else 0) (hf := ?_) (hl := by fun_prop)
  exact PolyTime.int_add (by fun_prop)
    (PolyTime.ite (PolyTime.decide_coe (by fun_prop)) (by fun_prop) (by fun_prop))

theorem PolyTime.cand (hn : PolyTime n) (hB : PolyTime B) (hE : PolyTime E) (ht : PolyTime t)
    (hk : PolyTime k) (hK : PolyTime K) :
    PolyTime fun a =>
      DynamicFlows.cand (n a).val (B a).val (E a) (t a) (min (k a) (K a).val) := by
  have hp : PolyTime fun a => (2 : ℤ) ^ min (k a) (K a).val :=
    PolyTime.congr (PolyTime.intCast (PolyTime.two_pow (hk.mk_min hK)))
      fun a => by push_cast; rfl
  exact hn.lift ht (PolyTime.minCut (n := fun a => ⟨(n a).val + 2⟩)
    (hn.mk_add (PolyTime.const' (Unary.mk 2))) hB (hn.weight hE ht hp) hn.val
    (hn.val.add (PolyTime.const' 1))) hp

theorem PolyBound.moveBound (hn : PolyTime n) (hK : PolyTime K) :
    PolyBound fun a => DynamicFlows.moveBound (n a).val (K a).val := by
  have hp : PolyTime fun a => 2 ^ (K a).val := PolyTime.two_pow hK
  have h0 := PolyBound.const (α := α) (DynamicFlows.size (0 : ℤ))
  have h1 := PolyBound.const (α := α) (1 + DynamicFlows.size (0 : ℤ))
  exact PolyBound.of_le ((PolyBound.val hn).mul
    (h1.add (((PolyBound.size hp).add h0).add (PolyBound.const 20)))) fun a => le_rfl

@[fun_prop]
theorem PolyTime.improve (hn : PolyTime n) (hK : PolyTime K) (hB : PolyTime B)
    (hE : PolyTime E) (ht : PolyTime t) :
    PolyTime fun a => DynamicFlows.improve (n a).val (K a).val (B a).val (E a) (t a) := by
  refine PolyTime.congr (f := fun a => (List.range (K a).val).foldl
    (fun b k => better (n a).val (B a).val (E a) (t a) b (min k (K a).val)) (t a)) ?_ ?_
  · refine PolyTime.foldl_grow
      (g := fun a b k => better (n a).val (B a).val (E a) (t a) b (min k (K a).val))
      ?_ (by fun_prop) ht ((PolyBound.size ht).add (PolyBound.moveBound hn hK)) ?_
    · have h := PolyTime.cand (α := α × List ℤ × ℕ) (n := fun p => n p.1) (B := fun p => B p.1)
        (E := fun p => E p.1) (t := fun p => t p.1) (k := fun p => p.2.2) (K := fun p => K p.1)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      have h1 : PolyTime fun p : α × List ℤ × ℕ => E p.1 := by fun_prop
      have h2 : PolyTime fun p : α × List ℤ × ℕ => p.2.1 := by fun_prop
      exact PolyTime.ite (PolyTime.int_decide_lt (h1.energy h) (h1.energy h2)) h h2
    · intro a k _ b
      unfold better
      split
      · exact (size_cand (E a) (t a) (min_le_right k (K a).val)).trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _
  · intro a
    refine foldl_congr_mem _ (fun k hk b => ?_) _
    rw [min_eq_left (List.mem_range.mp hk).le]

/-- The descent routine runs in polynomial time when the number of vertices
and the three bit counts are given in unary. -/
@[fun_prop]
theorem PolyTime.descend (hn : PolyTime n) (hK : PolyTime K) (hB : PolyTime B)
    (hR : PolyTime R) (hE : PolyTime E) (ht : PolyTime t) :
    PolyTime fun a =>
      DynamicFlows.descend (n a).val (K a).val (B a).val (R a).val (E a) (t a) := by
  unfold DynamicFlows.descend
  refine PolyTime.foldl_grow
    (g := fun a t (_ : ℕ) => DynamicFlows.improve (n a).val (K a).val (B a).val (E a) t)
    (l := fun a => List.range ((n a).val * (K a).val * (R a).val))
    (by fun_prop) (PolyTime.range ((hn.mk_mul hK).mk_mul hR)) ?_ (PolyBound.moveBound hn hK)
    fun a _ _ t => size_improve _ _ _ _ t
  exact PolyTime.map (f := fun a i => DynamicFlows.pot (t a) i) (hf := by fun_prop)
    (hl := by fun_prop)

end descent

end DynamicFlows
