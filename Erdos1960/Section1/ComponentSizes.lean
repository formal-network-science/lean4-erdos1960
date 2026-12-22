module

public import Erdos1960.Model.Count
public import Erdos1960.Section1.Subtrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 1: graphs whose components have at most `d` points

A graph on `q d + r` points, `r < d`, whose components have at most `d` points has at most
`q binom(d, 2) + binom(r, 2)` edges, and `q` complete graphs of order `d` and one of order `r`
have this number of edges. -/

@[expose] public section

namespace Erdos1960

open Section1

open Finset

/-- `q binom(d, 2) + binom(r, 2)`, where `n = q d + r` and `r < d`: the number of edges of `q`
complete graphs of order `d` and of one complete graph of order `r`. -/
def Section1.blockEdges (d n : ℕ) : ℕ :=
  n / d * d.choose 2 + (n % d).choose 2

/-- The number of edges for `n = q d + r` with `r < d`. -/
theorem Section1.blockEdges_mul_add {d q r : ℕ} (hr : r < d) :
    blockEdges d (q * d + r) = q * d.choose 2 + r.choose 2 := by
  have hd : 0 < d := by omega
  rw [blockEdges, Nat.mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hd,
    Nat.div_eq_of_lt hr, Nat.add_zero]

/-- A complete graph of order `a ≤ d` can be joined to the others: to fill the blocks one after
another gives the largest number of edges. -/
theorem Section1.choose_two_add_blockEdges_le {d a : ℕ} (hd : 0 < d) (ha : a ≤ d) (m : ℕ) :
    a.choose 2 + blockEdges d m ≤ blockEdges d (a + m) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < d ∧ m = q * d + r :=
    ⟨m / d, m % d, Nat.mod_lt _ hd, (Nat.div_add_mod' m d).symm⟩
  rw [blockEdges_mul_add hr]
  rcases Nat.lt_or_ge (a + r) d with h | h
  · rw [show a + (q * d + r) = q * d + (a + r) by ring, blockEdges_mul_add h]
    have h1 : a.choose 2 + r.choose 2 ≤ (a + r).choose 2 := by
      rw [← Nat.cast_le (α := ℚ)]
      push_cast [Nat.cast_choose_two]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (Nat.cast_nonneg (α := ℚ) r)]
    omega
  · obtain ⟨s, hs⟩ : ∃ s, a + r = d + s := ⟨a + r - d, by omega⟩
    rw [show a + (q * d + r) = (q + 1) * d + s by rw [add_mul, one_mul]; omega,
      blockEdges_mul_add (by omega : s < d)]
    have h1 : a.choose 2 + r.choose 2 ≤ d.choose 2 + s.choose 2 := by
      have h2 : (s : ℚ) = a + r - d := by
        have : ((a + r : ℕ) : ℚ) = ((d + s : ℕ) : ℚ) := by rw [hs]
        push_cast at this; linarith
      have h3 : (a : ℚ) ≤ d := by exact_mod_cast ha
      have h4 : (r : ℚ) ≤ d := by exact_mod_cast hr.le
      rw [← Nat.cast_le (α := ℚ)]
      push_cast [Nat.cast_choose_two, h2]
      nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]
    rw [add_mul, one_mul]
    omega

/-- Complete graphs of orders at most `d` with `n` points together have at most
`blockEdges d n` edges. -/
theorem Section1.sum_choose_two_le_blockEdges {ι : Type*} (s : Finset ι) (a : ι → ℕ) {d : ℕ}
    (hd : 0 < d) (ha : ∀ i ∈ s, a i ≤ d) :
    ∑ i ∈ s, (a i).choose 2 ≤ blockEdges d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add_left (ih fun j hj => ha j (mem_insert_of_mem hj)) _).trans
      (choose_two_add_blockEdges_le hd (ha i (mem_insert_self _ _)) _)

/-- A graph has at most `binom(v, 2)` edges, where `v` is the number of its points. -/
theorem Section1.ncard_edgeSet_le_choose_two {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, Nat.card_eq_fintype_card]
  exact SimpleGraph.card_edgeFinset_le_card_choose_two

/-- A graph whose components have at most `d` points has at most `blockEdges d n` edges. -/
theorem Section1.ncard_edgeSet_le_blockEdges {n d : ℕ} (hd : 0 < d) (G : SimpleGraph (Fin n))
    (h : ∀ C : G.ConnectedComponent, C.supp.ncard ≤ d) :
    G.edgeSet.ncard ≤ blockEdges d n := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  have h1 : ∑ C : G.ConnectedComponent, C.supp.ncard = n := by
    rw [G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← G.sum_connectedComponent_ncard_edgeSet]
  calc _ ≤ ∑ C : G.ConnectedComponent, C.supp.ncard.choose 2 := sum_le_sum fun C _ =>
        (ncard_edgeSet_le_choose_two _).trans_eq (by rw [← Nat.card_coe_set_eq C.supp]; rfl)
    _ ≤ blockEdges d (∑ C : G.ConnectedComponent, C.supp.ncard) :=
        sum_choose_two_le_blockEdges _ _ hd fun C _ => h C
    _ = _ := by rw [h1]

/-- Complete graphs of order `d` on the points `0, …, d - 1`, on the points `d, …, 2d - 1`, and so
on, and a complete graph on the rest. -/
def Section1.blockGraph (d n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val / d = j.val / d
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The components of `blockGraph d n` have at most `d` points. -/
theorem Section1.blockGraph_component_le {d : ℕ} (hd : 0 < d) (n : ℕ)
    (C : (blockGraph d n).ConnectedComponent) : C.supp.ncard ≤ d := by
  obtain ⟨v, rfl⟩ := C.exists_rep
  have h1 : ∀ {u w : Fin n}, (blockGraph d n).Walk u w → u.val / d = w.val / d := by
    intro u w p
    induction p with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  have h2 : ∀ u ∈ ((blockGraph d n).connectedComponentMk v).supp, u.val / d = v.val / d :=
    fun u hu => (SimpleGraph.ConnectedComponent.eq.1 hu).elim h1
  have h3 : Set.InjOn (fun u : Fin n => u.val % d)
      ((blockGraph d n).connectedComponentMk v).supp := by
    intro u hu w hw h
    refine Fin.ext ?_
    rw [← Nat.div_add_mod u.val d, ← Nat.div_add_mod w.val d, h2 u hu, h2 w hw]
    exact congrArg _ h
  refine (Set.ncard_le_ncard_of_injOn (t := (range d : Set ℕ)) _ (fun u _ => ?_) h3
    (Set.toFinite _)).trans_eq (by rw [Set.ncard_coe_finset, card_range])
  exact mem_coe.2 (mem_range.2 (Nat.mod_lt _ hd))

/-- One more point is joined to the `n % d` points of its block. -/
theorem Section1.blockEdges_succ {d : ℕ} (hd : 0 < d) (n : ℕ) :
    blockEdges d (n + 1) = blockEdges d n + n % d := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < d ∧ n = q * d + r :=
    ⟨n / d, n % d, Nat.mod_lt _ hd, (Nat.div_add_mod' n d).symm⟩
  have h1 : (q * d + r) % d = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have h2 : (r + 1).choose 2 = r.choose 2 + r := by
    rw [Nat.choose_succ_succ' r 1, Nat.choose_one_right]; ring
  rw [h1, blockEdges_mul_add hr]
  rcases Nat.lt_or_ge (r + 1) d with h | h
  · rw [add_assoc, blockEdges_mul_add h, h2]; ring
  · obtain rfl : d = r + 1 := by omega
    rw [show q * (r + 1) + r + 1 = (q + 1) * (r + 1) + 0 by ring, blockEdges_mul_add hd, h2]
    simp only [Nat.choose_zero_succ]
    ring

/-- The number of edges, point after point. -/
theorem Section1.blockEdges_eq_sum {d : ℕ} (hd : 0 < d) (n : ℕ) :
    blockEdges d n = ∑ j ∈ range n, j % d := by
  induction n with
  | zero => simp [blockEdges]
  | succ n ih => rw [blockEdges_succ hd, ih, sum_range_succ]

/-- The number of the edges of the complete graphs of order `d`. -/
theorem Section1.blockEdges_le_ncard_edgeSet {d : ℕ} (hd : 0 < d) (n : ℕ) :
    blockEdges d n ≤ (blockGraph d n).edgeSet.ncard := by
  classical
  -- the edges from `j` to the points of its block that come before `j`
  let P : Finset (Σ _ : ℕ, ℕ) := (range n).sigma fun j => range (j % d)
  have hP : #P = blockEdges d n := by
    rw [blockEdges_eq_sum hd, card_sigma]; simp only [card_range]
  have hlt : ∀ p ∈ P, d * (p.1 / d) + p.2 < p.1 ∧ p.1 < n := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    have := Nat.div_add_mod p.1 d
    exact ⟨by have := mem_range.1 h2; omega, mem_range.1 h1⟩
  have hdiv : ∀ p ∈ P, (d * (p.1 / d) + p.2) / d = p.1 / d := by
    intro p hp
    have h2 := mem_range.1 (mem_sigma.1 hp).2
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (h2.trans (Nat.mod_lt _ hd)), Nat.add_zero]
  let f : P → (blockGraph d n).edgeSet := fun p =>
    ⟨s(⟨d * (p.1.1 / d) + p.1.2, (hlt p.1 p.2).1.trans (hlt p.1 p.2).2⟩,
      ⟨p.1.1, (hlt p.1 p.2).2⟩),
      fun h => (hlt p.1 p.2).1.ne (congrArg Fin.val h), hdiv p.1 p.2⟩
  have hf : Function.Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h1 := Sym2.eq_iff.1 (congrArg Subtype.val h)
    simp only [Fin.mk.injEq] at h1
    have h2 := hlt p hp
    have h3 := hlt q hq
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only at h1 h2 h3
    rcases h1 with ⟨h4, rfl⟩ | ⟨h4, h5⟩
    · obtain rfl : p2 = q2 := by omega
      rfl
    · omega
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, hP, Nat.card_coe_set_eq] at this

end Erdos1960
