module

public import Erdos1960.Model.Prob
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # The cycles on `n` points as sets of edges

A cycle of order `k` is given by a cyclic sequence of `k` different points; its edges are the pairs
of consecutive points. Every cycle comes from `2 k` such sequences: there are `k` choices of the
first point and two directions. -/

@[expose] public section

namespace Erdos1960

open Finset

section

variable {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k]

/-- The edges of the cyclic sequence of points `f`. -/
def cycleEdges (f : Fin k → V) : Finset (Sym2 V) :=
  univ.image fun i => s(f i, f (i + 1))

/-- The edges of the cyclic sequence `f` are the pairs of consecutive points. -/
theorem mem_cycleEdges {f : Fin k → V} {e : Sym2 V} :
    e ∈ cycleEdges f ↔ ∃ i, s(f i, f (i + 1)) = e := by
  simp [cycleEdges]

/-- Two consecutive points form an edge of the cyclic sequence. -/
theorem edge_mem_cycleEdges (f : Fin k → V) (i : Fin k) : s(f i, f (i + 1)) ∈ cycleEdges f :=
  mem_cycleEdges.2 ⟨i, rfl⟩

omit [DecidableEq V] in
private theorem add_one_add_one_ne (hk : 3 ≤ k) (i : Fin k) : i + 1 + 1 ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 : ((1 : Fin k) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  simp only [Fin.val_add, h2] at h1
  have := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) k with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h1
    rcases Nat.lt_or_ge (i.val + 1 + 1) k with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h1; omega
    · rw [show i.val + 1 + 1 = k by omega, Nat.mod_self] at h1; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega

private theorem add_one_ne (hk : 3 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  exact add_one_add_one_ne hk i (by rw [h, h])

omit [DecidableEq V] in
/-- The consecutive pairs of a cyclic sequence of `k ≥ 3` different points are different. -/
theorem edge_injective (hk : 3 ≤ k) {f : Fin k → V} (hf : Function.Injective f) :
    Function.Injective fun i => s(f i, f (i + 1)) := by
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hf h1
  · have h1 := hf h1
    have h2 := hf h2
    rw [h1] at h2
    exact absurd h2 (add_one_add_one_ne hk j)

/-- A cycle of order `k` has `k` edges. -/
theorem card_cycleEdges (hk : 3 ≤ k) {f : Fin k → V} (hf : Function.Injective f) :
    #(cycleEdges f) = k := by
  rw [cycleEdges, card_image_of_injective _ (edge_injective hk hf), card_univ, Fintype.card_fin]

/-- The first point can be chosen at will. -/
theorem cycleEdges_rotate (f : Fin k → V) (j : Fin k) :
    cycleEdges (fun i => f (i + j)) = cycleEdges f := by
  ext e
  rw [mem_cycleEdges, mem_cycleEdges]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + j, by rw [add_right_comm]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i - j, ?_⟩
    rw [add_right_comm, sub_add_cancel]

/-- The points of a cyclic sequence whose edges are in a graph are joined in this graph. -/
theorem reachable_of_cycleEdges_subset {G : SimpleGraph V} {f : Fin k → V}
    (h : (cycleEdges f : Set (Sym2 V)) ⊆ G.edgeSet) (i j : Fin k) : G.Reachable (f i) (f j) := by
  have key : ∀ m : ℕ, G.Reachable (f 0) (f (Fin.ofNat k m)) := by
    intro m
    induction m with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      have h1 := h (mem_coe.2 (edge_mem_cycleEdges f (Fin.ofNat k m)))
      have h2 : Fin.ofNat k m + 1 = Fin.ofNat k (m + 1) := by
        apply Fin.ext
        simp [Fin.val_add, Fin.ofNat]
      rwa [h2, SimpleGraph.mem_edgeSet] at h1
  have key' : ∀ i : Fin k, G.Reachable (f 0) (f i) := fun i => by
    have := key i.val
    rwa [show Fin.ofNat k i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at this
  exact (key' i).symm.trans (key' j)

end

/-- A closed walk that is a cycle gives a cyclic sequence of its points. -/
theorem exists_cycleEdges_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) [NeZero p.length] : ∃ f : Fin p.length → V,
      Function.Injective f ∧ (cycleEdges f : Set (Sym2 V)) ⊆ G.edgeSet ∧ f 0 = v := by
  refine ⟨fun i => p.getVert i, ?_, ?_, by simp⟩
  · intro i j h
    have h3 := hp.three_le_length
    exact Fin.ext (hp.getVert_injOn' (by simp) (by simp) h)
  · intro e he
    obtain ⟨i, rfl⟩ := mem_cycleEdges.1 (mem_coe.1 he)
    rw [SimpleGraph.mem_edgeSet]
    have h3 := hp.three_le_length
    have h1 : ((1 : Fin p.length) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_or_ge (i.val + 1) p.length with h | h
    · have : ((i + 1 : Fin p.length) : ℕ) = i.val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt h]
      rw [this]
      exact p.adj_getVert_succ i.isLt
    · have hi : i.val + 1 = p.length := by have := i.isLt; omega
      have : ((i + 1 : Fin p.length) : ℕ) = 0 := by rw [Fin.val_add, h1, hi, Nat.mod_self]
      rw [this, SimpleGraph.Walk.getVert_zero]
      have h4 := p.adj_getVert_succ i.isLt
      rwa [hi, SimpleGraph.Walk.getVert_length] at h4

variable {n N k : ℕ}

/-- The edges of a cycle on `n` labelled points are pairs of different points. -/
theorem cycleEdges_subset_pairs [NeZero k] (hk : 3 ≤ k) {f : Fin k → Fin n}
    (hf : Function.Injective f) : cycleEdges f ⊆ pairs n := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_cycleEdges.1 he
  rw [mem_pairs, Sym2.mk_isDiag_iff]
  exact fun h => add_one_ne hk i (hf h).symm

open Classical in
/-- The first moment for cyclic sequences: the probability that there is a cyclic sequence of `k`
different points with a property that does not depend on the first point is at most `1/k` times the
sum of the probabilities. -/
theorem prob_exists_cyclic_le [NeZero k] (Q : (Fin k → Fin n) → SimpleGraph (Fin n) → Prop)
    (hQ : ∀ f j G, Q f G → Q (fun i => f (i + j)) G) :
    prob n N (fun G => ∃ f, Function.Injective f ∧ Q f G) ≤
      1 / k * ∑ f : Fin k → Fin n with Function.Injective f, prob n N (Q f) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hk, mul_comm]
  simp only [prob_eq_mean]
  rw [← mean_const_mul, ← mean_sum]
  refine mean_mono fun G _ => ?_
  split_ifs with h
  · obtain ⟨f, hf, hfG⟩ := h
    rw [mul_one, sum_boole]
    have h1 : #(univ.image fun j : Fin k => fun i => f (i + j)) = k := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j hij
      have := congrFun hij 0
      simpa using hf this
    refine le_trans (le_of_eq (congrArg Nat.cast h1.symm)) (Nat.cast_le.2 (card_le_card ?_))
    intro g hg
    obtain ⟨j, -, rfl⟩ := mem_image.1 hg
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun a b hab => add_right_cancel (hf hab), hQ f j G hfG⟩
  · rw [mul_zero]
    exact sum_nonneg fun f _ => by split_ifs <;> norm_num

end Erdos1960
