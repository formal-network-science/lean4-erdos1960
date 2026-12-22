module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Section 8: a cycle composed of paths

Paths without common points, each of them joined by an edge to the next one, the last one to the
first one, form a cycle. When the graph has no other edges between the points of the paths, except
edges between the first points of some of them, these edges are the diagonals of the cycle. -/

@[expose] public section

namespace Erdos1960

open Finset

/-- The map `g` of the cycle of order `k` into the graph `G` is a cycle of `G` with exactly `d`
diagonals, which join the points `i 0, …, i (d - 1)` to the points `i d, …, i (2d - 1)` that follow
them, in the same order. -/
def IsCrossingCycle {V : Type*} (d : ℕ) {G : SimpleGraph V} {k : ℕ}
    (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k) : Prop :=
  3 ≤ k ∧ Function.Injective g ∧ StrictMono i ∧
    (∀ j : Fin d, ¬ (SimpleGraph.cycleGraph k).Adj (i ⟨j, by omega⟩) (i ⟨d + j, by omega⟩)) ∧
    ∀ a b : Fin k, a < b →
      (G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b ∨
        ∃ j : Fin d, a = i ⟨j, by omega⟩ ∧ b = i ⟨d + j, by omega⟩)

/-- The graph contains a cycle of order at most `L` with `d` crossing diagonals. -/
def HasCrossingCycle (d L : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k),
    k ≤ L ∧ IsCrossingCycle d g i

/-- The point `r'` of the path `k'` follows the point `r` of the path `k`, when the paths
`0, …, M - 1`, of lengths `D 0, …, D (M - 1)`, are passed one after another in cyclic order. -/
def CyclicStep {M : ℕ} [NeZero M] (D : Fin M → ℕ) (k : Fin M) (r : ℕ) (k' : Fin M) (r' : ℕ) :
    Prop :=
  (k' = k ∧ r' = r + 1) ∨ (k' = k + 1 ∧ r = D k ∧ r' = 0)

/-- The number of points of the paths before the path `i`. -/
private def offset {M : ℕ} (D : Fin M → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, if h : j < M then D ⟨j, h⟩ + 1 else 0

private theorem offset_succ {M : ℕ} (D : Fin M → ℕ) (k : Fin M) :
    offset D (k.val + 1) = offset D k.val + (D k + 1) := by
  rw [offset, sum_range_succ, ← offset, dite_eq_left k.2]

private theorem offset_eq_sum {M : ℕ} (D : Fin M → ℕ) : offset D M = ∑ k, (D k + 1) := by
  rw [offset, sum_range]
  exact sum_congr rfl fun k _ => by rw [dite_eq_left k.2]

private theorem offset_mono {M : ℕ} (D : Fin M → ℕ) : Monotone (offset D) := fun _ _ h =>
  sum_le_sum_of_subset (range_mono h)

private theorem val_finSigmaFinEquiv {M : ℕ} (D : Fin M → ℕ) (k : Fin M) (r : Fin (D k + 1)) :
    (finSigmaFinEquiv (n := fun k => D k + 1) ⟨k, r⟩ : ℕ) = offset D k.val + r := by
  rw [finSigmaFinEquiv_apply, offset, sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (i.2.trans k.2)]
  rfl

private theorem cycleGraph_adj_iff_val {K : ℕ} (hK : 3 ≤ K) (a b : Fin K) :
    (SimpleGraph.cycleGraph K).Adj a b ↔
      (b.val = a.val + 1 ∨ (a.val + 1 = K ∧ b.val = 0)) ∨
        (a.val = b.val + 1 ∨ (b.val + 1 = K ∧ a.val = 0)) := by
  have key : ∀ a b : Fin K, (b - a).val = 1 ↔ b.val = a.val + 1 ∨ (a.val + 1 = K ∧ b.val = 0) := by
    intro a b
    have ha := a.2
    have hb := b.2
    rw [Fin.val_sub]
    rcases le_or_gt a.val b.val with h | h
    · rw [show K - a.val + b.val = b.val - a.val + K by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [SimpleGraph.cycleGraph_adj', key, key, or_comm]

/-- **A cycle composed of paths.** The points `γ k 0, …, γ k (D k)`, for `k = 0, …, M - 1`, are
different. The edges of `H` between them join each point to the next one in cyclic order, and
besides the first points of the paths `k` and `k'` when `Ch k k'` holds. Then these points form a
cycle, and its diagonals are the edges of the second kind. -/
theorem exists_cycle_of_paths {V : Type*} {H : SimpleGraph V} {M : ℕ} [NeZero M] (D : Fin M → ℕ)
    (γ : Fin M → ℕ → V) (Ch : Fin M → Fin M → Prop) (hM : 3 ≤ ∑ k, (D k + 1))
    (hinj : ∀ k r k' r', r ≤ D k → r' ≤ D k' → γ k r = γ k' r' → k = k' ∧ r = r')
    (hadj : ∀ k r k' r', r ≤ D k → r' ≤ D k' → (H.Adj (γ k r) (γ k' r') ↔
      (CyclicStep D k r k' r' ∨ CyclicStep D k' r' k r) ∨ (r = 0 ∧ r' = 0 ∧ Ch k k')))
    (hCh : ∀ k k', Ch k k' → k' ≠ k + 1 ∧ k ≠ k' + 1) :
    ∃ (g : SimpleGraph.cycleGraph (∑ k, (D k + 1)) →g H) (pos : Fin M → Fin (∑ k, (D k + 1))),
      Function.Injective g ∧ StrictMono pos ∧
        (∀ k k', Ch k k' → ¬ (SimpleGraph.cycleGraph (∑ k, (D k + 1))).Adj (pos k) (pos k')) ∧
        ∀ a b, H.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph (∑ k, (D k + 1))).Adj a b ∨
          ∃ k k', a = pos k ∧ b = pos k' ∧ Ch k k' := by
  set K := ∑ k, (D k + 1) with hK
  let e : (Σ k : Fin M, Fin (D k + 1)) ≃ Fin K := finSigmaFinEquiv
  have hval : ∀ (k : Fin M) (r : Fin (D k + 1)), (e ⟨k, r⟩ : ℕ) = offset D k.val + r :=
    val_finSigmaFinEquiv D
  -- the next point has the next number
  have hstep1 : ∀ (k : Fin M) (r : Fin (D k + 1)) (k' : Fin M) (r' : Fin (D k' + 1)),
      CyclicStep D k r k' r' → ((e ⟨k', r'⟩ : ℕ) = e ⟨k, r⟩ + 1 ∨
        ((e ⟨k, r⟩ : ℕ) + 1 = K ∧ (e ⟨k', r'⟩ : ℕ) = 0)) := by
    intro k r k' r' h
    rw [hval, hval]
    rcases h with ⟨rfl, h⟩ | ⟨h, h1, h2⟩
    · left; omega
    · have h3 := offset_succ D k
      by_cases hk : k.val + 1 < M
      · have : k'.val = k.val + 1 := by
          rw [h, Fin.val_add_one_of_lt' hk]
        left; rw [this]; omega
      · have hkM : k.val + 1 = M := by have := k.2; omega
        have : k'.val = 0 := by
          rw [h, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hkM, Nat.mod_self]
        right
        rw [this, h2]
        rw [hkM, offset_eq_sum] at h3
        exact ⟨by omega, by simp [offset]⟩
  have hstep2 : ∀ (k : Fin M) (r : Fin (D k + 1)) (k' : Fin M) (r' : Fin (D k' + 1)),
      ((e ⟨k', r'⟩ : ℕ) = e ⟨k, r⟩ + 1 ∨ ((e ⟨k, r⟩ : ℕ) + 1 = K ∧ (e ⟨k', r'⟩ : ℕ) = 0)) →
        CyclicStep D k r k' r' := by
    intro k r k' r' h
    obtain ⟨k'', r'', hs⟩ : ∃ (k'' : Fin M) (r'' : Fin (D k'' + 1)), CyclicStep D k r k'' r'' := by
      by_cases hr : r.val = D k
      · exact ⟨k + 1, 0, Or.inr ⟨rfl, hr, rfl⟩⟩
      · exact ⟨k, ⟨r.val + 1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    have h1 := hstep1 k r k'' r'' hs
    have h2 := (e ⟨k', r'⟩).2
    have h3 := (e ⟨k'', r''⟩).2
    have h4 : e ⟨k'', r''⟩ = e ⟨k', r'⟩ := Fin.ext (by omega)
    have h5 := e.injective h4
    obtain rfl : k'' = k' := congrArg Sigma.fst h5
    obtain rfl : r'' = r' := by simpa using h5
    exact hs
  have hcyc : ∀ (k : Fin M) (r : Fin (D k + 1)) (k' : Fin M) (r' : Fin (D k' + 1)),
      (SimpleGraph.cycleGraph K).Adj (e ⟨k, r⟩) (e ⟨k', r'⟩) ↔
        (CyclicStep D k r k' r' ∨ CyclicStep D k' r' k r) := by
    intro k r k' r'
    rw [cycleGraph_adj_iff_val hM]
    exact or_congr ⟨hstep2 k r k' r', hstep1 k r k' r'⟩ ⟨hstep2 k' r' k r, hstep1 k' r' k r⟩
  let p : Fin K → V := fun a => γ (e.symm a).1 (e.symm a).2
  have hp : ∀ (k : Fin M) (r : Fin (D k + 1)), p (e ⟨k, r⟩) = γ k r := fun k r => by
    change γ (e.symm (e ⟨k, r⟩)).1 (e.symm (e ⟨k, r⟩)).2 = γ k r
    rw [Equiv.symm_apply_apply]
  have hlt : ∀ {k : Fin M} (r : Fin (D k + 1)), r.val ≤ D k := fun r => Nat.lt_succ_iff.1 r.2
  have hall : ∀ a b, H.Adj (p a) (p b) ↔ (SimpleGraph.cycleGraph K).Adj a b ∨
      ∃ k k', a = e ⟨k, 0⟩ ∧ b = e ⟨k', 0⟩ ∧ Ch k k' := by
    intro a b
    obtain ⟨⟨k, r⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨k', r'⟩, rfl⟩ := e.surjective b
    rw [hp, hp, hadj _ _ _ _ (hlt r) (hlt r'), hcyc]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      obtain rfl : r = 0 := Fin.ext h1
      obtain rfl : r' = 0 := Fin.ext h2
      exact ⟨k, k', rfl, rfl, h3⟩
    · rintro ⟨k₁, k₂, h1, h2, h3⟩
      have h1 := e.injective h1
      have h2 := e.injective h2
      obtain rfl : k = k₁ := congrArg Sigma.fst h1
      obtain rfl : k' = k₂ := congrArg Sigma.fst h2
      obtain rfl : r = 0 := by simpa using h1
      obtain rfl : r' = 0 := by simpa using h2
      exact ⟨rfl, rfl, h3⟩
  refine ⟨⟨p, fun {a b} h => (hall a b).2 (Or.inl h)⟩, fun k => e ⟨k, 0⟩, ?_, ?_, ?_, hall⟩
  · intro a b hab
    obtain ⟨⟨k, r⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨k', r'⟩, rfl⟩ := e.surjective b
    have hab : p (e ⟨k, r⟩) = p (e ⟨k', r'⟩) := hab
    rw [hp, hp] at hab
    obtain ⟨rfl, h⟩ := hinj _ _ _ _ (hlt r) (hlt r') hab
    rw [Fin.ext h]
  · intro k k' hkk
    rw [Fin.lt_def, hval, hval]
    have h1 := offset_succ D k
    have h2 := offset_mono D (Nat.succ_le_of_lt (Fin.lt_def.1 hkk))
    simp only [Nat.succ_eq_add_one] at h2
    simp only [Fin.val_zero]
    omega
  · intro k k' hk h
    rw [hcyc] at h
    obtain ⟨h1, h2⟩ := hCh k k' hk
    rcases h with (⟨-, h⟩ | ⟨h, -⟩) | (⟨-, h⟩ | ⟨h, -⟩)
    · simp at h
    · exact h1 h
    · simp at h
    · exact h2 h

end Erdos1960
