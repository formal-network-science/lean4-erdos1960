module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Data.Nat.Factorial.Cast

/-! # The theorem of Kővári, Sós and Turán

T. Kővári, V. T. Sós, P. Turán, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3 (1954)
50-57: a graph with `n` points and without a saturated even subgraph of type `(a, a)` has
`O(n^{2 - 1/a})` edges. The proof counts the pairs of a point and `a` of its neighbours. -/

@[expose] public section

namespace External.KovariSosTuran1954

open Finset

/-- The double counting of the stars with `a` rays. In a graph with `n` points and without a
saturated even subgraph of type `(a, a)`, every set of `a` points has at most `a - 1` common
neighbours, so that `∑ binom(d_v, a) ≤ (a - 1) binom(n, a)`. -/
theorem sum_choose_degree_le {a n : ℕ} (ha : 1 ≤ a) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : (completeBipartiteGraph (Fin a) (Fin a)).Free G) :
    ∑ v, (G.degree v).choose a ≤ (a - 1) * n.choose a := by
  classical
  have h1 : ∀ v, (G.degree v).choose a =
      #((univ.powersetCard a).filter fun A : Finset (Fin n) => A ⊆ G.neighborFinset v) := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, ← card_powersetCard]
    congr 1
    ext A
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    exact and_comm
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Fin n)))
    (t := (univ : Finset (Fin n)).powersetCard a) fun v A => A ⊆ G.neighborFinset v
  simp only [bipartiteAbove, bipartiteBelow] at h2
  rw [sum_congr rfl fun v _ => h1 v, h2]
  calc _ ≤ ∑ A ∈ (univ : Finset (Fin n)).powersetCard a, (a - 1) := sum_le_sum fun A hA => ?_
    _ = (a - 1) * n.choose a := by simp [mul_comm]
  by_contra h
  have h3 : a ≤ #{v | A ⊆ G.neighborFinset v} := by omega
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq h3
  refine hG (SimpleGraph.completeBipartiteGraph_isContained_iff.2
    ⟨A, B, by simp [(mem_powersetCard.1 hA).2], by simp [hBc], fun u hu v hv => ?_⟩)
  have := (mem_filter.1 (hB hv)).2 hu
  exact ((G.mem_neighborFinset _ _).1 this).symm

/-- The convexity step. The numbers `x_v = max(d_v + 1 - a, 0)` have the sum of their `a`-th powers
at most `(a - 1) n^a`. -/
theorem sum_pow_degree_le {a n : ℕ} (ha : 1 ≤ a) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : (completeBipartiteGraph (Fin a) (Fin a)).Free G) :
    ∑ v, (G.degree v + 1 - a) ^ a ≤ (a - 1) * n ^ a := by
  calc ∑ v, (G.degree v + 1 - a) ^ a ≤ ∑ v, a.factorial * (G.degree v).choose a :=
        sum_le_sum fun v _ => (Nat.pow_sub_le_descFactorial _ _).trans_eq
          (Nat.descFactorial_eq_factorial_mul_choose _ _)
    _ ≤ a.factorial * ((a - 1) * n.choose a) := by
        rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_choose_degree_le ha G hG)
    _ = (a - 1) * n.descFactorial a := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ (a - 1) * n ^ a := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- A graph with `n` points and without a saturated even subgraph of type `(a, a)` has at most
`a n^{2 - 1/a}` edges. -/
theorem card_edgeFinset_le {a n : ℕ} (ha : 1 ≤ a) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : (completeBipartiteGraph (Fin a) (Fin a)).Free G) :
    (#G.edgeFinset : ℝ) ≤ a * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : #G.edgeFinset = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      exact fun e => e.ind fun u _ => u.elim0
    rw [this, Nat.cast_zero]; positivity
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 1 / (a : ℝ) ≤ 1 := (div_le_one ha0).2 (by exact_mod_cast ha)
  set y : ℝ := (n : ℝ) ^ (2 - 1 / (a : ℝ)) with hy
  have hny : (n : ℝ) ≤ y := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 : ℝ) ≤ 2 - 1 / (a : ℝ))
    rwa [Real.rpow_one] at this
  have hya : y ^ a = (n : ℝ) ^ (a - 1) * (n : ℝ) ^ a := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← pow_add,
      ← Real.rpow_natCast]
    congr 1
    push_cast [Nat.cast_sub ha]
    field_simp
    ring
  let x : Fin n → ℝ := fun v => ((G.degree v + 1 - a : ℕ) : ℝ)
  have h1 : (∑ v, x v) ^ a ≤ (a * y) ^ a := by
    have h2 := pow_sum_div_card_le_sum_pow (s := univ) (f := x)
      (fun v _ => Nat.cast_nonneg _) (a - 1)
    rw [Nat.sub_add_cancel ha, card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)] at h2
    have h3 : ∑ v, x v ^ a ≤ (a - 1 : ℕ) * (n : ℝ) ^ a := by
      simp only [x]
      exact_mod_cast sum_pow_degree_le ha G hG
    have h4 : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) ^ a := by
      exact_mod_cast (Nat.sub_le a 1).trans (Nat.le_self_pow (by omega) a)
    calc (∑ v, x v) ^ a ≤ (∑ v, x v ^ a) * (n : ℝ) ^ (a - 1) := h2
      _ ≤ (a : ℝ) ^ a * (n : ℝ) ^ a * (n : ℝ) ^ (a - 1) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = (a * y) ^ a := by rw [mul_pow, hya]; ring
  have h2 : ∑ v, x v ≤ a * y := le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
  have h3 : (2 * #G.edgeFinset : ℝ) ≤ ∑ v, x v + n * a := by
    have h4 : ∑ v, G.degree v ≤ ∑ v, ((G.degree v + 1 - a) + a) :=
      sum_le_sum fun v _ => by omega
    rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib] at h4
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
    simp only [x]
    exact_mod_cast h4
  nlinarith

/-- **[13]** (`KST`). The number of edges of a graph with `n` points that does not contain a
saturated even subgraph of type `(a, a)` is at most of the order of magnitude `n^{2 - 1/a}`. The
proof is the double counting of the pairs of a point and `a` of its neighbours, with the convexity
of the `a`-th power. -/
theorem extremalNumber_le {a : ℕ} (ha : 1 ≤ a) : ∃ C : ℝ, ∀ n : ℕ,
    (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin a) (Fin a)) : ℝ) ≤
      C * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
  refine ⟨a, fun n => ?_⟩
  have h := SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n)
    (completeBipartiteGraph (Fin a) (Fin a))
    (m := (a : ℝ) * (n : ℝ) ^ (2 - 1 / (a : ℝ))) (by positivity)
  rw [Fintype.card_fin] at h
  exact h.2 fun G _ hG => card_edgeFinset_le ha G hG

end External.KovariSosTuran1954
