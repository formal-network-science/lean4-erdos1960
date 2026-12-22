module

public import Erdos1960.Section3.Limits
public import Erdos1960.Section3.Copies
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Section 3: regular subgraphs with common points

Cycles, and complete graphs, are connected graphs in which all points have the same degree `d`. When
two different subgraphs of this kind have a common point, the union of a family that contains them
has more than `d/2` edges for each of its points. The mean number of the families of `r` such
subgraphs of `Γ_{n,N}` of which two have a common point is therefore of smaller order than the mean
number of the families without common points. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {n N k : ℕ}

/-- The connected subgraphs of the complete graph with at most `K` points, each of degree `d`. -/
def regularSubgraphs (d K n : ℕ) : Set (⊤ : SimpleGraph (Fin n)).Subgraph :=
  {S | S.coe.Connected ∧ (∀ v ∈ S.verts, (S.neighborSet v).ncard = d) ∧ S.verts.ncard ≤ K}

/-- The points of the subgraphs of a family. -/
noncomputable def unionPoints {r : ℕ} (S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finset (Fin n) :=
  (Set.toFinite (⋃ i, (S i).verts)).toFinset

theorem mem_unionPoints {r : ℕ} {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph} {v : Fin n} :
    v ∈ unionPoints S ↔ ∃ i, v ∈ (S i).verts := by
  simp [unionPoints]

/-- When two different subgraphs of a family of connected subgraphs with all degrees `d` have a
common point, the union has more than `d/2` edges for each point. -/
theorem lt_two_mul_ncard_unionEdges {d K r : ℕ}
    {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph} (hS : ∀ i, S i ∈ regularSubgraphs d K n)
    (h : ∃ i j, S i ≠ S j ∧ ¬ Disjoint (S i).verts (S j).verts) :
    d * #(unionPoints S) < 2 * (unionEdges univ S).ncard := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin n), H = SimpleGraph.fromEdgeSet (unionEdges univ S) :=
    ⟨_, rfl⟩
  have hadj : ∀ {u v}, H.Adj u v ↔ ∃ i, (S i).Adj u v := by
    intro u v
    simp only [hH, SimpleGraph.fromEdgeSet_adj, unionEdges, mem_univ, Set.iUnion_true,
      Set.mem_iUnion, SimpleGraph.Subgraph.mem_edgeSet, and_iff_left_iff_imp]
    rintro ⟨i, hi⟩
    exact ((S i).adj_sub hi).ne
  have hedge : H.edgeSet = unionEdges univ S := by
    ext e
    induction e with
    | _ u v => simpa [unionEdges] using hadj (u := u) (v := v)
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hcard : #H.edgeFinset = (unionEdges univ S).ncard := by
    rw [← hedge, Set.ncard_eq_toFinset_card']
    rfl
  have hsub : ∀ i v, (S i).neighborSet v ⊆ H.neighborSet v := fun i v w hw => hadj.2 ⟨i, hw⟩
  have hdeg : ∀ v, (H.neighborSet v).ncard = H.degree v := fun v => by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
    rfl
  have hle : ∀ v ∈ unionPoints S, d ≤ H.degree v := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_unionPoints.1 hv
    rw [← hdeg, ← (hS i).2.1 v hi]
    exact Set.ncard_le_ncard (hsub i v) (Set.toFinite _)
  rw [← hcard, ← hsum]
  by_contra hlt
  -- all degrees in the union are `d`, and each of the subgraphs is isolated in the union
  have h1 : ∑ v ∈ unionPoints S, H.degree v ≤ ∑ v, H.degree v :=
    sum_le_sum_of_subset (subset_univ _)
  have h2 : ∑ v ∈ unionPoints S, d ≤ ∑ v ∈ unionPoints S, H.degree v := sum_le_sum hle
  have h3 : ∑ v ∈ unionPoints S, d = ∑ v ∈ unionPoints S, H.degree v := by
    refine le_antisymm h2 (h1.trans ((not_lt.1 hlt).trans_eq ?_))
    rw [sum_const, smul_eq_mul, mul_comm]
  have h4 := (sum_eq_sum_iff_of_le hle).1 h3
  have hiso : ∀ i, IsIsolated (S i) H := by
    rintro i e ⟨v, hv, hve⟩
    have h5 : (S i).neighborSet v = H.neighborSet v :=
      Set.eq_of_subset_of_ncard_le (hsub i v) (by
        rw [hdeg, ← h4 v (mem_unionPoints.2 ⟨i, hv⟩), (hS i).2.1 v hv]) (Set.toFinite _)
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact (Set.ext_iff.1 h5 w).symm
  obtain ⟨i, j, hij, hd⟩ := h
  exact hij ((hiso i).eq_of_not_disjoint (hiso j) (hS i).1 (hS j).1 hd)

/-- The number of the subgraphs of the complete graph with points in a set of `v` points. -/
noncomputable def subgraphsWithin (v : ℕ) : ℕ :=
  ∑ k ∈ range (v + 1), v.choose k * {_H : SimpleGraph (Fin k) | True}.ncard

theorem ncard_subgraphsWithin (A : Finset (Fin n)) :
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts ⊆ A}.ncard ≤ subgraphsWithin #A := by
  classical
  have h1 : {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts ⊆ A} ⊆
      ⋃ k ∈ range (#A + 1), {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
        S.verts ⊆ A ∧ S.verts.ncard = k ∧ True} := by
    intro S hS
    refine Set.mem_iUnion₂.2 ⟨S.verts.ncard, mem_range.2 (Nat.lt_succ_of_le ?_), hS, rfl, trivial⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hS (Set.toFinite _)
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((set_ncard_biUnion_le _ _).trans ?_)
  exact sum_le_sum fun k _ => (ncard_subgraphs_within (fun _ => True) (fun _ _ => trivial) A k).le

/-- The mean number of the families of `r` regular subgraphs of which two different ones have a
common point. With `p = N / binom(n, 2)`, a union with `v` points adds at most
`n^v p^{(dv + 1)/2}`. -/
theorem sum_overlapping_le (d K r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n N : ℕ, N ≤ n.choose 2 →
    ∀ T : Finset (Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph),
      (∀ S ∈ T, (∀ i, S i ∈ regularSubgraphs d K n) ∧
        ∃ i j, S i ≠ S j ∧ ¬ Disjoint (S i).verts (S j).verts) →
      ∑ S ∈ T, edgeProb n N (unionEdges univ S).ncard ≤ C * √((N : ℝ) / n.choose 2) *
        ∑ v ∈ range (r * K + 1), (n * √((N : ℝ) / n.choose 2) ^ d) ^ v := by
  classical
  refine ⟨∑ v ∈ range (r * K + 1), (subgraphsWithin v : ℝ) ^ r, by positivity,
    fun n N h T hT => ?_⟩
  set q : ℝ := √((N : ℝ) / n.choose 2) with hq
  have hp0 : (0 : ℝ) ≤ (N : ℝ) / n.choose 2 := by positivity
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by
    rw [hq, ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)
  -- the bound of one term
  have h1 : ∀ S ∈ T, edgeProb n N (unionEdges univ S).ncard ≤ q ^ (d * #(unionPoints S) + 1) := by
    intro S hS
    refine (edgeProb_le h _).trans ?_
    rw [← Real.sq_sqrt hp0, ← hq, ← pow_mul]
    exact pow_le_pow_of_le_one hq0 hq1 (lt_two_mul_ncard_unionEdges (hT S hS).1 (hT S hS).2)
  have h2 : ∀ S ∈ T, #(unionPoints S) ≤ r * K := by
    intro S hS
    have h3 : unionPoints S ⊆ univ.biUnion fun i => (S i).verts.toFinset := fun v hv => by
      simpa using mem_unionPoints.1 hv
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ K fun i _ => ?_).trans_eq (by simp)
    rw [← Set.ncard_eq_toFinset_card']
    exact ((hT S hS).1 i).2.2
  -- the number of the families with a given set of points
  have h3 : ∀ A : Finset (Fin n), (#{S ∈ T | unionPoints S = A} : ℝ) ≤
      (subgraphsWithin #A : ℝ) ^ r := by
    intro A
    have h4 : {S ∈ T | unionPoints S = A} ⊆ Fintype.piFinset fun _ : Fin r =>
        ({S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts ⊆ A} : Set _).toFinset := by
      intro S hS
      obtain ⟨-, rfl⟩ := mem_filter.1 hS
      rw [Fintype.mem_piFinset]
      intro i
      rw [Set.mem_toFinset]
      exact fun v hv => mem_coe.2 (mem_unionPoints.2 ⟨i, hv⟩)
    have h5 := card_le_card h4
    rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card'] at h5
    exact_mod_cast h5.trans (Nat.pow_le_pow_left (ncard_subgraphsWithin A) r)
  let f : ℕ → ℝ := fun v => if v ≤ r * K then (subgraphsWithin v : ℝ) ^ r * q ^ (d * v + 1) else 0
  calc ∑ S ∈ T, edgeProb n N (unionEdges univ S).ncard
      ≤ ∑ S ∈ T, q ^ (d * #(unionPoints S) + 1) := sum_le_sum h1
    _ = ∑ A : Finset (Fin n), ∑ S ∈ T with unionPoints S = A, q ^ (d * #(unionPoints S) + 1) :=
        (sum_fiberwise _ _ _).symm
    _ ≤ ∑ A ∈ (univ : Finset (Fin n)).powerset, f #A := by
        rw [powerset_univ]
        refine sum_le_sum fun A _ => ?_
        by_cases hA : #A ≤ r * K
        · simp only [f, ite_eq_left hA]
          rw [sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2], sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (h3 A) (by positivity)
        · simp only [f, ite_eq_right hA]
          refine (sum_eq_zero fun S hS => ?_).le
          obtain ⟨hST, rfl⟩ := mem_filter.1 hS
          exact absurd (h2 S hST) hA
    _ = ∑ v ∈ range (n + 1), (n.choose v : ℝ) * f v := by
        rw [sum_powerset_apply_card f, card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
    _ ≤ ∑ v ∈ range (r * K + 1), (n : ℝ) ^ v * ((subgraphsWithin v : ℝ) ^ r * q ^ (d * v + 1)) := by
        have h6 : ∀ v, 0 ≤ (n : ℝ) ^ v * ((subgraphsWithin v : ℝ) ^ r * q ^ (d * v + 1)) :=
          fun v => by positivity
        calc ∑ v ∈ range (n + 1), (n.choose v : ℝ) * f v
            ≤ ∑ v ∈ range (n + 1), if v ∈ range (r * K + 1) then
                (n : ℝ) ^ v * ((subgraphsWithin v : ℝ) ^ r * q ^ (d * v + 1)) else 0 := by
              refine sum_le_sum fun v _ => ?_
              by_cases hv : v ≤ r * K
              · rw [ite_eq_left (mem_range.2 (Nat.lt_succ_of_le hv))]
                simp only [f, ite_eq_left hv]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Nat.choose_le_pow n v
              · rw [ite_eq_right (by simpa using hv)]
                simp only [f, ite_eq_right hv, mul_zero, le_refl]
          _ ≤ _ := by
              rw [← sum_filter]
              exact sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.1 hv).2)
                fun v _ _ => h6 v
    _ ≤ ∑ v ∈ range (r * K + 1), (∑ w ∈ range (r * K + 1), (subgraphsWithin w : ℝ) ^ r) * q *
          (n * q ^ d) ^ v := by
        refine sum_le_sum fun v hv => ?_
        have h7 : (subgraphsWithin v : ℝ) ^ r ≤
            ∑ w ∈ range (r * K + 1), (subgraphsWithin w : ℝ) ^ r :=
          single_le_sum (f := fun w => (subgraphsWithin w : ℝ) ^ r)
            (fun w _ => by positivity) hv
        calc (n : ℝ) ^ v * ((subgraphsWithin v : ℝ) ^ r * q ^ (d * v + 1))
            = (subgraphsWithin v : ℝ) ^ r * (q * (n * q ^ d) ^ v) := by
              rw [mul_pow, ← pow_mul]; ring
          _ ≤ _ := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = _ := by rw [mul_sum]

end Erdos1960
