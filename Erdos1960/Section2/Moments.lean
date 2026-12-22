module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.External.Cayley1889.Trees
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-! # Section 2: the moments of the number of isolated trees

The probability that given trees are isolated subgraphs of `Γ_{n,N}`, and the binomial moments of
the number `τ_k` of isolated trees of order `k`: the formulas (2.13) to (2.18). -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {n N k r : ℕ}

/-- `τ_k = ∑ ε(S)`: the number of components that are trees of order `k` is the number of the trees
of `T_k^{(n)}` that are isolated subgraphs. -/
theorem treeCount_eq (k : ℕ) (G : SimpleGraph (Fin n)) :
    treeCount k G = {S ∈ trees k n | IsIsolated S G}.ncard := by
  have h1 : {C : G.ConnectedComponent | C.supp.ncard = k ∧ (G.induce C.supp).IsTree} =
      {C : G.ConnectedComponent | (compSubgraph C).verts.ncard = k ∧
        (compSubgraph C).coe.IsTree} := by
    ext C
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, compSubgraph_coe]
    rfl
  rw [treeCount, h1, ncard_components fun S => S.verts.ncard = k ∧ S.coe.IsTree]
  congr 1
  ext S
  simp only [trees, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1.2.2, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1.connected, h.1.2, h.1.1⟩, h.2⟩⟩

/-- The number of trees of order `k` on `n` points, by Cayley's formula. -/
theorem ncard_trees (hk : 1 ≤ k) : (trees k n).ncard = n.choose k * k ^ (k - 2) := by
  rw [← External.Cayley1889.card_trees hk, ← ncard_subgraphs (fun G => G.IsTree)
    (fun φ h => φ.isTree_iff.1 h) n k]
  congr 1
  ext S
  exact and_comm

/-- A tree of order `k` has `k - 1` edges. -/
theorem ncard_edgeSet_of_mem_trees {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (h : S ∈ trees k n) :
    S.edgeSet.ncard = k - 1 := by
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 h.1).2
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_edgeSet_coe, h.2] at h1
  omega

/-- **(2.14)** (`eq:2.14:exact`), the exact value; (2.13) is the case `r = 1`. The probability that
`r` given trees of order `k`, pairwise without common points, are isolated subgraphs. -/
theorem equation2_14_exact (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hr : r * (k - 1) ≤ N)
    (S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph) (hS : ∀ i, S i ∈ trees k n)
    (hdisj : Pairwise fun i j => Disjoint (S i).verts (S j).verts) :
    prob n N (fun G => ∀ i, IsIsolated (S i) G) =
      (((n - r * k).choose 2).choose (N - r * (k - 1)) : ℝ) / (n.choose 2).choose N := by
  have h1 := prob_forall_isIsolated (N := N) univ S fun i _ j _ hij => hdisj hij
  have h2 : ∀ i, (S i).edgeSet.ncard = k - 1 := fun i => ncard_edgeSet_of_mem_trees (hS i)
  simp only [mem_univ, true_implies, h2, fun i => (hS i).2, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  rw [h1, isoProb, ite_eq_left hr]

/-- **(2.15)** (`eq:2.15`). Two different trees with a common point are not both isolated. -/
theorem equation2_15 {S₁ S₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} (h₁ : S₁ ∈ trees k n)
    (h₂ : S₂ ∈ trees k n) (hne : S₁ ≠ S₂) (h : ¬ Disjoint S₁.verts S₂.verts)
    (G : SimpleGraph (Fin n)) : ¬ (IsIsolated S₁ G ∧ IsIsolated S₂ G) := by
  exact fun hi => hne (hi.1.eq_of_not_disjoint hi.2 h₁.1.connected h₂.1.connected h)

/-- The binomial moments of `τ_k`, with the probability that `r` trees are isolated. -/
theorem mean_choose_treeCount_eq_isoProb (hk : 1 ≤ k) (r : ℕ) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      ((k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial * n.descFactorial (r * k) *
        isoProb n N (r * k) (r * (k - 1)) := by
  have h1 := mean_descFactorial_type (n := n) (N := N) (k := k) (l := k - 1) (fun G => G.IsTree)
    (fun φ h => φ.isTree_iff.1 h) (fun h => h.connected) (fun h => by
      classical
      have := h.card_edgeFinset
      rw [Fintype.card_fin, ← SimpleGraph.coe_edgeFinset] at *
      rw [Set.ncard_coe_finset]; omega) r
  have h2 : ∀ G : SimpleGraph (Fin n), {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ S.coe.IsTree) ∧ IsIsolated S G}.ncard = treeCount k G := fun G => by
    rw [treeCount_eq]
    congr 1
    ext S
    exact and_congr_left fun _ => and_comm
  simp_rw [h2] at h1
  rw [External.Cayley1889.card_trees hk] at h1
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  calc mean n N (fun G => ((treeCount k G).choose r : ℝ))
      = mean n N (fun G => 1 / r.factorial * ((treeCount k G).descFactorial r : ℝ)) :=
        mean_congr fun G _ => by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
    _ = _ := by rw [mean_const_mul, h1]; push_cast; ring

/-- The binomial moments of `τ_k`: the sum over the `r`-tuples of trees, in closed form. -/
theorem mean_choose_treeCount (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hr : r * (k - 1) ≤ N) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      ((k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial * n.descFactorial (r * k) *
        ((((n - r * k).choose 2).choose (N - r * (k - 1)) : ℝ) / (n.choose 2).choose N) := by
  rw [mean_choose_treeCount_eq_isoProb hk, isoProb, ite_eq_left hr]

/-- When `Γ_{n,N}` has fewer than `r (k - 1)` edges, it does not have `r` isolated trees of order
`k`. -/
theorem mean_choose_treeCount_eq_zero (hr : N < r * (k - 1)) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hr
  · rw [mean_choose_treeCount_eq_isoProb hk, isoProb, ite_eq_right (not_le.2 hr), mul_zero]

/-- The order of magnitude `r² (1/N + N²/n³)` of the relative errors of (2.13) to (2.18). The paper
prints `r² N / n²`, which is too small: for `k ≥ 3` the factor `N (N - 1) ⋯ (N - k + 2) / N^{k-1}`
of the exact value of (2.13) differs from `1` by a quantity of the order `1/N`, and for `k = 1` the
quotient of `M' (M' - 1) ⋯ (M' - N + 1) / M'^N` and of `M (M - 1) ⋯ (M - N + 1) / M^N`, with
`M = binom(n, 2)` and `M' = binom(n - 1, 2)`, differs from `1` by a quantity of the order
`N²/n³`. -/
noncomputable def error (r n N : ℕ) : ℝ :=
  (r : ℝ) ^ 2 * (1 / N + (N : ℝ) ^ 2 / (n : ℝ) ^ 3)

/-- The relative errors `r²/N`, `r² N²/n³`, `r²/n` and `r² N/n²` are at most `r² (1/N + N²/n³)`. -/
theorem le_error (r : ℕ) (hn : 0 < n) (hN : 0 < N) :
    (r : ℝ) ^ 2 / N ≤ error r n N ∧ (r : ℝ) ^ 2 * (N : ℝ) ^ 2 / (n : ℝ) ^ 3 ≤ error r n N ∧
      (r : ℝ) ^ 2 / n ≤ error r n N ∧ (r : ℝ) ^ 2 * N / (n : ℝ) ^ 2 ≤ error r n N := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (0 : ℝ) ≤ 1 / N := by positivity
  have h2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 / (n : ℝ) ^ 3 := by positivity
  have key : ∀ x : ℝ, x ≤ 1 / N + (N : ℝ) ^ 2 / (n : ℝ) ^ 3 → (r : ℝ) ^ 2 * x ≤ error r n N :=
    fun x hx => mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_mul_one_div]; exact key _ (by linarith)
  · rw [mul_div_assoc]; exact key _ (by linarith)
  · rw [div_eq_mul_one_div]
    refine key _ ?_
    rcases le_total (N : ℝ) n with h | h
    · have : (1 : ℝ) / n ≤ 1 / N := by gcongr
      linarith
    · have : (1 : ℝ) / n ≤ (N : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ hn0 (by positivity)]
        nlinarith [mul_nonneg hn0.le (sub_nonneg.2 (pow_le_pow_left₀ hn0.le h 2))]
      linarith
  · rw [mul_div_assoc]
    refine key _ ?_
    rcases le_total (N : ℝ) n with h | h
    · have : (N : ℝ) / (n : ℝ) ^ 2 ≤ 1 / N := by
        rw [div_le_div_iff₀ (by positivity) hN0]
        nlinarith
      linarith
    · have : (N : ℝ) / (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hN0.le (sq_nonneg (n : ℝ))) (sub_nonneg.2 h)]
      linarith

theorem error_nonneg (r n N : ℕ) : 0 ≤ error r n N := by unfold error; positivity

/-- `|e^x - 1| ≤ |x| e^{|x|}`. -/
private theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    linarith
  have h3 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have h4 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.2 (le_abs_self x)
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le x, abs_nonneg x]
  · refine h2.trans ?_
    calc x * Real.exp x ≤ |x| * Real.exp x := by gcongr; exact le_abs_self x
      _ ≤ _ := by gcongr

/-- When the error is at most `1` and the asymptotic formulas do not apply, because `r k > n / 2`,
`2 r (k - 1) > N` or `32 N > n²`, the number `N` of edges is bounded. -/
private theorem le_of_not_small {k r : ℕ} (hr : 1 ≤ r) (h1 : r ^ 2 ≤ N)
    (h2 : r ^ 2 * N ^ 2 ≤ n ^ 3) (h3 : N ≤ n.choose 2)
    (h : ¬ (2 * (r * k) ≤ n ∧ 2 * (r * (k - 1)) ≤ N ∧ 32 * N ≤ n ^ 2)) :
    N ≤ 1024 ^ 2 + 4 * k ^ 2 := by
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  by_cases h4 : 32 * N ≤ n ^ 2
  · by_cases h5 : 2 * (r * k) ≤ n
    · -- `r² ≤ N < 2 r k`
      have h6 : N < 2 * (r * (k - 1)) := by
        by_contra h6; exact h ⟨h5, not_lt.1 h6, h4⟩
      have h7 : N < 2 * (r * k) :=
        h6.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le k 1)))
      have h8 : r < 2 * k := by
        by_contra h8
        have := Nat.mul_le_mul_left r (not_lt.1 h8)
        nlinarith
      nlinarith
    · push Not at h5
      have h6 : n ^ 2 ≤ 4 * k ^ 2 * N := by
        calc n ^ 2 ≤ (2 * (r * k)) ^ 2 := Nat.pow_le_pow_left h5.le 2
          _ = 4 * k ^ 2 * r ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      by_contra h7
      have h8 : 4 * k ^ 2 < N := by omega
      have h9 : N ^ 2 ≤ n ^ 3 := (Nat.le_mul_of_pos_left _ (by positivity)).trans h2
      -- `n² < N²`, so `n < N` and `N² ≤ n³ < 4 k² N n ≤ N² n`
      have h10 : n ^ 2 < N ^ 2 := by nlinarith
      have h11 : n < N := lt_of_pow_lt_pow_left₀ 2 (by positivity) h10
      have h12 : n ^ 2 * N ^ 2 ≤ 4 * k ^ 2 * n ^ 3 := by
        calc n ^ 2 * N ^ 2 ≤ (2 * (r * k)) ^ 2 * N ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h5.le 2)
          _ = 4 * k ^ 2 * (r ^ 2 * N ^ 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h2
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at h3; omega
        · exact hn
      have h13 : N ^ 2 ≤ 4 * k ^ 2 * n := by
        have : n ^ 2 * N ^ 2 ≤ n ^ 2 * (4 * k ^ 2 * n) := h12.trans_eq (by ring)
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      have h14 : 4 * k ^ 2 * n ≤ N * n := Nat.mul_le_mul_right _ h8.le
      nlinarith
  · push Not at h4
    have h9 : N ^ 2 ≤ n ^ 3 := (Nat.le_mul_of_pos_left _ (by positivity)).trans h2
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at h3; omega
      · exact hn
    have h10 : n < 1024 := by
      have h11 : n ^ 3 * n < n ^ 3 * 1024 := by
        calc n ^ 3 * n = (n ^ 2) ^ 2 := by ring
          _ < (32 * N) ^ 2 := Nat.pow_lt_pow_left h4 two_ne_zero
          _ = 1024 * N ^ 2 := by ring
          _ ≤ 1024 * n ^ 3 := Nat.mul_le_mul_left _ h9
          _ = _ := by ring
      exact lt_of_mul_lt_mul_left h11 (Nat.zero_le _)
    have h11 : N ≤ n ^ 2 := h3.trans (Nat.choose_le_pow n 2)
    nlinarith

/-- The probability that `r` given trees of order `k` without common points are isolated, with a
bound of the error that depends only on `k`. -/
theorem abs_isoProb_sub_le (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r n N : ℕ, 0 < N →
    N ≤ n.choose 2 → r * k ≤ n → error r n N ≤ 1 →
      |isoProb n N (r * k) (r * (k - 1)) -
        (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))| ≤
        C * error r n N *
          ((2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))) := by
  set K : ℕ := 1024 ^ 2 + 4 * k ^ 2 with hK
  set A : ℝ := 150 * (k : ℝ) ^ 2 with hA
  set D : ℝ := (2 * Real.exp 3) ^ (K * k) with hD
  have hA0 : 0 ≤ A := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨A * Real.exp A + D * K, by positivity, fun r n N hN h hrk herr => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h; omega
    · exact hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨e1, e2, e3, e4⟩ := le_error r hn hN
  have hE := error_nonneg r n N
  set E := error r n N with hEdef
  have hexp : 2 * (N : ℝ) * r * k / n = 2 * N * ((r * k : ℕ) : ℝ) / n := by push_cast; ring
  rw [hexp]
  set T : ℝ := (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) *
    Real.exp (-(2 * N * ((r * k : ℕ) : ℝ) / n)) with hT
  have hT0 : 0 ≤ T := by positivity
  have her : (r * (k - 1) : ℕ) ≤ r * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
  by_cases hsmall : 2 * (r * k) ≤ n ∧ 2 * (r * (k - 1)) ≤ N ∧ 32 * N ≤ n ^ 2
  · obtain ⟨δ, hδ, hiso⟩ := isoProb_eq_exp hsmall.1 hsmall.2.1 hsmall.2.2
    have hv : ((r * k : ℕ) : ℝ) = r * k := by push_cast; ring
    have he : ((r * (k - 1) : ℕ) : ℝ) ≤ r * k := by exact_mod_cast her
    have he0 : (0 : ℝ) ≤ ((r * (k - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrk2 : (r : ℝ) * k ≤ (r : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      have : r * k ≤ (r * k) ^ 2 := Nat.le_self_pow two_ne_zero _
      rw [← mul_pow]; exact_mod_cast this
    have hδ' : |δ| ≤ A * E := by
      refine hδ.trans ?_
      rw [hv]
      have t1 : 3 * ((r * (k - 1) : ℕ) : ℝ) ^ 2 / N ≤ 3 * (k : ℝ) ^ 2 * E := by
        calc 3 * ((r * (k - 1) : ℕ) : ℝ) ^ 2 / N ≤ 3 * ((r : ℝ) * k) ^ 2 / N := by gcongr
          _ = 3 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 / N) := by ring
          _ ≤ _ := by gcongr
      have t2 : 2 * (N : ℝ) * ((r : ℝ) * k) ^ 2 / (n : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 * E := by
        calc 2 * (N : ℝ) * ((r : ℝ) * k) ^ 2 / (n : ℝ) ^ 2 =
              2 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 * N / (n : ℝ) ^ 2) := by ring
          _ ≤ _ := by gcongr
      have t3 : 4 * ((r * (k - 1) : ℕ) : ℝ) * ((r : ℝ) * k) / n ≤ 4 * (k : ℝ) ^ 2 * E := by
        calc 4 * ((r * (k - 1) : ℕ) : ℝ) * ((r : ℝ) * k) / n ≤
              4 * ((r : ℝ) * k) * ((r : ℝ) * k) / n := by gcongr
          _ = 4 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 / n) := by ring
          _ ≤ _ := by gcongr
      have t4 : 2 * ((r * (k - 1) : ℕ) : ℝ) / n ≤ 2 * (k : ℝ) ^ 2 * E := by
        calc 2 * ((r * (k - 1) : ℕ) : ℝ) / n ≤ 2 * ((r : ℝ) ^ 2 * (k : ℝ) ^ 2) / n := by
              gcongr; exact he.trans hrk2
          _ = 2 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 / n) := by ring
          _ ≤ _ := by gcongr
      have t5 : 3 * (N : ℝ) * ((r : ℝ) * k) / (n : ℝ) ^ 2 ≤ 3 * (k : ℝ) ^ 2 * E := by
        calc 3 * (N : ℝ) * ((r : ℝ) * k) / (n : ℝ) ^ 2 ≤
              3 * N * ((r : ℝ) ^ 2 * (k : ℝ) ^ 2) / (n : ℝ) ^ 2 := by gcongr
          _ = 3 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 * N / (n : ℝ) ^ 2) := by ring
          _ ≤ _ := by gcongr
      have t6 : 8 * ((r * (k - 1) : ℕ) : ℝ) * N / (n : ℝ) ^ 2 ≤ 8 * (k : ℝ) ^ 2 * E := by
        calc 8 * ((r * (k - 1) : ℕ) : ℝ) * N / (n : ℝ) ^ 2 ≤
              8 * ((r : ℝ) ^ 2 * (k : ℝ) ^ 2) * N / (n : ℝ) ^ 2 := by
              gcongr; exact he.trans hrk2
          _ = 8 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 * N / (n : ℝ) ^ 2) := by ring
          _ ≤ _ := by gcongr
      have t7 : 128 * (N : ℝ) ^ 2 * ((r : ℝ) * k) / (n : ℝ) ^ 3 ≤ 128 * (k : ℝ) ^ 2 * E := by
        calc 128 * (N : ℝ) ^ 2 * ((r : ℝ) * k) / (n : ℝ) ^ 3 ≤
              128 * (N : ℝ) ^ 2 * ((r : ℝ) ^ 2 * (k : ℝ) ^ 2) / (n : ℝ) ^ 3 := by gcongr
          _ = 128 * (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 * (N : ℝ) ^ 2 / (n : ℝ) ^ 3) := by ring
          _ ≤ _ := by gcongr
      rw [hA]
      linarith
    have hδ1 : |δ| ≤ A := hδ'.trans (by nlinarith)
    have h1 : |Real.exp δ - 1| ≤ A * Real.exp A * E := by
      refine (abs_exp_sub_one_le_mul δ).trans ?_
      calc |δ| * Real.exp |δ| ≤ (A * E) * Real.exp A := by gcongr
        _ = _ := by ring
    rw [hiso, ← hT, show T * Real.exp δ - T = (Real.exp δ - 1) * T by ring, abs_mul,
      abs_of_nonneg hT0]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) hT0
    have : 0 ≤ D * K * E := by positivity
    nlinarith
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · -- no tree at all
      have h1 : isoProb n N (0 * k) (0 * (k - 1)) = 1 := by
        rw [isoProb, ite_eq_left (by simp)]
        have : (0 : ℝ) < (n.choose 2).choose N := by exact_mod_cast Nat.choose_pos h
        simp [this.ne']
      rw [h1, hT]
      simp
      positivity
    have h1 : r ^ 2 ≤ N := by
      have : (r : ℝ) ^ 2 / N ≤ 1 := e1.trans herr
      rw [div_le_one hN0] at this
      exact_mod_cast this
    have h2 : r ^ 2 * N ^ 2 ≤ n ^ 3 := by
      have : (r : ℝ) ^ 2 * (N : ℝ) ^ 2 / (n : ℝ) ^ 3 ≤ 1 := e2.trans herr
      rw [div_le_one (by positivity)] at this
      exact_mod_cast this
    have hNK : N ≤ K := le_of_not_small hr h1 h2 h hsmall
    have hKE : 1 ≤ K * E := by
      have h3 : (1 : ℝ) / N ≤ E := by
        refine le_trans ?_ e1
        gcongr
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      have h4 : (N : ℝ) ≤ K := by exact_mod_cast hNK
      calc (1 : ℝ) = N * (1 / N) := by field_simp
        _ ≤ K * E := by gcongr
    have h5 : isoProb n N (r * k) (r * (k - 1)) ≤ D * T := by
      by_cases he : r * (k - 1) ≤ N
      · refine (isoProb_le_exp he h hrk (pairs_outside_add_edges_le hrk ?_)).trans ?_
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [Nat.add_sub_cancel_left]
          nlinarith
        · refine mul_le_mul_of_nonneg_right ?_ hT0
          refine pow_le_pow_right₀ ?_ ?_
          · have := Real.add_one_le_exp (3 : ℝ)
            linarith
          · refine her.trans (Nat.mul_le_mul_right _ ?_)
            exact (Nat.le_self_pow two_ne_zero r).trans (h1.trans hNK)
      · rw [isoProb, ite_eq_right he]; positivity
    have h6 := isoProb_nonneg n N (r * k) (r * (k - 1))
    have h7 : 1 ≤ D := by
      refine one_le_pow₀ ?_
      have := Real.add_one_le_exp (3 : ℝ)
      linarith
    have h8 : |isoProb n N (r * k) (r * (k - 1)) - T| ≤ D * T := by
      rw [abs_le]
      constructor <;> nlinarith
    refine h8.trans ?_
    have h9 : 0 ≤ A * Real.exp A * E * T := by positivity
    have h10 : D * T ≤ D * T * (K * E) := le_mul_of_one_le_right (by positivity) hKE
    nlinarith

/-- `r` trees of order `k` without common points have `r k` points together. -/
private theorem mul_le_of_disjoint {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hS : ∀ i, S i ∈ trees k n) (hdisj : Pairwise fun i j => Disjoint (S i).verts (S j).verts) :
    r * k ≤ n := by
  classical
  have h1 : #(univ.biUnion fun i => (S i).verts.toFinset) = ∑ i, (S i).verts.ncard := by
    rw [card_biUnion fun i _ j _ hij => Set.disjoint_toFinset.2 (hdisj hij)]
    exact sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
  have h2 := card_le_univ (univ.biUnion fun i => (S i).verts.toFinset)
  rw [h1, sum_congr rfl fun i _ => (hS i).2, Fintype.card_fin] at h2
  simpa using h2

/-- **(2.14)** (`eq:2.14`), the asymptotic formula, with a bound that depends only on `k`; (2.13) is
the case `r = 1`. The remainder is `error r n N = r² (1/N + N²/n³)` in place of the printed
`O(r² N / n²)`, which is too small: for `r = 1` the relative error is asymptotically
`-(k - 1)(k - 2) / (2N)` when `k ≥ 3` and `N ~ √n`, and `-2N²/n³` when `k = 1` and
`N ~ n log n`. -/
theorem equation2_14 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ r n N : ℕ, 0 < N → N ≤ n.choose 2 →
    error r n N ≤ 1 → ∀ S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph, (∀ i, S i ∈ trees k n) →
      (Pairwise fun i j => Disjoint (S i).verts (S j).verts) →
        |prob n N (fun G => ∀ i, IsIsolated (S i) G) -
          (2 * N / (n : ℝ) ^ 2) ^ ((k - 1) * r) * Real.exp (-(2 * N * r * k / n))| ≤
          C * error r n N *
            ((2 * N / (n : ℝ) ^ 2) ^ ((k - 1) * r) * Real.exp (-(2 * N * r * k / n))) := by
  obtain ⟨C, -, hC⟩ := abs_isoProb_sub_le hk
  refine ⟨C, fun r n N hN h herr S hS hdisj => ?_⟩
  have h1 : prob n N (fun G => ∀ i, IsIsolated (S i) G) =
      isoProb n N (r * k) (r * (k - 1)) := by
    by_cases hr : r * (k - 1) ≤ N
    · rw [equation2_14_exact hk h hr S hS hdisj, isoProb, ite_eq_left hr]
    · have h1 := prob_forall_isIsolated (N := N) univ S fun i _ j _ hij => hdisj hij
      have h2 : ∀ i, (S i).edgeSet.ncard = k - 1 := fun i => ncard_edgeSet_of_mem_trees (hS i)
      simpa only [mem_univ, true_implies, h2, fun i => (hS i).2, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul] using h1
  rw [h1, mul_comm (k - 1) r]
  exact hC r n N hN h (mul_le_of_disjoint hS hdisj) herr

/-- The sum on the left side of (2.16): the binomial moment of order `r` of `τ_k` is the sum over
the combinations of `r` trees, and the combinations with common points do not contribute, by
(2.15). -/
theorem mean_choose_treeCount_eq_sum (k r : ℕ) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      1 / r.factorial * ∑ S ∈ disjointTuples r (trees k n),
        prob n N fun G => ∀ i, IsIsolated (S i) G := by
  classical
  have h1 : ∀ G : SimpleGraph (Fin n), (treeCount k G).descFactorial r =
      #{S ∈ disjointTuples r (trees k n) | ∀ i, IsIsolated (S i) G} := by
    intro G
    rw [treeCount_eq]
    have h2 := Fintype.card_embedding_eq (α := Fin r) (β := {S ∈ trees k n | IsIsolated S G})
    rw [Fintype.card_fin, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at h2
    rw [← h2, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun f => ⟨fun i => (f i).1, ?_⟩,
      fun S => ⟨fun i => ⟨S.1 i, ?_⟩, ?_⟩, fun f => rfl, fun S => rfl⟩
    · refine mem_filter.2 ⟨mem_disjointTuples.2 ⟨fun i => (f i).2.1, fun i j hij => ?_⟩,
        fun i => (f i).2.2⟩
      by_contra hd
      exact equation2_15 (f i).2.1 (f j).2.1 (fun h => hij (f.injective (Subtype.ext h))) hd G
        ⟨(f i).2.2, (f j).2.2⟩
    · have := mem_filter.1 S.2
      exact ⟨(mem_disjointTuples.1 this.1).1 i, this.2 i⟩
    · intro i j hij
      by_contra hne
      have := mem_disjointTuples.1 (mem_filter.1 S.2).1
      have hS : S.1 i = S.1 j := congrArg Subtype.val hij
      obtain ⟨⟨v, hv⟩⟩ := (this.1 i).1.connected.nonempty
      exact Set.disjoint_left.1 (this.2 hne) hv (hS ▸ hv)
  have h2 := mean_card (n := n) (N := N) (disjointTuples r (trees k n))
    fun S G => ∀ i, IsIsolated (S i) G
  rw [← h2, ← mean_const_mul]
  refine mean_congr fun G _ => ?_
  have h3 : ((treeCount k G).descFactorial r : ℝ) = r.factorial * (treeCount k G).choose r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have h4 : (r.factorial : ℝ) ≠ 0 := by positivity
  calc ((treeCount k G).choose r : ℝ)
      = 1 / r.factorial * ((treeCount k G).descFactorial r : ℝ) := by rw [h3]; field_simp
    _ = _ := by rw [h1]; congr!

/-- The number of the ordered combinations of `r` trees of order `k` without common points, by
Cayley's formula. -/
theorem card_disjointTuples_trees (hk : 1 ≤ k) (r : ℕ) :
    (#(disjointTuples r (trees k n)) : ℝ) =
      ((k : ℝ) ^ (k - 2) / k.factorial) ^ r * n.descFactorial (r * k) := by
  have h2 := ncard_disjoint_tuples (r := r) (fun _ {V} (G : SimpleGraph V) => G.IsTree)
    (fun _ {V W G H} φ h => φ.isTree_iff.1 h) (fun _ => k) (univ : Finset (Fin n))
  have h3 : #(disjointTuples r (trees k n)) =
      {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph |
        (∀ i, (S i).verts ⊆ (univ : Finset (Fin n)) ∧ (S i).verts.ncard = k ∧ (S i).coe.IsTree) ∧
          Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard := by
    rw [disjointTuples, ← Set.ncard_eq_toFinset_card]
    congr 1
    ext S
    simp [trees, and_comm]
  rw [← h3] at h2
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    External.Cayley1889.card_trees hk] at h2
  have hk : ((k.factorial : ℕ) : ℝ) ^ r ≠ 0 := by positivity
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff hk]
  have h4 : ((#(disjointTuples r (trees k n)) * k.factorial ^ r : ℕ) : ℝ) =
      ((n.descFactorial (r * k) * (k ^ (k - 2)) ^ r : ℕ) : ℝ) := congrArg _ h2
  push_cast at h4
  rw [h4]; ring

/-- `n^m (1 - m² / n) ≤ n (n - 1) ⋯ (n - m + 1)`. -/
private theorem pow_sub_descFactorial_le (hn : 0 < n) (m : ℕ) :
    (n : ℝ) ^ m - n.descFactorial m ≤ (m : ℝ) ^ 2 / n * (n : ℝ) ^ m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_ge n m with h | h
  · have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 / n := by
      rw [le_div_iff₀ hn0, one_mul]
      exact_mod_cast h.le.trans (Nat.le_self_pow two_ne_zero m)
    have h2 : (0 : ℝ) ≤ n.descFactorial m := Nat.cast_nonneg _
    have h3 : (n : ℝ) ^ m ≤ (m : ℝ) ^ 2 / n * (n : ℝ) ^ m :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  · have h1 : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ n.descFactorial m := by
      exact_mod_cast Nat.pow_sub_le_descFactorial n m
    have h2 : (1 - m / n : ℝ) ^ m * (n : ℝ) ^ m ≤ ((n + 1 - m : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]
      have h3 : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast h
      have h4 : 0 ≤ (1 - (m : ℝ) / n) * n := mul_nonneg (by linarith) hn0.le
      refine pow_le_pow_left₀ h4 ?_ m
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
      linarith
    have h3 : 1 + (m : ℝ) * (-(m / n)) ≤ (1 + -(m / n : ℝ)) ^ m := by
      refine one_add_mul_le_pow ?_ m
      have : (m : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast h
      linarith
    have h4 : (1 + (m : ℝ) * (-(m / n))) * (n : ℝ) ^ m ≤ (1 - m / n : ℝ) ^ m * (n : ℝ) ^ m := by
      gcongr
      exact h3
    have h5 : (1 + (m : ℝ) * (-(m / n))) * (n : ℝ) ^ m =
        (n : ℝ) ^ m - (m : ℝ) ^ 2 / n * (n : ℝ) ^ m := by ring
    linarith

/-- **(2.16)** (`eq:2.16`). The binomial moments of the number of isolated trees of order `k`, with
a bound that depends only on `k`. The paper prints the exponent `r k - 1` for `r (k - 1)`. The
remainder is `error r n N = r² (1/N + N²/n³)` in place of the printed `O(r² N / n²)`, which is too
small for the same reason as in (2.14): it omits errors of the orders `1/N` and `N²/n³`. -/
theorem equation2_16 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ r n N : ℕ, 0 < N → N ≤ n.choose 2 →
    error r n N ≤ 1 →
      |mean n N (fun G => ((treeCount k G).choose r : ℝ)) -
        ((k : ℝ) ^ (k - 2) / k.factorial) ^ r * ((n : ℝ) ^ (k * r) / r.factorial) *
          (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))| ≤
        C * error r n N * (((k : ℝ) ^ (k - 2) / k.factorial) ^ r *
          ((n : ℝ) ^ (k * r) / r.factorial) *
          (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))) := by
  obtain ⟨C', hC'⟩ := equation2_14 hk
  set C := max C' 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C + (k : ℝ) ^ 2, fun r n N hN h herr => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h; omega
    · exact hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE := error_nonneg r n N
  have hEn := (le_error r hn hN).2.2.1
  set E := error r n N with hEdef
  set T : ℝ := (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n)) with hT
  have hT0 : 0 ≤ T := by positivity
  set q : ℝ := ((k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial with hq
  have hq0 : 0 ≤ q := by positivity
  set d : ℝ := (n.descFactorial (r * k) : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdn : d ≤ (n : ℝ) ^ (r * k) := by
    rw [hd]; exact_mod_cast Nat.descFactorial_le_pow n (r * k)
  have hdn' := pow_sub_descFactorial_le hn (r * k)
  have hmain : ((k : ℝ) ^ (k - 2) / k.factorial) ^ r * ((n : ℝ) ^ (k * r) / r.factorial) *
      (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n)) =
        q * (n : ℝ) ^ (r * k) * T := by rw [hq, hT, mul_comm k r]; ring
  rw [hmain, mean_choose_treeCount_eq_sum]
  -- the sum over the combinations of `r` trees, term by term
  have h1 : |∑ S ∈ disjointTuples r (trees k n), prob n N (fun G => ∀ i, IsIsolated (S i) G) -
      #(disjointTuples r (trees k n)) * T| ≤ #(disjointTuples r (trees k n)) * (C * E * T) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun S hS => ?_)
    have hS := mem_disjointTuples.1 hS
    have h2 := hC' r n N hN h herr S hS.1 hS.2
    rw [mul_comm (k - 1) r, ← hT, ← hEdef] at h2
    refine h2.trans ?_
    gcongr
    exact le_max_left _ _
  rw [card_disjointTuples_trees hk, ← hd] at h1
  have hr : (0 : ℝ) < r.factorial := by positivity
  set P : ℝ := ∑ S ∈ disjointTuples r (trees k n), prob n N fun G => ∀ i, IsIsolated (S i) G
  have h2 : |1 / (r.factorial : ℝ) * P - q * d * T| ≤ q * d * (C * E * T) := by
    have e1 : 1 / (r.factorial : ℝ) * P - q * d * T =
        1 / (r.factorial : ℝ) * (P - ((k : ℝ) ^ (k - 2) / k.factorial) ^ r * d * T) := by
      rw [hq]; ring
    rw [e1, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [hq]; ring
  have h3 : |q * d * T - q * (n : ℝ) ^ (r * k) * T| ≤
      (k : ℝ) ^ 2 * E * (q * (n : ℝ) ^ (r * k) * T) := by
    have e1 : q * d * T - q * (n : ℝ) ^ (r * k) * T = -(q * T * ((n : ℝ) ^ (r * k) - d)) := by ring
    rw [e1, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hdn))]
    calc q * T * ((n : ℝ) ^ (r * k) - d) ≤
          q * T * (((r * k : ℕ) : ℝ) ^ 2 / n * (n : ℝ) ^ (r * k)) := by gcongr
      _ = (k : ℝ) ^ 2 * ((r : ℝ) ^ 2 / n) * (q * (n : ℝ) ^ (r * k) * T) := by push_cast; ring
      _ ≤ _ := by gcongr
  calc _ ≤ |1 / (r.factorial : ℝ) * P - q * d * T| + |q * d * T - q * (n : ℝ) ^ (r * k) * T| :=
        abs_sub_le _ _ _
    _ ≤ q * (n : ℝ) ^ (r * k) * (C * E * T) + (k : ℝ) ^ 2 * E * (q * (n : ℝ) ^ (r * k) * T) := by
        refine add_le_add (h2.trans ?_) h3
        gcongr
    _ = _ := by ring

/-- The main term of (2.16) is `M_{n,N}^r / r!`. -/
theorem mainTerm2_16 (hk : 1 ≤ k) (hn : 0 < n) (r N : ℕ) :
    ((k : ℝ) ^ (k - 2) / k.factorial) ^ r * ((n : ℝ) ^ (k * r) / r.factorial) *
      (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n)) =
        treeMean k n N ^ r / r.factorial := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℝ) ^ (k * r) * (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) =
      (n * (2 * N / n : ℝ) ^ (k - 1)) ^ r := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, pow_mul, mul_comm r j, pow_mul, ← mul_pow]
    congr 1
    rw [pow_add, pow_one, mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : Real.exp (-(2 * N * r * k / n)) = Real.exp (-(k * (2 * N / n))) ^ r := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  calc _ = ((k : ℝ) ^ (k - 2) / k.factorial) ^ r *
        ((n : ℝ) ^ (k * r) * (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1))) *
          Real.exp (-(2 * N * r * k / n)) / r.factorial := by ring
    _ = _ := by
      rw [h1, h2, ← mul_pow, ← mul_pow, treeMean, m]
      congr 2
      ring

private theorem treeMean_nonneg (k n N : ℕ) : 0 ≤ treeMean k n N := by
  unfold treeMean m; positivity

/-- **(2.18)** (`eq:2.18`). The mean number of isolated trees of order `k`. The remainder is
`error 1 n N = 1/N + N²/n³` in place of the printed `O(N / n²)`, which is too small: the relative
error is asymptotically `-(k - 1)(k - 2) / (2N)` when `k ≥ 3` and `N ~ √n`, and `-2N²/n³` when
`k = 1` and `N ~ n log n`. -/
theorem equation2_18 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ n N : ℕ, 0 < N → N ≤ n.choose 2 →
    error 1 n N ≤ 1 →
      |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
        C * error 1 n N * treeMean k n N := by
  obtain ⟨C, hC⟩ := equation2_16 hk
  refine ⟨C, fun n N hN h herr => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h; omega
    · exact hn
  have := hC 1 n N hN h herr
  rw [mainTerm2_16 hk hn] at this
  simpa using this

/-- A bound for the binomial moments that is uniform in their order: `M^r / r!` up to a constant to
the power `r`. -/
theorem mean_choose_treeCount_le (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r n N : ℕ, 0 < n →
    N ≤ n.choose 2 → mean n N (fun G => ((treeCount k G).choose r : ℝ)) ≤
      (C * treeMean k n N) ^ r / r.factorial := by
  refine ⟨(2 * Real.exp 3) ^ (k - 1), by positivity, fun r n N hn h => ?_⟩
  have hM := treeMean_nonneg k n N
  have hR : 0 ≤ ((2 * Real.exp 3) ^ (k - 1) * treeMean k n N) ^ r / r.factorial := by positivity
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [mean_const h]
  rw [mean_choose_treeCount_eq_isoProb hk]
  rcases Nat.lt_or_ge n (r * k) with hrk | hrk
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hrk]
    simpa using hR
  by_cases he : r * (k - 1) ≤ N
  · have h1 := isoProb_le_exp he h hrk (pairs_outside_add_edges_le hrk (by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]
      nlinarith))
    have h2 : (n.descFactorial (r * k) : ℝ) ≤ (n : ℝ) ^ (k * r) := by
      rw [mul_comm k r]; exact_mod_cast Nat.descFactorial_le_pow n (r * k)
    have h3 := isoProb_nonneg n N (r * k) (r * (k - 1))
    calc _ ≤ ((k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial * (n : ℝ) ^ (k * r) *
          ((2 * Real.exp 3) ^ (r * (k - 1)) * ((2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) *
            Real.exp (-(2 * N * (r * k : ℕ) / n)))) := by gcongr
      _ = (2 * Real.exp 3) ^ (r * (k - 1)) *
          (((k : ℝ) ^ (k - 2) / k.factorial) ^ r * ((n : ℝ) ^ (k * r) / r.factorial) *
            (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))) := by
        rw [show 2 * (N : ℝ) * (r * k : ℕ) / n = 2 * N * r * k / n by push_cast; ring]
        ring
      _ = _ := by
        rw [mainTerm2_16 hk hn, mul_comm r (k - 1), pow_mul, mul_pow _ (treeMean k n N)]; ring
  · rw [isoProb, ite_eq_right he, mul_zero]
    exact hR

/-- The binomial moments of the number of isolated trees of order `k` tend to `a^r / r!` when
`M_{n,N}` tends to `a`, `N` tends to infinity and `N = o(n^{3/2})`. -/
theorem tendsto_mean_choose_treeCount (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto N atTop atTop)
    (hsmall : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0)) {a : ℝ}
    (hM : Tendsto (fun n => treeMean k n (N n)) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => ((treeCount k G).choose r : ℝ)) atTop
      (𝓝 (a ^ r / r.factorial)) := by
  obtain ⟨C, hC⟩ := equation2_16 hk
  have h1 : Tendsto (fun n => error r n (N n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (1 : ℝ) / N n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hlim)
    simpa [error] using (h2.add hsmall).const_mul ((r : ℝ) ^ 2)
  have h3 := (hM.pow r).div_const (r.factorial : ℝ)
  have h4 : Tendsto (fun n => C * error r n (N n) * (treeMean k n (N n) ^ r / r.factorial)) atTop
      (𝓝 0) := by simpa using (h1.const_mul C).mul h3
  have h5 : Tendsto (fun n => mean n (N n) (fun G => ((treeCount k G).choose r : ℝ)) -
      treeMean k n (N n) ^ r / r.factorial) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [hN, hlim.eventually_gt_atTop 0, h1.eventually_le_const one_pos,
      eventually_gt_atTop 0] with n hn hn' hE hn0
    have := hC r n (N n) hn' hn hE
    rwa [mainTerm2_16 hk hn0] at this
  simpa using h5.add h3

/-- When `M_{n,N}` tends to `a`, the convergence of the binomial moments of `τ_k` to `a^r / r!` is
uniform in their order `r`. -/
theorem tendstoUniformlyOn_mean_choose_treeCount (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Admissible N)
    {a : ℝ} (hM : Tendsto (fun n => treeMean k n (N n)) atTop (𝓝 a))
    (h : ∀ r, 1 ≤ r → Tendsto (fun n => mean n (N n) fun G => ((treeCount k G).choose r : ℝ)) atTop
      (𝓝 (a ^ r / r.factorial))) :
    TendstoUniformlyOn (fun n r => mean n (N n) fun G => ((treeCount k G).choose r : ℝ))
      (fun r : ℕ => a ^ r / r.factorial) atTop (Set.Ici 1) := by
  have ha : 0 ≤ a := ge_of_tendsto' hM fun n => treeMean_nonneg _ _ _
  obtain ⟨C, hC0, hC⟩ := mean_choose_treeCount_le hk
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- the terms with a large `r` are small, uniformly in `n`
  have h1 := (Real.summable_pow_div_factorial (C * (a + 1))).tendsto_atTop_zero.eventually_lt_const
    (half_pos hε)
  have h2 := (Real.summable_pow_div_factorial a).tendsto_atTop_zero.eventually_lt_const
    (half_pos hε)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.and h2)
  have h3 : ∀ᶠ n in atTop, ∀ r ∈ Ico 1 R,
      dist (a ^ r / r.factorial) (mean n (N n) fun G => ((treeCount k G).choose r : ℝ)) < ε := by
    rw [eventually_all_finset]
    intro r hr
    have := (h r (mem_Ico.1 hr).1).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with n hn
    rwa [dist_comm]
  filter_upwards [h3, hN, eventually_gt_atTop 0, hM.eventually_le_const (lt_add_one a)]
    with n hn hNn hn0 hMn r hr1
  rcases Nat.lt_or_ge r R with hr | hr
  · exact hn r (mem_Ico.2 ⟨hr1, hr⟩)
  · obtain ⟨h4, h5⟩ := hR r hr
    have h6 : mean n (N n) (fun G => ((treeCount k G).choose r : ℝ)) < ε / 2 := by
      refine lt_of_le_of_lt ((hC r n (N n) hn0 hNn).trans ?_) h4
      have := treeMean_nonneg k n (N n)
      gcongr
    have h7 : 0 ≤ mean n (N n) (fun G => ((treeCount k G).choose r : ℝ)) :=
      mean_nonneg fun G _ => Nat.cast_nonneg _
    have h8 : 0 ≤ a ^ r / r.factorial := by positivity
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A number of edges of smaller order than `n²` is at most the number of pairs. -/
theorem admissible_of_tendsto_div_sq {N : ℕ → ℕ}
    (h : Tendsto (fun n => (N n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0)) : Admissible N := by
  filter_upwards [h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4), eventually_ge_atTop 2]
    with n hn hn2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  rw [div_le_iff₀ (by positivity)] at hn
  have : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast this

/-- When `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ > 0`, then `N` tends to infinity, `N = o(n)`, and
`M_{n,N}` tends to `λ`. -/
theorem tendsto_treeMean_2a (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) :
    Tendsto N atTop atTop ∧ Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 0) ∧
      Tendsto (fun n => treeMean k n (N n)) atTop (𝓝 (treeParameter k ϱ)) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set s : ℝ := (k - 2 : ℝ) / (k - 1) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : 0 < 1 - s := by
    rw [hs, sub_pos, div_lt_one (by linarith)]; linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    have := hN.pos_mul_atTop hϱ ((tendsto_rpow_atTop hs0).comp hcast)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    field_simp
  have h2 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 0) := by
    have := hN.mul ((tendsto_rpow_neg_atTop hs1).comp hcast)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc]
    congr 1
    rw [← Real.rpow_add_one hn0.ne']
    congr 1; ring
  refine ⟨tendsto_natCast_atTop_iff.1 h1, h2, ?_⟩
  have h3 : Tendsto (fun n => (2 * (N n / (n : ℝ) ^ s)) ^ (k - 1) *
      Real.exp (-(k * (2 * (N n / n)))) * ((k : ℝ) ^ (k - 2) / k.factorial)) atTop
        (𝓝 ((2 * ϱ) ^ (k - 1) * Real.exp (-(k * (2 * 0))) * ((k : ℝ) ^ (k - 2) / k.factorial))) :=
    (((hN.const_mul 2).pow _).mul ((Real.continuous_exp.tendsto _).comp
      ((h2.const_mul 2).const_mul (k : ℝ)).neg)).mul_const _
  have e : (2 * ϱ) ^ (k - 1) * Real.exp (-(k * (2 * 0))) * ((k : ℝ) ^ (k - 2) / k.factorial) =
      treeParameter k ϱ := by simp [treeParameter]; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : ((n : ℝ) ^ s) ^ (k - 1) = (n : ℝ) ^ (k - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hs]
    push_cast
    have : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h5 : (2 * (N n / (n : ℝ) ^ s)) ^ (k - 1) = n * (2 * N n / n) ^ (k - 1) := by
    rw [mul_div_assoc, mul_pow, mul_pow, div_pow, div_pow, h4]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 3 + j - 1 = (3 + j - 2) + 1 by omega, pow_succ (n : ℝ)]
    field_simp
  rw [h5, treeMean, m, show 2 * ((N n : ℝ) / n) = 2 * N n / n by ring]
  ring

/-- **(2.17)** (`eq:2.17`). When `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ`, the binomial moments of
`τ_k` tend to `λ^r / r!`, uniformly in `r`.

Departure from the paper: the paper takes the uniformity in `r` from (2.16), whose error is small
only when `r²` is of smaller order than `N`. For large `r` the proof uses that both sides are at
most `C^r / r!` (`mean_choose_treeCount_le`). -/
theorem equation2_17 (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) :
    TendstoUniformlyOn (fun n r => mean n (N n) fun G => ((treeCount k G).choose r : ℝ))
      (fun r : ℕ => ((2 * ϱ) ^ (k - 1) * (k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial)
      atTop (Set.Ici 1) := by
  obtain ⟨h1, h2, h3⟩ := tendsto_treeMean_2a hk hϱ hN
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hadm : Admissible N := by
    refine admissible_of_tendsto_div_sq ?_
    have := h2.mul hinv
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  have hsmall : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have := (h2.pow 2).mul hinv
    rw [zero_pow two_ne_zero, zero_mul] at this
    exact this.congr fun n => by ring
  exact tendstoUniformlyOn_mean_choose_treeCount (by omega) hadm h3 fun r _ =>
    tendsto_mean_choose_treeCount (by omega) hadm h1 hsmall h3 r

end Erdos1960
