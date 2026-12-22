module

public import Erdos1960.Model.Evolution
public import Erdos1960.Section2.Theorem2c
public import Erdos1960.Section9.FirstMoment

/-! # Section 9: Theorem 9c

The life-time of the isolated trees during the evolution, and the trees that survive when `N` is of
the order of magnitude `n log n`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {k : ℕ}

/-- **Section 9** (`s9:survive`). For `N(n) ~ (1/2k) n log n` only isolated trees of order at most
`k` survive: with probability tending to `1`, all components but one are trees of order at most `k`.

Departure from the paper: the paper cites Theorem 2c, which is about the isolated trees of one order
at their own threshold, and says nothing of the other orders or of the components with cycles. Here
the mean number of the components with more than `k` and at most `n/2` points, and that of the
components with at most `k` points that are not trees, tend to `0`. At most one component has more
than `n/2` points. -/
theorem tendsto_prob_survive (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C₀ : G.ConnectedComponent,
      ∀ C : G.ConnectedComponent, C ≠ C₀ → (G.induce C.supp).IsTree ∧ C.supp.ncard ≤ k) atTop
      (𝓝 1) := by
  have hadm := Section9.admissible_of_tendsto_log hk hN
  have h1 := (Section9.tendsto_prob_middle_component hk hN).add
    (Section9.tendsto_prob_small_not_isTree hk hN)
  rw [add_zero] at h1
  rw [Section9.tendsto_prob_one_iff hadm]
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (prob_mono fun G _ h => ?_).trans (prob_or_le _ _)
  by_contra h2
  rw [not_or] at h2
  obtain ⟨h2, h3⟩ := h2
  push Not at h2 h3
  refine h ?_
  by_cases h4 : ∃ C₀ : G.ConnectedComponent, n < 2 * C₀.supp.ncard
  · -- one component has more than half of the points
    obtain ⟨C₀, hC₀⟩ := h4
    refine ⟨C₀, fun C hC => ?_⟩
    have h5 : ¬ n < 2 * C.supp.ncard := fun h5 => by
      have h6 := Set.ncard_union_eq (G.pairwise_disjoint_supp_connectedComponent hC)
      have h7 := Set.ncard_le_card (C.supp ∪ C₀.supp)
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h7
      omega
    have h6 : C.supp.ncard ≤ k := by
      by_contra h7
      exact h5 (h2 C (not_le.1 h7))
    exact ⟨h3 C h6, h6⟩
  · push Not at h4
    refine ⟨G.connectedComponentMk ⟨0, hn⟩, fun C _ => ?_⟩
    have h6 : C.supp.ncard ≤ k := by
      by_contra h7
      exact absurd (h2 C (not_le.1 h7)) (not_lt.2 (h4 C))
    exact ⟨h3 C h6, h6⟩

/-- **Section 9** (`s9:connected`). If `(N(n) - (1/2) n log n) / n` tends to infinity, the whole
graph is connected with probability tending to `1`. -/
theorem tendsto_prob_connected {N : ℕ → ℕ} (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop atTop) :
    Tendsto (fun n => prob n (N n) SimpleGraph.Connected) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (prob_le_one _).trans_lt ha⟩
  -- the limit `e^{-e^{-2y}}` for `(1/2) n log n + y n` edges is near `1` for large `y`
  have h1 : Tendsto (fun y : ℝ => Real.exp (-Real.exp (-2 * y))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun y : ℝ => -2 * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have h3 := (Real.tendsto_exp_atBot.comp h2).neg
    rw [neg_zero] at h3
    have h4 := (Real.continuous_exp.tendsto 0).comp h3
    rwa [Real.exp_zero] at h4
  obtain ⟨y, hy, hy0⟩ := ((h1.eventually_const_lt ha).and (eventually_ge_atTop 0)).exists
  let N' : ℕ → ℕ := fun n => ⌊1 / 2 * n * Real.log n + y * n⌋₊
  have hN' : Tendsto (fun n : ℕ => (N' n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y) := by
    have h2 : Tendsto (fun n : ℕ => y - 1 / (n : ℝ)) atTop (𝓝 y) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub y
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have := Nat.lt_floor_add_one (1 / 2 * n * Real.log n + y * n : ℝ)
      rw [le_div_iff₀ hn0, sub_mul, one_div_mul_cancel hn0.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / 2 * n * Real.log n + y * n)
      rw [div_le_iff₀ hn0]
      linarith
  filter_upwards [(equation6 hN').eventually_const_lt hy, hN, h.eventually_ge_atTop y,
    eventually_ge_atTop 1] with n h2 h3 h4 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine h2.trans_le (prob_mono_edges ?_ h3 fun G H hGH hG => hG.mono hGH)
  rw [le_div_iff₀ hn0] at h4
  have h5 : (1 / 2 * n * Real.log n + y * n : ℝ) ≤ N n := by linarith
  exact Nat.floor_le_of_le h5

/-- The pairs with an endpoint in a tree of order `k`: their number, and that the `k - 1` edges of
the tree are among them. -/
private theorem touching_tree {n : ℕ} {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    [DecidablePred (· ∈ S.verts)] [Fintype S.edgeSet] (hS : S ∈ trees k n) :
    #(touching S.verts.toFinset) + (n - k).choose 2 = n.choose 2 ∧
      S.edgeSet.toFinset ⊆ touching S.verts.toFinset ∧ k - 1 ≤ #(touching S.verts.toFinset) := by
  classical
  have hE : S.edgeSet.ncard = k - 1 := ncard_edgeSet_of_mem_trees hS
  have hET : S.edgeSet.toFinset ⊆ touching S.verts.toFinset := fun e he => by
    rw [Set.mem_toFinset] at he
    have h1 : e ∈ pairs n :=
      mem_pairs.2 (SimpleGraph.not_isDiag_of_mem_edgeSet _ (S.edgeSet_subset he))
    have h2 : ∃ v ∈ S.verts, v ∈ e := by
      induction e with
      | _ u v => exact ⟨u, S.edge_vert he, by simp⟩
    simpa [touching] using ⟨h1, h2⟩
  refine ⟨?_, hET, ?_⟩
  · have := card_touching S.verts.toFinset
    rwa [← Set.ncard_eq_toFinset_card', hS.2] at this
  · rw [← hE, Set.ncard_eq_toFinset_card']; exact card_le_card hET

/-- For every graph with `N₁` edges in which a tree of order `k` is isolated, the probability that
the tree is still isolated when `s` edges are added has the same value: it does not depend on the
rest of the graph. -/
theorem probNew_isIsolated {n N₁ s : ℕ} {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hS : S ∈ trees k n) {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N₁) (hSG : IsIsolated S G) :
    probNew s G (fun U => IsIsolated S (G ⊔ SimpleGraph.fromEdgeSet U)) =
      (((n - k).choose 2 + (k - 1) - N₁).choose s : ℝ) / (n.choose 2 - N₁).choose s := by
  classical
  have hE : S.edgeSet.ncard = k - 1 := ncard_edgeSet_of_mem_trees hS
  obtain ⟨hTc, hET, hETc⟩ := touching_tree hS
  -- the pairs with an endpoint in the tree
  set T := touching S.verts.toFinset with hT
  have hmT : ∀ {e : Sym2 (Fin n)}, e ∈ T ↔ e ∈ pairs n ∧ ∃ v ∈ S.verts, v ∈ e := by
    simp [hT, touching]
  have h2 : ∀ U ∈ (newPairs G).powersetCard s,
      (IsIsolated S (G ⊔ SimpleGraph.fromEdgeSet U) ↔ Disjoint U (T \ S.edgeSet.toFinset)) := by
    intro U hU
    have hU := (mem_powersetCard.1 hU).1
    constructor
    · intro h
      refine disjoint_left.2 fun e he heT => ?_
      obtain ⟨heT, heS⟩ := Finset.mem_sdiff.1 heT
      refine heS (Set.mem_toFinset.2 ((h e (hmT.1 heT).2).1 ?_))
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
      exact Or.inr ⟨mem_coe.2 he, mem_pairs.1 (hmT.1 heT).1⟩
    · intro h e he
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_union, hSG e he]
      refine or_iff_left_of_imp fun heU => ?_
      have heU' := mem_coe.1 heU.1
      by_contra heS
      exact disjoint_left.1 h heU' (Finset.mem_sdiff.2
        ⟨hmT.2 ⟨(mem_newPairs_iff.1 (hU heU')).1, he⟩, fun h => heS (Set.mem_toFinset.1 h)⟩)
  have h3 : T \ S.edgeSet.toFinset ⊆ newPairs G := fun e he => by
    obtain ⟨heT, heS⟩ := Finset.mem_sdiff.1 he
    exact mem_newPairs_iff.2 ⟨(hmT.1 heT).1, fun h =>
      heS (Set.mem_toFinset.2 ((hSG e (hmT.1 heT).2).1 h))⟩
  have h4 : #(newPairs G \ (T \ S.edgeSet.toFinset)) = (n - k).choose 2 + (k - 1) - N₁ := by
    rw [card_sdiff_of_subset h3, card_newPairs hG, card_sdiff_of_subset hET,
      ← Set.ncard_eq_toFinset_card', hE]
    omega
  have h5 : {U ∈ (newPairs G).powersetCard s | Disjoint U (T \ S.edgeSet.toFinset)} =
      (newPairs G \ (T \ S.edgeSet.toFinset)).powersetCard s := by
    ext U
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  rw [probNew, card_powersetCard, card_newPairs hG]
  congr 2
  rw [← h4, ← card_powersetCard, ← h5]
  refine congrArg _ (filter_congr fun U hU => h2 U hU) |>.trans ?_
  congr!

/-- **Theorem 9c** (`thm:9c:exact`), the product of its proof. The probability that a tree of order
`k` which is isolated after `N₁` steps is still an isolated tree after `N₂` steps. The paper prints
the denominators `binom(n, 2) - j`: when the `j`-th edge is chosen, `binom(n, 2) - (j - 1)` pairs
are left. For `N₁ > binom(n - k, 2) + k - 1` some edge joins the tree to another point, so that it
is not isolated after `N₁` steps. -/
theorem theorem9c_exact (hk : 1 ≤ k) {n N₁ N₂ : ℕ} (hN : k - 1 ≤ N₁) (h₁₂ : N₁ ≤ N₂)
    (h₁ : N₁ ≤ (n - k).choose 2 + (k - 1)) (h₂ : N₂ ≤ n.choose 2)
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (hS : S ∈ trees k n) :
    probOrder n (fun σ => IsIsolated S (σ.graph N₁) ∧ IsIsolated S (σ.graph N₂)) /
        probOrder n (fun σ => IsIsolated S (σ.graph N₁)) =
      ∏ j ∈ Icc (N₁ + 1) N₂, (((n - k).choose 2 : ℝ) - j + k) / ((n.choose 2 : ℝ) - j + 1) := by
  classical
  have hkn : k ≤ n := by
    rw [← hS.2]
    have := Set.ncard_le_card S.verts
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hE : S.edgeSet.ncard = k - 1 := ncard_edgeSet_of_mem_trees hS
  obtain ⟨hTc, hET, hETc⟩ := touching_tree hS
  have h₁' : N₁ ≤ n.choose 2 := h₁₂.trans h₂
  set s := N₂ - N₁ with hs
  set a := (n - k).choose 2 + (k - 1) - N₁ with ha
  -- when the tree is isolated after `N₁` steps, the probability that it is isolated after `N₂`
  have h1 : ∀ G ∈ graphs n N₁, IsIsolated S G →
      probNew s G (fun U => IsIsolated S (G ⊔ SimpleGraph.fromEdgeSet U)) =
        (a.choose s : ℝ) / (n.choose 2 - N₁).choose s := fun G hG hSG =>
    probNew_isIsolated hS hG hSG
  -- the joint probability
  have h2 : probOrder n (fun σ => IsIsolated S (σ.graph N₁) ∧ IsIsolated S (σ.graph N₂)) =
      (a.choose s : ℝ) / (n.choose 2 - N₁).choose s *
        probOrder n (fun σ => IsIsolated S (σ.graph N₁)) := by
    rw [probOrder_two_steps h₁₂ h₂ fun G G' => IsIsolated S G ∧ IsIsolated S G',
      process h₁' (IsIsolated S), prob_eq_mean, ← mean_const_mul]
    refine mean_congr fun G hG => ?_
    by_cases h3 : IsIsolated S G
    · simp only [h3, true_and, ite_true, mul_one]
      exact h1 G hG h3
    · simp [h3, probNew]
  -- the tree is isolated after `N₁` steps with a positive probability
  have h3 : probOrder n (fun σ => IsIsolated S (σ.graph N₁)) ≠ 0 := by
    rw [process h₁' (IsIsolated S), prob_isIsolated, hS.2, hE, isoProb, ite_eq_left hN]
    have h4 : 0 < ((n - k).choose 2).choose (N₁ - (k - 1)) := Nat.choose_pos (by omega)
    have h5 : 0 < (n.choose 2).choose N₁ := Nat.choose_pos h₁'
    positivity
  rw [h2, mul_div_cancel_right₀ _ h3]
  -- when more steps follow than there are pairs outside the tree, both sides are `0`
  rcases Nat.lt_or_ge a s with has | has
  · rw [Nat.choose_eq_zero_of_lt has, Nat.cast_zero, zero_div]
    symm
    refine prod_eq_zero (i := (n - k).choose 2 + k) (mem_Icc.2 ⟨by omega, by omega⟩) ?_
    push_cast
    ring
  -- the quotient of the binomial coefficients as a product
  have h4 : ∀ b : ℕ, s ≤ b → (b.choose s : ℝ) * s.factorial = ∏ i ∈ range s, ((b : ℝ) - i) :=
    fun b hb => by
      have h5 : b.choose s * s.factorial = ∏ i ∈ range s, (b - i) := by
        rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have h6 : ((b.choose s * s.factorial : ℕ) : ℝ) = ∏ i ∈ range s, ((b : ℝ) - i) := by
        rw [h5, Nat.cast_prod]
        refine prod_congr rfl fun i hi => Nat.cast_sub ?_
        have := mem_range.1 hi; omega
      rw [← h6, Nat.cast_mul]
  have hsf : (s.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_div_mul_right _ _ hsf, h4 a (by omega), h4 (n.choose 2 - N₁) (by omega),
    ← prod_div_distrib]
  symm
  refine prod_nbij' (fun j => j - (N₁ + 1)) (fun i => i + (N₁ + 1)) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro j hj; rw [mem_Icc] at hj; omega
  · intro i _; omega
  · intro j hj
    rw [mem_Icc] at hj
    have e1 : ((j - (N₁ + 1) : ℕ) : ℝ) = j - (N₁ + 1) := by
      rw [Nat.cast_sub hj.1]; push_cast; ring
    have e2 : (a : ℝ) = (n - k).choose 2 + (k - 1) - N₁ := by
      rw [ha, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
    have e3 : ((n.choose 2 - N₁ : ℕ) : ℝ) = n.choose 2 - N₁ := Nat.cast_sub h₁'
    rw [e1, e2, e3]
    congr 1 <;> ring

/-- **Theorem 9c** (`thm:9c:age`), the independence of the age. Let the tree `S` of order `k` arise
as an isolated tree at the step `a`. If it is still isolated after `N₁` steps, when its age is
`N₁ - a`, the probability that it remains isolated until the step `N₂` is the product of
`theorem9c_exact`, whatever `a` is. -/
theorem theorem9c_age (hk : 1 ≤ k) {n a N₁ N₂ : ℕ} (ha : a ≤ N₁) (h₁₂ : N₁ ≤ N₂)
    (h₂ : N₂ ≤ n.choose 2) {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hS : S ∈ trees k n) :
    probOrder n (fun σ => (IsIsolated S (σ.graph a) ∧ ∀ b < a, ¬ IsIsolated S (σ.graph b)) ∧
        IsIsolated S (σ.graph N₁) ∧ IsIsolated S (σ.graph N₂)) =
      (∏ j ∈ Icc (N₁ + 1) N₂, (((n - k).choose 2 : ℝ) - j + k) / ((n.choose 2 : ℝ) - j + 1)) *
        probOrder n (fun σ => (IsIsolated S (σ.graph a) ∧ ∀ b < a, ¬ IsIsolated S (σ.graph b)) ∧
          IsIsolated S (σ.graph N₁)) := by
  classical
  have hE : S.edgeSet.ncard = k - 1 := ncard_edgeSet_of_mem_trees hS
  set p : ℕ → ℝ := fun j => (((n - k).choose 2 : ℝ) - j + k) / ((n.choose 2 : ℝ) - j + 1) with hp
  -- a tree that is isolated at two steps is isolated between them
  have hmid : ∀ (σ : Order n) {b c d : ℕ}, b ≤ c → c ≤ d → IsIsolated S (σ.graph b) →
      IsIsolated S (σ.graph d) → IsIsolated S (σ.graph c) := by
    intro σ b c d hbc hcd hb hd e he
    exact ⟨fun h => (hd e he).1 (SimpleGraph.edgeSet_subset_edgeSet.2 (σ.graph_mono hcd) h),
      fun h => SimpleGraph.edgeSet_subset_edgeSet.2 (σ.graph_mono hbc) ((hb e he).2 h)⟩
  -- the probability that the tree is isolated after `b` and after `N` steps
  set J : ℕ → ℕ → ℝ := fun b N =>
    probOrder n fun σ => IsIsolated S (σ.graph b) ∧ IsIsolated S (σ.graph N) with hJ
  have hJ1 : ∀ b N, b ≤ N → N ≤ N₂ →
      J b N = (∏ j ∈ Icc (b + 1) N, p j) * probOrder n fun σ => IsIsolated S (σ.graph b) := by
    intro b N hbN hN
    by_cases h0 : probOrder n (fun σ => IsIsolated S (σ.graph b)) = 0
    · rw [h0, mul_zero]
      exact le_antisymm ((probOrder_mono fun σ h => h.1).trans h0.le) (probOrder_nonneg _)
    · have hkb : k - 1 ≤ b := by
        by_contra h3
        refine h0 ?_
        rw [process (by omega) (IsIsolated S), prob_isIsolated, hS.2, hE, isoProb,
          ite_eq_right h3]
      have hbk : b ≤ (n - k).choose 2 + (k - 1) := by
        by_contra h3
        refine h0 ?_
        rw [process (hbN.trans (hN.trans h₂)) (IsIsolated S), prob_isIsolated, hS.2, hE, isoProb,
          ite_eq_left hkb, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
      rw [← theorem9c_exact hk hkb hbN hbk (hN.trans h₂) hS, div_mul_cancel₀ _ h0]
  have hJ2 : ∀ b ≤ N₁, J b N₂ = (∏ j ∈ Icc (N₁ + 1) N₂, p j) * J b N₁ := by
    intro b hb
    rw [hJ1 b N₂ (hb.trans h₁₂) le_rfl, hJ1 b N₁ hb h₁₂, ← mul_assoc]
    congr 1
    rw [mul_comm, ← prod_union (disjoint_left.2 fun j h3 h4 => by
      rw [mem_Icc] at h3 h4; omega)]
    refine prod_congr (ext fun j => ?_) fun _ _ => rfl
    simp only [mem_union, mem_Icc]
    omega
  -- the tree arises at the step `a` if it is isolated then, and not one step before
  have hA : ∀ N, a ≤ N → probOrder n (fun σ =>
      (IsIsolated S (σ.graph a) ∧ ∀ b < a, ¬ IsIsolated S (σ.graph b)) ∧
        IsIsolated S (σ.graph N)) = J a N - if a = 0 then 0 else J (a - 1) N := by
    intro N hN
    split_ifs with h0
    · subst h0
      simp [hJ]
    rw [eq_sub_iff_add_eq]
    simp only [hJ, probOrder]
    rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint]
    · congr 3
      ext σ
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨⟨h3, -⟩, h4⟩ | ⟨h3, h4⟩)
        · exact ⟨h3, h4⟩
        · exact ⟨hmid σ (Nat.sub_le _ _) hN h3 h4, h4⟩
      · rintro ⟨h3, h4⟩
        by_cases h5 : IsIsolated S (σ.graph (a - 1))
        · exact Or.inr ⟨h5, h4⟩
        · exact Or.inl ⟨⟨h3, fun b hb h6 => h5 (hmid σ (by omega) (Nat.sub_le _ _) h6 h3)⟩, h4⟩
    · refine disjoint_left.2 fun σ h3 h4 => ?_
      simp only [mem_filter, mem_univ, true_and] at h3 h4
      exact h3.1.2 (a - 1) (by omega) h4.1
  have h3 : probOrder n (fun σ => (IsIsolated S (σ.graph a) ∧ ∀ b < a, ¬ IsIsolated S (σ.graph b)) ∧
        IsIsolated S (σ.graph N₁) ∧ IsIsolated S (σ.graph N₂)) =
      probOrder n fun σ => (IsIsolated S (σ.graph a) ∧ ∀ b < a, ¬ IsIsolated S (σ.graph b)) ∧
        IsIsolated S (σ.graph N₂) :=
    le_antisymm (probOrder_mono fun σ h => ⟨h.1, h.2.2⟩)
      (probOrder_mono fun σ h => ⟨h.1, hmid σ ha h₁₂ h.1.1 h.2, h.2⟩)
  rw [h3, hA N₂ (ha.trans h₁₂), hA N₁ ha, hJ2 a ha]
  split_ifs with h0
  · simp
  · rw [hJ2 (a - 1) (by omega), mul_sub]

/-- **Theorem 9c** (`thm:9c`). If `N₁(n) ~ cn` with `c > 0` and `N₂(n) ~ (c + t) n` with `t > 0`,
the probability that an isolated tree of order `k` which is present in `Γ_{n,N₁(n)}` still remains
an isolated tree in `Γ_{n,N₂(n)}` tends to `e^{-2kt}`. Thus the life-time of the tree, divided by
`n`, has in the limit the exponential distribution with mean value `1/2k`. The limit does not depend
on `c`; the paper assumes `c > 1/2`. The life-time is independent of the age of the tree
(`theorem9c_age`), and of the rest of the graph (`probNew_isIsolated`). -/
theorem theorem9c (hk : 1 ≤ k) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 (c + t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S ∈ trees k n,
      |probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n)) ∧ IsIsolated S (σ.graph (N₂ n))) /
        probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n))) - Real.exp (-2 * k * t)| < ε := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hadm₂ := admissible_of_tendsto_div h₂
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- the number `D` of the pairs that may not be chosen, and its order of magnitude
  let M : ℕ → ℝ := fun n => (n.choose 2 : ℝ)
  let D : ℕ → ℝ := fun n => k * n - k * (k + 1) / 2 - k + 1
  have hD : Tendsto (fun n => D n / n) atTop (𝓝 k) := by
    have h := (hinv.const_mul (-(k * (k + 1) / 2) - k + 1 : ℝ)).const_add (k : ℝ)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [D]
    field_simp
    ring
  have hM : Tendsto (fun n => M n / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h := (hinv.const_sub 1).const_mul (1 / 2 : ℝ)
    rw [sub_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [M]
    rw [Nat.cast_choose_two]
    field_simp
  have hMN : Tendsto (fun n => (M n - N₂ n) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h := hM.sub (h₂.mul hinv)
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hs : Tendsto (fun n => ((N₂ n : ℝ) - N₁ n) / n) atTop (𝓝 t) := by
    have h := h₂.sub h₁
    rw [add_sub_cancel_left] at h
    exact h.congr fun n => by ring
  -- the exponents of the two bounds of the product
  have hup : Tendsto (fun n => ((N₂ n : ℝ) - N₁ n) * (D n / M n)) atTop (𝓝 (2 * k * t)) := by
    have h := (hs.mul hD).div hM (by norm_num)
    rw [show t * k / (1 / 2) = 2 * k * t by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Pi.div_apply]
    field_simp
  have hlow : Tendsto (fun n => ((N₂ n : ℝ) - N₁ n) * (D n / (M n - N₂ n))) atTop
      (𝓝 (2 * k * t)) := by
    have h := (hs.mul hD).div hMN (by norm_num)
    rw [show t * k / (1 / 2) = 2 * k * t by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Pi.div_apply]
    field_simp
  have hu : Tendsto (fun n => D n / (M n - N₂ n)) atTop (𝓝 0) := by
    have h := (hD.div hMN (by norm_num)).mul hinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Pi.div_apply]
    field_simp
  -- the factors of the product
  have hfac : ∀ᶠ n in atTop, 0 ≤ D n ∧ D n / (M n - N₂ n) < 1 / 2 ∧ 0 < M n - N₂ n ∧
      ((#(Icc (N₁ n + 1) (N₂ n)) : ℕ) : ℝ) = N₂ n - N₁ n ∧ ∀ j ∈ Icc (N₁ n + 1) (N₂ n),
        (((n - k).choose 2 : ℝ) - j + k) / ((n.choose 2 : ℝ) - j + 1) =
          1 - D n / (M n - j + 1) ∧ M n - N₂ n ≤ M n - j + 1 ∧ M n - j + 1 ≤ M n := by
    filter_upwards [hu.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      hMN.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (2 * k + 1),
      hs.eventually_const_lt ht] with n hn1 hn2 hn3 hn4
    have hkn : k ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn3' : 2 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hn3
    have hMN0 : 0 < M n - N₂ n := by
      by_contra h
      have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity : 0 ≤ (n : ℝ) ^ 2)
      linarith
    have h12 : N₁ n ≤ N₂ n := by
      rw [lt_div_iff₀ hn0, zero_mul, sub_pos] at hn4
      exact_mod_cast hn4.le
    refine ⟨by simp only [D]; nlinarith, hn1, hMN0, ?_, fun j hj => ?_⟩
    · rw [Nat.card_Icc, Nat.add_sub_add_right, Nat.cast_sub h12]
    rw [mem_Icc] at hj
    have hj1 : (N₁ n : ℝ) + 1 ≤ j := by exact_mod_cast hj.1
    have hj2 : (j : ℝ) ≤ N₂ n := by exact_mod_cast hj.2
    have hN0 : (0 : ℝ) ≤ N₁ n := Nat.cast_nonneg _
    refine ⟨?_, by linarith, by linarith⟩
    have h7 : M n - j + 1 ≠ 0 := by linarith
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h7]
    simp only [M, D]
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hkn]
    ring
  -- the limit of the product
  have hP : Tendsto (fun n => ∏ j ∈ Icc (N₁ n + 1) (N₂ n),
      (((n - k).choose 2 : ℝ) - j + k) / ((n.choose 2 : ℝ) - j + 1)) atTop
      (𝓝 (Real.exp (-2 * k * t))) := by
    have h5 : Tendsto (fun n => Real.exp (-(((N₂ n : ℝ) - N₁ n) * (D n / M n)))) atTop
        (𝓝 (Real.exp (-2 * k * t))) := by
      rw [show -2 * (k : ℝ) * t = -(2 * k * t) by ring]
      exact (Real.continuous_exp.tendsto _).comp hup.neg
    have h6 : Tendsto (fun n => Real.exp (-(((N₂ n : ℝ) - N₁ n) * (D n / (M n - N₂ n)) /
        (1 - D n / (M n - N₂ n))))) atTop (𝓝 (Real.exp (-2 * k * t))) := by
      have h := hlow.div (hu.const_sub 1) (by norm_num)
      rw [sub_zero, div_one] at h
      rw [show -2 * (k : ℝ) * t = -(2 * k * t) by ring]
      exact (Real.continuous_exp.tendsto _).comp h.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h6 h5 ?_ ?_
    · filter_upwards [hfac] with n ⟨hD0, hu1, hMN0, hcard, hj⟩
      set u := D n / (M n - N₂ n)
      have hu0 : 0 < 1 - u := by linarith
      have h7 : Real.exp (-(u / (1 - u))) ≤ 1 - u := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hu0]
        have h8 := Real.add_one_le_exp (u / (1 - u))
        have h9 : u / (1 - u) + 1 = (1 - u)⁻¹ := by field_simp; ring
        linarith
      rw [mul_div_assoc, ← hcard, ← mul_neg, Real.exp_natCast_mul, ← prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j hj' => ?_
      obtain ⟨h9, h10, -⟩ := hj j hj'
      rw [h9]
      have := div_le_div_of_nonneg_left hD0 hMN0 h10
      linarith
    · filter_upwards [hfac] with n ⟨hD0, hu1, hMN0, hcard, hj⟩
      rw [← hcard, ← mul_neg, Real.exp_natCast_mul, ← prod_const]
      refine Finset.prod_le_prod₀ (fun j hj' => ?_) fun j hj' => ?_ <;>
      obtain ⟨h9, h10, h11⟩ := hj j hj' <;> rw [h9]
      · have := div_le_div_of_nonneg_left hD0 hMN0 h10
        linarith
      · have h12 := div_le_div_of_nonneg_left hD0 (hMN0.trans_le h10) h11
        have h13 := Real.add_one_le_exp (-(D n / M n))
        linarith
  have hk1 : ∀ᶠ n in atTop, k - 1 ≤ N₁ n := by
    filter_upwards [(Section9.tendsto_atTop_of_tendsto hc h₁).eventually_ge_atTop (k : ℝ)] with n hn
    have : k ≤ N₁ n := by exact_mod_cast hn
    omega
  filter_upwards [Metric.tendsto_nhds.1 hP ε hε, hfac, hk1, hs.eventually_const_lt ht,
    eventually_ge_atTop (k + 1), (hMN.eventually_const_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * k)]
    with n h7 h8 h9 h10 h11 h12 h13 S hS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h14 : N₁ n ≤ N₂ n := by
    rw [lt_div_iff₀ hn0, zero_mul, sub_pos] at h10
    exact_mod_cast h10.le
  have h15 : N₂ n ≤ (n - k).choose 2 := by
    rw [lt_div_iff₀ (by positivity)] at h12
    simp only [M] at h12
    have : (N₂ n : ℝ) ≤ ((n - k).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub (by omega)]
      rw [Nat.cast_choose_two] at h12
      nlinarith
    exact_mod_cast this
  rw [theorem9c_exact hk h9 h14 ((h14.trans h15).trans (Nat.le_add_right _ _))
    (h15.trans (Nat.choose_le_choose 2 (Nat.sub_le _ _))) hS]
  exact h7

end Erdos1960
