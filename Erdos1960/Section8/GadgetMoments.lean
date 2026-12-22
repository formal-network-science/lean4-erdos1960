module

public import Erdos1960.Section7.Critical
public import Erdos1960.Section8.GadgetCount
public import Mathlib.Data.Nat.Factorial.Cast

/-! # Section 8: isolated trees with an edge between two branching points

The mean value and the variance of the number of the isolated trees that belong to a class of trees,
from those of the isolated trees of given orders; and the isolated trees which consist of an edge
and of four branches with about `b` points: near `N = n/2` there are at least `c n / b²` of them,
except with a probability of the order of `b² / n`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The number of the isolated subgraphs of `G` that belong to a class of graphs. -/
noncomputable def isolatedCount (P : ∀ {V : Type}, SimpleGraph V → Prop) (G : SimpleGraph (Fin n)) :
    ℕ :=
  {S : (⊤ : SimpleGraph (Fin n)).Subgraph | P S.coe ∧ IsIsolated S G}.ncard

/-- The proportion of the trees of a class among the trees on `k` labelled points. -/
noncomputable def treeProportion (P : ∀ {V : Type}, SimpleGraph V → Prop) (k : ℕ) : ℝ :=
  {H : SimpleGraph (Fin k) | P H}.ncard / (k : ℝ) ^ (k - 2)

theorem treeProportion_nonneg (P : ∀ {V : Type}, SimpleGraph V → Prop) (k : ℕ) :
    0 ≤ treeProportion P k := by unfold treeProportion; positivity

section Moments

variable (P : ∀ {V : Type}, SimpleGraph V → Prop)
  (hP : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H)
  (hT : ∀ {V : Type} {G : SimpleGraph V}, P G → G.IsTree)

include hP hT

/-- The factorial moments of the number of the isolated trees that belong to a class. -/
theorem mean_descFactorial_isolatedCount (r : ℕ) :
    mean n N (fun G => ((isolatedCount P G).descFactorial r : ℝ)) =
      ∑ κ ∈ Fintype.piFinset fun _ : Fin r => Icc 1 n,
        (∏ i, treeProportion P (κ i)) * tupleMean n N κ := by
  classical
  have h := mean_descFactorial_isolated (n := n) (N := N)
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph | P S.coe} (fun S hS => (hT hS).connected) r
  simp only [Set.mem_ofPred_eq] at h
  refine h.trans ?_
  have hmaps : ∀ S ∈ disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph | P S.coe},
      (fun i => (S i).verts.ncard) ∈ Fintype.piFinset fun _ : Fin r => Icc 1 n := by
    intro S hS
    refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 ⟨?_, ?_⟩
    · obtain ⟨⟨v, hv⟩⟩ := (hT ((mem_disjointTuples.1 hS).1 i)).connected.nonempty
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hv⟩
    · exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun κ hκ => ?_
  have hκ1 : ∀ i, 1 ≤ κ i := fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)).1
  have h1 : ∀ S ∈ {S ∈ disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph | P S.coe} |
      (fun i => (S i).verts.ncard) = κ},
      isoProb n N (∑ i, (S i).verts.ncard) (∑ i, (S i).edgeSet.ncard) =
        isoProb n N (∑ i, κ i) (∑ i, (κ i - 1)) := by
    intro S hS
    obtain ⟨hS, hSκ⟩ := mem_filter.1 hS
    have h2 : ∀ i, (S i).verts.ncard = κ i := fun i => congrFun hSκ i
    have h3 : ∀ i, (S i).edgeSet.ncard = κ i - 1 := fun i => by
      have h4 := (SimpleGraph.isTree_iff_connected_and_card.1
        (hT ((mem_disjointTuples.1 hS).1 i))).2
      rw [Nat.card_coe_set_eq, ncard_edgeSet_coe, Nat.card_coe_set_eq, h2 i] at h4
      omega
    rw [sum_congr rfl fun i _ => h2 i, sum_congr rfl fun i _ => h3 i]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have h2 := ncard_disjoint_tuples (n := n) (fun _ => P) (fun _ => hP) κ (univ : Finset (Fin n))
  have h3 : #{S ∈ disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph | P S.coe} |
      (fun i => (S i).verts.ncard) = κ} =
      {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph |
        (∀ i, (S i).verts ⊆ (univ : Finset (Fin n)) ∧ (S i).verts.ncard = κ i ∧ P (S i).coe) ∧
          Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext S
    simp only [mem_filter, mem_disjointTuples, Set.mem_toFinset, Set.mem_ofPred_eq, coe_univ,
      Set.subset_univ, true_and, funext_iff, forall_and]
    tauto
  rw [← h3, card_univ, Fintype.card_fin] at h2
  have h4 : (∏ i, ((κ i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have h5 : (∏ i, (κ i : ℝ) ^ (κ i - 2)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by
    have : (0 : ℝ) < κ i := by exact_mod_cast hκ1 i
    positivity
  have h6 := congrArg (Nat.cast (R := ℝ)) h2
  push_cast at h6
  rw [tupleMean, ← mul_assoc]
  congr 1
  simp only [treeProportion, prod_div_distrib]
  field_simp
  rw [h6, mul_comm]

/-- The mean number of the isolated trees that belong to a class. -/
theorem mean_isolatedCount :
    mean n N (fun G => (isolatedCount P G : ℝ)) =
      ∑ k ∈ Icc 1 n, treeProportion P k * mean n N fun G => (treeCount k G : ℝ) := by
  have h := mean_descFactorial_isolatedCount (n := n) (N := N) P hP hT 1
  simp only [Nat.descFactorial_one] at h
  rw [h]
  have h1 := (prod_univ_sum (fun _ : Fin 1 => Icc 1 n) fun _ k => treeProportion P k *
    mean n N fun G => (treeCount k G : ℝ)).symm
  simp only [univ_unique, prod_singleton] at h1 ⊢
  refine Eq.trans (sum_congr rfl fun κ hκ => ?_) h1
  have hκ1 := (mem_Icc.1 (Fintype.mem_piFinset.1 hκ 0)).1
  rw [Fin.default_eq_zero, mean_treeCount_eq_tupleMean hκ1]
  congr 2
  funext i
  rw [Subsingleton.elim i 0]

/-- The variance of the number of the isolated trees that belong to a class of trees with at most
`m` points, `m² ≤ n`, from the mean numbers of the pairs of isolated trees. -/
theorem variance_isolatedCount_le (h : N ≤ n.choose 2) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → (j : ℝ) * k ≤ n →
      |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
          C * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ)))) {m : ℕ} (hm : (m : ℝ) ^ 2 ≤ n)
    (hPm : ∀ k, treeProportion P k ≠ 0 → k ≤ m) :
    variance n N (fun G => (isolatedCount P G : ℝ)) ≤
      mean n N (fun G => (isolatedCount P G : ℝ)) +
        C * ((m : ℝ) ^ 2 / n) * mean n N (fun G => (isolatedCount P G : ℝ)) ^ 2 := by
  classical
  have h2 := mean_descFactorial_isolatedCount (n := n) (N := N) P hP hT 2
  have h3 : mean n N (fun G => ((isolatedCount P G).descFactorial 2 : ℝ)) =
      mean n N (fun G => (isolatedCount P G : ℝ) ^ 2) -
        mean n N (fun G => (isolatedCount P G : ℝ)) := by
    rw [← mean_sub]
    refine mean_congr fun G _ => ?_
    rw [Nat.cast_descFactorial_two]; ring
  rw [h3] at h2
  set μ := mean n N (fun G => (isolatedCount P G : ℝ)) with hμ
  let f : ℕ → ℝ := fun k => treeProportion P k * mean n N fun G => (treeCount k G : ℝ)
  have hf0 : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg (treeProportion_nonneg P k) (mean_nonneg fun _ _ => Nat.cast_nonneg _)
  have h1 : μ ^ 2 = ∑ κ ∈ Fintype.piFinset fun _ : Fin 2 => Icc 1 n, ∏ i, f (κ i) := by
    rw [← prod_univ_sum (fun _ : Fin 2 => Icc 1 n) fun _ k => f k]
    simp only [prod_const, card_univ, Fintype.card_fin]
    rw [hμ, mean_isolatedCount P hP hT]
  have h4 : variance n N (fun G => (isolatedCount P G : ℝ)) = μ +
      ∑ κ ∈ Fintype.piFinset fun _ : Fin 2 => Icc 1 n,
        ((∏ i, treeProportion P (κ i)) * tupleMean n N κ - ∏ i, f (κ i)) := by
    rw [variance_eq h, sum_sub_distrib, ← h2, ← h1]
    ring
  rw [h4, h1, mul_sum]
  refine add_le_add_right (sum_le_sum fun κ hκ => ?_) _
  have hκ1 : ∀ i, 1 ≤ κ i := fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)).1
  have h5 : tupleMean n N κ = pairMean n N (κ 0) (κ 1) := by
    rw [pairMean_eq_tupleMean (hκ1 0) (hκ1 1) h]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [h5, Fin.prod_univ_two, Fin.prod_univ_two]
  have ha0 := treeProportion_nonneg P (κ 0)
  have ha1 := treeProportion_nonneg P (κ 1)
  by_cases h0 : treeProportion P (κ 0) = 0 ∨ treeProportion P (κ 1) = 0
  · rcases h0 with h0 | h0 <;> simp [f, h0]
  · push Not at h0
    have hk0 : (κ 0 : ℝ) ≤ m := by exact_mod_cast hPm _ h0.1
    have hk1 : (κ 1 : ℝ) ≤ m := by exact_mod_cast hPm _ h0.2
    have hk : (κ 0 : ℝ) * κ 1 ≤ (m : ℝ) ^ 2 := by rw [sq]; gcongr
    have h6 := (abs_le.1 (hC (κ 0) (κ 1) (hκ1 0) (hκ1 1) (hk.trans hm))).2
    have hm0 : 0 ≤ mean n N (fun G => (treeCount (κ 0) G : ℝ)) :=
      mean_nonneg fun _ _ => Nat.cast_nonneg _
    have hm1 : 0 ≤ mean n N (fun G => (treeCount (κ 1) G : ℝ)) :=
      mean_nonneg fun _ _ => Nat.cast_nonneg _
    calc _ = treeProportion P (κ 0) * treeProportion P (κ 1) * (pairMean n N (κ 0) (κ 1) -
          mean n N (fun G => (treeCount (κ 0) G : ℝ)) *
            mean n N (fun G => (treeCount (κ 1) G : ℝ))) := by simp only [f]; ring
      _ ≤ treeProportion P (κ 0) * treeProportion P (κ 1) * (C * ((m : ℝ) ^ 2 / n) *
          (mean n N (fun G => (treeCount (κ 0) G : ℝ)) *
            mean n N (fun G => (treeCount (κ 1) G : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (h6.trans ?_) (by positivity)
          gcongr
      _ = _ := by simp only [f]; ring

end Moments

/-! ### The trees with an edge between two branching points -/

private theorem prod_branches (z : ℝ) :
    ∏ i : Fin 6, (if i = 4 ∨ i = 5 then (1 : ℝ) else z) = z ^ 4 := by
  rw [Fin.prod_univ_six]
  simp
  ring

/-- The mean number of the isolated trees with an edge between two branching points is at least of
the order of `n / b²`, for `N = n/2 + O(n^{2/3})` and `b = O(√n)`. -/
theorem le_mean_gadgetCount {K : ℝ} (hK : 0 ≤ K) : ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n N b : ℕ,
    n₀ ≤ n → 1 ≤ b → |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) → (7 * b : ℝ) ^ 2 ≤ n →
      A * (n / (b : ℝ) ^ 2) ≤ mean n N fun G => (isolatedCount (IsGadget b) G : ℝ) := by
  classical
  obtain ⟨A, hA, n₀, hmean⟩ := le_mean_treeCount_critical hK (D := 1) zero_le_one
  refine ⟨A * Real.exp (-6) / (6 ^ 6 * 4 ^ 4 * 2 ^ 6), by positivity, max n₀ 1,
    fun n N b hn hb hN hbn => ?_⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- the orders of these trees
  have hbn' : (7 * b : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (7 * b : ℝ) ≤ √n := Real.le_sqrt_of_sq_le hbn
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h7n : 7 * b ≤ n := by
    have : (7 * b : ℝ) ≤ n := by
      refine hbn'.trans ?_
      calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one _
    exact_mod_cast this
  have horder : ∀ κ ∈ gadgetOrders b, (∀ i, 1 ≤ κ i ∧ κ i ≤ 2 * b) ∧ 1 ≤ ∑ i, κ i ∧
      ∑ i, κ i ≤ 7 * b := by
    intro κ hκ
    obtain ⟨h1, h4, h5⟩ := mem_gadgetOrders.1 hκ
    have h0 : ∀ i, 1 ≤ κ i ∧ κ i ≤ 2 * b := by
      intro i
      by_cases hi : i = 4 ∨ i = 5
      · rcases hi with rfl | rfl <;> omega
      · push Not at hi
        have := h1 i hi.1 hi.2
        omega
    refine ⟨h0, ?_, ?_⟩
    · exact (h0 0).1.trans (single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (mem_univ 0))
    · rw [Fin.sum_univ_six]
      have a0 := h1 0 (by decide) (by decide)
      have a1 := h1 1 (by decide) (by decide)
      have a2 := h1 2 (by decide) (by decide)
      have a3 := h1 3 (by decide) (by decide)
      omega
  let t : (Fin 6 → ℕ) → ℝ := fun κ => ∏ i, (κ i : ℝ) * ((κ i : ℝ) ^ (κ i - 2) / (κ i).factorial)
  let w : ℕ → ℝ := fun k => A * (n / (k : ℝ) ^ (5 / 2 : ℝ)) / (k : ℝ) ^ (k - 2)
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have h1 : ∑ κ ∈ gadgetOrders b, ((∑ i, κ i).factorial : ℝ) * t κ * w (∑ i, κ i) / 6 ^ 6 ≤
      mean n N fun G => (isolatedCount (IsGadget b) G : ℝ) := by
    rw [mean_isolatedCount (IsGadget b) IsGadget.iso fun h => h.1,
      ← sum_fiberwise_of_maps_to (t := Icc 1 n) (g := fun κ : Fin 6 → ℕ => ∑ i, κ i)
        fun κ hκ => mem_Icc.2 ⟨(horder κ hκ).2.1, (horder κ hκ).2.2.trans h7n⟩]
    refine sum_le_sum fun k hk => ?_
    have hk1 := (mem_Icc.1 hk).1
    have h2 := sum_gadgetOrders_le b hb k
    calc ∑ κ ∈ gadgetOrders b with ∑ i, κ i = k,
          ((∑ i, κ i).factorial : ℝ) * t κ * w (∑ i, κ i) / 6 ^ 6
        = (∑ κ ∈ gadgetOrders b with ∑ i, κ i = k, (k.factorial : ℝ) * t κ) * (w k / 6 ^ 6) := by
          rw [sum_mul]
          refine sum_congr rfl fun κ hκ => ?_
          rw [(mem_filter.1 hκ).2]; ring
      _ ≤ (6 ^ 6 * {H : SimpleGraph (Fin k) | IsGadget b H}.ncard) * (w k / 6 ^ 6) := by
          gcongr
      _ = treeProportion (IsGadget b) k * (A * (n / (k : ℝ) ^ (5 / 2 : ℝ))) := by
          simp only [treeProportion, w]; ring
      _ ≤ _ := by
          by_cases h0 : {H : SimpleGraph (Fin k) | IsGadget b H}.ncard = 0
          · simp [treeProportion, h0]
          · obtain ⟨H, hH⟩ := (Set.ncard_pos (Set.toFinite _)).1 (Nat.pos_of_ne_zero h0)
            have h3 := hH.card_le.2
            rw [Fintype.card_fin] at h3
            have h4 : k ≤ 7 * b := by omega
            have h5 : (k : ℝ) ≤ 1 * (n : ℝ) ^ (2 / 3 : ℝ) := by
              rw [one_mul]
              refine le_trans ?_ hbn'
              exact_mod_cast h4
            exact mul_le_mul_of_nonneg_left (hmean n N k ((le_max_left _ _).trans hn) hk1 hN h5)
              (treeProportion_nonneg _ k)
  refine le_trans ?_ h1
  -- the terms of the sum
  have hterm : ∀ κ ∈ gadgetOrders b, A * n * Real.exp (-6) / (2 * b : ℝ) ^ 6 ≤
      ((∑ i, κ i).factorial : ℝ) * t κ * w (∑ i, κ i) := by
    intro κ hκ
    obtain ⟨h0, h2, -⟩ := horder κ hκ
    obtain ⟨-, h4, h5⟩ := mem_gadgetOrders.1 hκ
    set k := ∑ i, κ i with hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast h2
    have hfac : Real.exp (-(k : ℝ)) * ((k : ℝ) ^ (5 / 2 : ℝ) * (k : ℝ) ^ (k - 2)) ≤
        k.factorial := by
      have h3 := treeWeight_le h2
      rw [treeWeight, div_le_div_iff₀ (by positivity) (by positivity)] at h3
      calc _ = (k : ℝ) ^ (k - 2) * Real.exp (-(k : ℝ)) * (k : ℝ) ^ (5 / 2 : ℝ) := by ring
        _ ≤ _ := h3
        _ = _ := one_mul _
    have hpart : ∀ i, Real.exp (κ i) * (Real.exp (-1) / if i = 4 ∨ i = 5 then (1 : ℝ) else
        (2 * b : ℝ) ^ (3 / 2 : ℝ)) ≤ (κ i : ℝ) * ((κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) := by
      intro i
      have hi0 : (0 : ℝ) < κ i := by exact_mod_cast (h0 i).1
      have h3 := le_treeWeight (h0 i).1
      have h6 : (κ i : ℝ) ^ (5 / 2 : ℝ) = κ i * (κ i : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hi0, Real.rpow_one]
      have h7 : (κ i : ℝ) * ((κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) =
          Real.exp (κ i) * (κ i * treeWeight (κ i)) := by
        rw [treeWeight, Real.exp_neg]; field_simp
      rw [h7]
      gcongr
      calc _ ≤ Real.exp (-1) / (κ i : ℝ) ^ (3 / 2 : ℝ) := by
            gcongr
            split_ifs with hi
            · rcases hi with rfl | rfl
              · rw [h4]; simp
              · rw [h5]; simp
            · gcongr
              exact_mod_cast (h0 i).2
        _ = κ i * (Real.exp (-1) / (κ i : ℝ) ^ (5 / 2 : ℝ)) := by rw [h6]; field_simp
        _ ≤ _ := by gcongr
    have ht : Real.exp k * (Real.exp (-6) / (2 * b : ℝ) ^ 6) ≤ t κ := by
      refine le_trans (le_of_eq ?_) (prod_le_prod₀ (fun i _ => ?_) fun i _ => hpart i)
      · rw [prod_mul_distrib, ← Real.exp_sum, hk, prod_div_distrib, prod_const, card_univ,
          Fintype.card_fin, ← Real.exp_natCast_mul]
        push_cast
        congr 2
        · norm_num
        · have h8 : ((2 * b : ℝ) ^ (3 / 2 : ℝ)) ^ 4 = (2 * b : ℝ) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
            norm_num
          rw [← h8, prod_branches]
      · split_ifs <;> positivity
    calc A * n * Real.exp (-6) / (2 * b : ℝ) ^ 6
        = Real.exp (-(k : ℝ)) * ((k : ℝ) ^ (5 / 2 : ℝ) * (k : ℝ) ^ (k - 2)) *
            (Real.exp k * (Real.exp (-6) / (2 * b : ℝ) ^ 6)) * w k := by
          have h9 : Real.exp (-(k : ℝ)) * Real.exp k = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          simp only [w]
          field_simp
          rw [h9]
      _ ≤ (k.factorial : ℝ) * t κ * w k := by
          have := hw0 k
          gcongr
  calc A * Real.exp (-6) / (6 ^ 6 * 4 ^ 4 * 2 ^ 6) * (n / (b : ℝ) ^ 2)
      = ((b : ℝ) / 4) ^ 4 * (A * n * Real.exp (-6) / (2 * b : ℝ) ^ 6 / 6 ^ 6) := by
        field_simp
    _ ≤ #(gadgetOrders b) * (A * n * Real.exp (-6) / (2 * b : ℝ) ^ 6 / 6 ^ 6) := by
        gcongr
        exact le_card_gadgetOrders b
    _ = ∑ _κ ∈ gadgetOrders b, A * n * Real.exp (-6) / (2 * b : ℝ) ^ 6 / 6 ^ 6 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine sum_le_sum fun κ hκ => ?_
        gcongr
        exact hterm κ hκ

/-- **Isolated trees with an edge between two branching points.** For `N = n/2 + O(n^{2/3})` and
`b = O(√n)` there are at least `A n / b²` of them, except with a probability `O(b² / n)`. -/
theorem prob_gadgetCount_lt_le {K : ℝ} (hK : 0 ≤ K) : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ n₀ : ℕ,
    ∀ n N b : ℕ, n₀ ≤ n → 1 ≤ b → |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) →
      (7 * b : ℝ) ^ 2 ≤ n →
        prob n N (fun G => (isolatedCount (IsGadget b) G : ℝ) < A * (n / (b : ℝ) ^ 2)) ≤
          C * ((b : ℝ) ^ 2 / n) := by
  obtain ⟨A, hA, n₀, hmean⟩ := le_mean_gadgetCount hK
  obtain ⟨n₁, hwin⟩ := eventually_window K (η := 1 / 18) (by norm_num)
  obtain ⟨C, hC, hpair⟩ := abs_pairMean_sub_le (a := 1 / 4) (by norm_num) 1
  refine ⟨A / 2, 4 / A + 196 * C, by positivity, by positivity, max n₀ (max n₁ 1),
    fun n N b hn hb hN hbn => ?_⟩
  obtain ⟨hn0, hn1, hn2⟩ : n₀ ≤ n ∧ n₁ ≤ n ∧ 1 ≤ n := by
    simpa only [max_le_iff] using hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨-, hc1, hc2, hNM, -⟩ := hwin n N hn1 hN
  have hc := abs_le.1 (hc1.trans hc2)
  have h1 : 1 / 4 * (n : ℝ) ≤ N := by
    have : 1 / 4 ≤ (N : ℝ) / n := by linarith [hc.1]
    rwa [le_div_iff₀ hn'] at this
  have h2 : (N : ℝ) ≤ 1 * n := by
    have : (N : ℝ) / n ≤ 1 := by linarith [hc.2]
    rwa [div_le_iff₀ hn'] at this
  have hμ := hmean n N b hn0 hb hN hbn
  set μ := mean n N fun G => (isolatedCount (IsGadget b) G : ℝ) with hμ'
  have hAb : 0 < A * (n / (b : ℝ) ^ 2) := by positivity
  have hμ0 : 0 < μ := hAb.trans_le hμ
  have hvar := variance_isolatedCount_le (IsGadget b) IsGadget.iso (fun h => h.1) (n := n) (N := N)
    hNM hC.le (fun j k hj hk hjk => hpair n N j k hj hk hNM h1 h2 hjk) (m := 7 * b)
    (by exact_mod_cast hbn) (fun k hk => by
      have h0 : {H : SimpleGraph (Fin k) | IsGadget b H}.ncard ≠ 0 := fun h0 => hk (by
        simp [treeProportion, h0])
      obtain ⟨H, hH⟩ := (Set.ncard_pos (Set.toFinite _)).1 (Nat.pos_of_ne_zero h0)
      have := hH.card_le.2
      rw [Fintype.card_fin] at this
      omega)
  rw [← hμ'] at hvar
  calc prob n N (fun G => (isolatedCount (IsGadget b) G : ℝ) < A / 2 * (n / (b : ℝ) ^ 2))
      ≤ prob n N (fun G => μ / 2 ≤ |(isolatedCount (IsGadget b) G : ℝ) - μ|) :=
        prob_mono fun G _ hG => by
          rw [abs_sub_comm]
          exact (by linarith : μ / 2 ≤ _).trans (le_abs_self _)
    _ ≤ variance n N (fun G => (isolatedCount (IsGadget b) G : ℝ)) / (μ / 2) ^ 2 :=
        prob_abs_sub_mean_le _ (by positivity)
    _ ≤ (μ + C * (((7 * b : ℕ) : ℝ) ^ 2 / n) * μ ^ 2) / (μ / 2) ^ 2 := by gcongr
    _ = 4 / μ + 196 * C * ((b : ℝ) ^ 2 / n) := by push_cast; field_simp; ring
    _ ≤ 4 / (A * (n / (b : ℝ) ^ 2)) + 196 * C * ((b : ℝ) ^ 2 / n) := by gcongr
    _ = _ := by field_simp

end Erdos1960
