module

public import Erdos1960.Model.Isolated
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 1: Theorem 1

The threshold function `n^{2 - k/l}` for the presence of a subgraph from a class of connected
balanced graphs with `k` points and `l` edges, and the estimates (1.1) to (1.5) of its proof. -/

@[expose] public section

namespace Erdos1960

namespace Section1
end Section1

open Section1

open Filter Topology Asymptotics Finset

variable {k l : ℕ}

/-- `B_{k,l}`: the number of graphs on `k` given labelled points that belong to the class. -/
noncomputable def labelledCount (B : Set (SimpleGraph (Fin k))) : ℕ :=
  {H : SimpleGraph (Fin k) | ∃ H' ∈ B, Nonempty (H ≃g H')}.ncard

/-- `∑ ε(S)`: the number of subgraphs of `G` that are isomorphic to an element of the class. -/
noncomputable def copies (B : Set (SimpleGraph (Fin k))) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {S : G.Subgraph | ∃ H ∈ B, Nonempty (S.coe ≃g H)}.ncard

/-- The number of ordered pairs `(S₁, S₂)` of subgraphs of the complete graph on `n` points, each
isomorphic to an element of the class, that have no common edge. -/
noncomputable def disjointPairs (B : Set (SimpleGraph (Fin k))) (n : ℕ) : ℕ :=
  {S : (⊤ : SimpleGraph (Fin n)).Subgraph × (⊤ : SimpleGraph (Fin n)).Subgraph |
    (∃ H ∈ B, Nonempty (S.1.coe ≃g H)) ∧ (∃ H ∈ B, Nonempty (S.2.coe ≃g H)) ∧
      Disjoint S.1.edgeSet S.2.edgeSet}.ncard

/-- A graph contains an element of the class when the number of such subgraphs is positive. -/
theorem containsSome_iff_copies_pos (B : Set (SimpleGraph (Fin k))) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ContainsSome B n G ↔ 0 < copies B G := by
  rw [copies, Set.ncard_pos (Set.toFinite _)]
  constructor
  · rintro ⟨H, hH, h⟩
    obtain ⟨S, ⟨φ⟩⟩ := h.exists_iso_subgraph
    exact ⟨S, H, hH, ⟨φ.symm⟩⟩
  · rintro ⟨S, H, hH, ⟨φ⟩⟩
    exact ⟨H, hH, SimpleGraph.isContained_iff_exists_iso_subgraph.2 ⟨S, ⟨φ.symm⟩⟩⟩

/-! ### The subgraphs of the complete graph that belong to the class -/

/-- `𝓑^{(n)}_{k,l}`: the subgraphs of the complete graph on `n` points that are isomorphic to an
element of the class. -/
noncomputable def Section1.completeCopies (B : Set (SimpleGraph (Fin k))) (n : ℕ) :
    Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
  (Set.toFinite {S | ∃ H ∈ B, Nonempty (S.coe ≃g H)}).toFinset

/-- The edges of a subgraph of the complete graph, as a finite set of pairs. -/
noncomputable def Section1.edgesIn {n : ℕ} (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finset (Sym2 (Fin n)) :=
  (Set.toFinite S.edgeSet).toFinset

/-- The membership in `𝓑^{(n)}_{k,l}`. -/
theorem Section1.mem_completeCopies {B : Set (SimpleGraph (Fin k))} {n : ℕ}
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph} :
    S ∈ completeCopies B n ↔ ∃ H ∈ B, Nonempty (S.coe ≃g H) := by
  simp [completeCopies]

/-- The set of the edges of a subgraph of the complete graph. -/
@[simp] theorem Section1.coe_edgesIn {n : ℕ} (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    (edgesIn S : Set (Sym2 (Fin n))) = S.edgeSet := by
  simp [edgesIn]

/-- The edges of a subgraph of the complete graph are pairs of points. -/
theorem Section1.edgesIn_subset_pairs {n : ℕ} (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    edgesIn S ⊆ pairs n := fun e he => by
  rw [pairs, SimpleGraph.mem_edgeFinset]
  exact S.edgeSet_subset (by simpa [edgesIn] using he)

/-- The elements of `𝓑^{(n)}_{k,l}` have `k` points. -/
theorem Section1.verts_ncard_of_mem {B : Set (SimpleGraph (Fin k))} {n : ℕ}
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (hS : S ∈ completeCopies B n) :
    S.verts.ncard = k := by
  obtain ⟨H, -, ⟨φ⟩⟩ := mem_completeCopies.1 hS
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The elements of `𝓑^{(n)}_{k,l}` have `l` edges. -/
theorem Section1.card_edgesIn {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n : ℕ}
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (hS : S ∈ completeCopies B n) :
    #(edgesIn S) = l := by
  obtain ⟨H, hH, ⟨φ⟩⟩ := mem_completeCopies.1 hS
  rw [← Set.ncard_coe_finset, coe_edgesIn, ← ncard_edgeSet_coe, ← hB.edges H hH,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ.mapEdgeSet

/-- `B_{k,l} ≥ 1` for a class that is not empty. -/
theorem Section1.labelledCount_pos {B : Set (SimpleGraph (Fin k))} (hB : B.Nonempty) :
    0 < labelledCount B := by
  obtain ⟨H, hH⟩ := hB
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨H, H, hH, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The elements of `𝓑^{(n)}_{k,l}` with all their points in a given set of `b` points. -/
theorem Section1.ncard_completeCopies_within (B : Set (SimpleGraph (Fin k))) {n : ℕ}
    (A : Finset (Fin n)) :
    {S | S ∈ completeCopies B n ∧ S.verts ⊆ A}.ncard = (#A).choose k * labelledCount B := by
  have h := ncard_subgraphs_within (n := n) (fun {V} G => ∃ H ∈ B, Nonempty (G ≃g H))
    (fun φ ⟨H, hH, ⟨ψ⟩⟩ => ⟨H, hH, ⟨φ.symm.trans ψ⟩⟩) A k
  rw [labelledCount, ← h]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, verts_ncard_of_mem h.1, mem_completeCopies.1 h.1⟩,
    fun h => ⟨mem_completeCopies.2 h.2.2, h.1⟩⟩

/-- There are `binom(n, k) B_{k,l}` elements of `𝓑^{(n)}_{k,l}`: we select `k` points and form from
them a graph isomorphic with some element of the class. -/
theorem Section1.card_completeCopies (B : Set (SimpleGraph (Fin k))) (n : ℕ) :
    #(completeCopies B n) = n.choose k * labelledCount B := by
  have h := ncard_completeCopies_within B (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at h
  rw [← h, ← Set.ncard_coe_finset]
  congr 1
  ext S
  simp

open Classical in
/-- `∑ ε(S)`: the number of subgraphs of `G` from the class is the number of the elements of
`𝓑^{(n)}_{k,l}` that `G` contains. -/
theorem Section1.copies_eq_card (B : Set (SimpleGraph (Fin k))) {n : ℕ} (G : SimpleGraph (Fin n)) :
    copies B G =
      #{S ∈ completeCopies B n | (edgesIn S : Set (Sym2 (Fin n))) ⊆ G.edgeSet} := by
  let f : G.Subgraph → (⊤ : SimpleGraph (Fin n)).Subgraph := fun S =>
    { verts := S.verts
      Adj := S.Adj
      adj_sub := fun h => (S.adj_sub h).ne
      edge_vert := S.edge_vert
      symm := S.symm }
  have hf : Function.Injective f := fun S T h =>
    SimpleGraph.Subgraph.ext (show (f S).verts = (f T).verts by rw [h])
      (show (f S).Adj = (f T).Adj by rw [h])
  rw [copies, ← Set.ncard_image_of_injective _ hf, ← Set.ncard_coe_finset]
  congr 1
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq, coe_filter, mem_completeCopies, coe_edgesIn]
  constructor
  · rintro ⟨T, ⟨H, hH, ⟨φ⟩⟩, rfl⟩
    exact ⟨⟨H, hH, ⟨φ⟩⟩, fun e => e.ind fun u v huv => T.adj_sub huv⟩
  · rintro ⟨⟨H, hH, ⟨φ⟩⟩, h⟩
    exact ⟨{ verts := S.verts
             Adj := S.Adj
             adj_sub := fun {u v} huv => h (SimpleGraph.Subgraph.mem_edgeSet.2 huv)
             edge_vert := S.edge_vert
             symm := S.symm }, ⟨H, hH, ⟨φ⟩⟩, rfl⟩

/-! ### The first moment -/

/-- The mean number of subgraphs from the class, for every `N`. -/
theorem mean_copies_eq {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) (n N : ℕ) :
    mean n N (fun G => (copies B G : ℝ)) =
      #(completeCopies B n) * edgeProb n N l := by
  classical
  simp only [copies_eq_card]
  rw [mean_card, sum_congr rfl fun S hS => (prob_subset_eq_edgeProb (edgesIn_subset_pairs S)).trans
    (by rw [card_edgesIn hB hS]), sum_const, nsmul_eq_mul]

/-- **(1.2)** (`eq:1.2`), the exact value. The mean number of subgraphs from the class. -/
theorem mean_copies {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n N : ℕ}
    (hN : l ≤ N) (h : N ≤ n.choose 2) :
    mean n N (fun G => (copies B G : ℝ)) = n.choose k * labelledCount B *
      (((n.choose 2 - l).choose (N - l) : ℝ) / (n.choose 2).choose N) := by
  rw [mean_copies_eq hB, edgeProb, ite_eq_left hN, card_completeCopies]
  push_cast
  ring

/-- **(1.1)** (`eq:1.1`), the inequality. -/
theorem equation1_1 {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n N : ℕ}
    (hN : l ≤ N) (h : N ≤ n.choose 2) :
    prob n N (ContainsSome B n) ≤ n.choose k * labelledCount B *
      (((n.choose 2 - l).choose (N - l) : ℝ) / (n.choose 2).choose N) := by
  rw [← mean_copies hB hN h, prob_congr fun G _ => containsSome_iff_copies_pos B G]
  exact prob_pos_le_mean _

/-- The probability that given edges are contained is not negative. -/
theorem Section1.edgeProb_nonneg (n N m : ℕ) : 0 ≤ edgeProb n N m := by
  unfold edgeProb; split_ifs <;> positivity

/-- `N / binom(n, 2) ≤ 4 N / n²` for `n ≥ 2`. -/
theorem Section1.edgeProb_le_pow {n N : ℕ} (hn : 2 ≤ n) (h : N ≤ n.choose 2) (m : ℕ) :
    edgeProb n N m ≤ (4 * (N : ℝ) / (n : ℝ) ^ 2) ^ m := by
  refine (edgeProb_le h m).trans (pow_le_pow_left₀ (by positivity) ?_ m)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [Nat.cast_choose_two ℝ, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_nonneg h0 (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 2))]

/-- The upper bound of the mean number of subgraphs from the class, for every `n` and `N`. -/
theorem mean_copies_le {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {n N : ℕ} (hn : 0 < n) (h : N ≤ n.choose 2) :
    mean n N (fun G => (copies B G : ℝ)) ≤
      labelledCount B * 4 ^ l * ((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) := by
  rw [mean_copies_eq hB, card_completeCopies]
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k)]
    simp only [zero_mul, Nat.cast_zero]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  calc ((n.choose k * labelledCount B : ℕ) : ℝ) * edgeProb n N l
      ≤ ((n : ℝ) ^ k * labelledCount B) * (4 * (N : ℝ) / (n : ℝ) ^ 2) ^ l := by
        push_cast
        exact mul_le_mul (by gcongr) (edgeProb_le_pow hn2 h l) (edgeProb_nonneg _ _ _)
          (by positivity)
    _ = _ := by rw [div_pow, mul_pow, ← pow_mul]; ring

/-- **(1.1)** (`eq:1.1:O`), the order of magnitude. -/
theorem equation1_1_bigO {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
      prob n N (ContainsSome B n) ≤ C * ((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) := by
  refine ⟨labelledCount B * 4 ^ l, fun n N hn h => ?_⟩
  by_cases hN : l ≤ N
  · refine (equation1_1 hB hN h).trans ?_
    rw [← mean_copies hB hN h]
    exact mean_copies_le hk hB hn h
  · rw [prob_congr fun G _ => containsSome_iff_copies_pos B G]
    exact (prob_pos_le_mean _).trans (mean_copies_le hk hB hn h)

/-- The probability that `Γ_{n,N}` contains `m` given edges as a quotient of falling factorials,
`N (N - 1) ⋯ (N - m + 1) / M (M - 1) ⋯ (M - m + 1)` with `M = binom(n, 2)`. -/
theorem Section1.edgeProb_eq_descFactorial {n N m : ℕ} (hm : m ≤ N) (h : N ≤ n.choose 2) :
    edgeProb n N m = (N.descFactorial m : ℝ) / (n.choose 2).descFactorial m := by
  have h1 : 0 < (n.choose 2).choose N := Nat.choose_pos h
  have h2 : 0 < (n.choose 2).descFactorial m := Nat.descFactorial_pos.2 (hm.trans h)
  rw [edgeProb, ite_eq_left hm, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h3 := Nat.choose_mul (n := n.choose 2) (k := N) (s := m) hm
  calc (n.choose 2 - m).choose (N - m) * (m.factorial * (n.choose 2).choose m)
      = m.factorial * ((n.choose 2).choose m * (n.choose 2 - m).choose (N - m)) := by ring
    _ = _ := by rw [← h3]; ring

/-- `P(Γ_{n,N} ∋ e_1, …, e_m) ~ (2N / n²)^m` for a fixed number `m` of edges, when `N → ∞`. -/
theorem Section1.edgeProb_isEquivalent {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto N atTop atTop) (m : ℕ) :
    (fun n => edgeProb n (N n) m) ~[atTop] fun n => (2 * N n / (n : ℝ) ^ 2) ^ m := by
  have hM : Tendsto (fun n : ℕ => n.choose 2) atTop atTop :=
    tendsto_atTop_mono' _ hN hlim
  have h1 := (isEquivalent_descFactorial m).comp_tendsto hlim
  have h2 := (isEquivalent_descFactorial m).comp_tendsto hM
  have h3 : (fun n : ℕ => ((n.choose 2 : ℕ) : ℝ) ^ m) ~[atTop] fun n =>
      ((n : ℝ) ^ 2 / (2 : ℕ).factorial) ^ m := (isEquivalent_choose 2).pow m
  have h4 := h1.div (h2.trans h3)
  refine (h4.congr_left ?_).congr_right ?_
  · filter_upwards [hN, hlim.eventually_ge_atTop m] with n h h'
    simp only [Function.comp, Pi.div_apply]
    exact (edgeProb_eq_descFactorial h' h).symm
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp, Pi.div_apply, Nat.factorial_two, Nat.cast_ofNat]
    rw [← div_pow, div_div_eq_mul_div, mul_comm]

/-- **(1.2)** (`eq:1.2:asymptotic`). The mean number of subgraphs from the class is asymptotically
`(B_{k,l} / k!) (2N)^l / n^{2l - k}`, when `N` tends to infinity. -/
theorem equation1_2 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N) (hlim : Tendsto N atTop atTop) :
    (fun n => mean n (N n) fun G => (copies B G : ℝ)) ~[atTop] fun n =>
      (labelledCount B : ℝ) / k.factorial *
        ((2 * N n : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) := by
  have h1 := ((isEquivalent_choose k).mul
    (IsEquivalent.refl (u := fun _ : ℕ => (labelledCount B : ℝ)))).mul
    (edgeProb_isEquivalent hN hlim l)
  refine (h1.congr_left ?_).congr_right (Eventually.of_forall fun n => ?_)
  · filter_upwards [hN, hlim.eventually_ge_atTop l] with n h h'
    rw [mean_copies hB h' h]
    simp only [Pi.mul_apply, edgeProb, ite_eq_left h']
  · simp only [Pi.mul_apply]
    rw [div_pow, ← pow_mul]
    ring

/-! ### The second moment -/

open Classical in
/-- `M(ε(S₁) ε(S₂))` depends on the number of the edges of `S₁` and `S₂` together: the second moment
is the sum over the ordered pairs of elements of `𝓑^{(n)}_{k,l}`. -/
theorem mean_copies_sq (B : Set (SimpleGraph (Fin k))) (n N : ℕ) :
    mean n N (fun G => (copies B G : ℝ) ^ 2) =
      ∑ p ∈ completeCopies B n ×ˢ completeCopies B n,
        edgeProb n N #(edgesIn p.1 ∪ edgesIn p.2) := by
  have h1 : ∀ G : SimpleGraph (Fin n), (copies B G : ℝ) ^ 2 =
      (#{p ∈ completeCopies B n ×ˢ completeCopies B n |
        ((edgesIn p.1 ∪ edgesIn p.2 : Finset _) : Set (Sym2 (Fin n))) ⊆ G.edgeSet} : ℝ) := by
    intro G
    rw [copies_eq_card, sq, ← Nat.cast_mul, ← card_product, ← filter_product]
    simp only [coe_union, Set.union_subset_iff]
  simp only [h1]
  rw [mean_card]
  exact sum_congr rfl fun p _ => prob_subset_eq_edgeProb
    (union_subset (edgesIn_subset_pairs _) (edgesIn_subset_pairs _))

/-- A graph that is contained in a balanced graph does not have a larger degree. -/
theorem IsBalanced.edges_mul_le {V W : Type*} [Finite V] [Nonempty V] [Finite W]
    {G : SimpleGraph V} (hG : IsBalanced G) {K : SimpleGraph W} (h : K.IsContained G) :
    K.edgeSet.ncard * Nat.card V ≤ Nat.card W * G.edgeSet.ncard := by
  obtain ⟨f⟩ := h
  cases isEmpty_or_nonempty W with
  | inl hW =>
    have : K.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.2 fun e => e.ind fun u _ => hW.elim u
    simp [this]
  | inr hW =>
    have h1 := hG ((⊤ : K.Subgraph).map f.toHom) ⟨f hW.some, hW.some, trivial, rfl⟩
    have h2 : ((⊤ : K.Subgraph).map f.toHom).verts.ncard = Nat.card W := by
      rw [SimpleGraph.Subgraph.map_verts, SimpleGraph.Subgraph.verts_top,
        Set.ncard_image_of_injective _ f.injective, Set.ncard_univ]
    have h3 : ((⊤ : K.Subgraph).map f.toHom).edgeSet.ncard = K.edgeSet.ncard := by
      rw [SimpleGraph.Subgraph.edgeSet_map, SimpleGraph.Subgraph.edgeSet_top,
        Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]
    have hVc : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
    have hWc : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
    rw [h2, h3, div_le_div_iff₀ hWc hVc] at h1
    have h4 : (K.edgeSet.ncard : ℝ) * Nat.card V ≤ Nat.card W * G.edgeSet.ncard := by linarith
    exact_mod_cast h4

/-- The balancedness of the class: if `S₁` and `S₂` have `s` common points and `r` common edges then
`r / s ≤ l / k`, that is `s ≥ r k / l`. -/
theorem Section1.common_edges_le {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n : ℕ}
    {S₁ S₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} (h₁ : S₁ ∈ completeCopies B n) :
    (S₁ ⊓ S₂).edgeSet.ncard * k ≤ (S₁ ⊓ S₂).verts.ncard * l := by
  obtain ⟨H, hH, ⟨φ⟩⟩ := mem_completeCopies.1 h₁
  have := (hB.connected H hH).nonempty
  let ι := SimpleGraph.Subgraph.inclusion (inf_le_left : S₁ ⊓ S₂ ≤ S₁)
  have h : (S₁ ⊓ S₂).coe.IsContained H :=
    ⟨⟨φ.toHom.comp ι, φ.injective.comp (SimpleGraph.Subgraph.inclusion.injective _)⟩⟩
  have h2 := (hB.balanced H hH).edges_mul_le h
  rwa [ncard_edgeSet_coe, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq,
    hB.edges H hH] at h2

open Classical in
/-- The number of the pairs of elements of `𝓑^{(n)}_{k,l}` with exactly `j` common points is at most
`B_{k,l}² binom(n, k) binom(k, j) binom(n - k, k - j)`. -/
theorem Section1.card_pairs_common_points_le (B : Set (SimpleGraph (Fin k))) (n j : ℕ) :
    #{p ∈ completeCopies B n ×ˢ completeCopies B n | (p.1.verts ∩ p.2.verts).ncard = j} ≤
      labelledCount B ^ 2 * (n.choose k * (k.choose j * (n - k).choose (k - j))) := by
  have key : ∀ S₁ ∈ completeCopies B n,
      #{S₂ ∈ completeCopies B n | (S₁.verts ∩ S₂.verts).ncard = j} ≤
        labelledCount B * (k.choose j * (n - k).choose (k - j)) := by
    intro S₁ h₁
    let V : Finset (Fin n) := S₁.verts.toFinset
    have hV : #V = k := by rw [← verts_ncard_of_mem h₁, Set.ncard_eq_toFinset_card']
    have hcard : #(V.powersetCard j ×ˢ Vᶜ.powersetCard (k - j)) =
        k.choose j * (n - k).choose (k - j) := by
      rw [card_product, card_powersetCard, card_powersetCard, card_compl, hV, Fintype.card_fin]
    rw [← hcard]
    refine card_le_mul_card_image_of_maps_to
      (f := fun S₂ => (V ∩ S₂.verts.toFinset, S₂.verts.toFinset \ V)) ?_ _ ?_
    · intro S₂ h₂
      obtain ⟨h₂, hj⟩ := mem_filter.1 h₂
      have h3 : #S₂.verts.toFinset = k := by
        rw [← verts_ncard_of_mem h₂, Set.ncard_eq_toFinset_card']
      have h4 : #(V ∩ S₂.verts.toFinset) = j := by
        rw [← hj, Set.ncard_eq_toFinset_card', Set.toFinset_inter]
      have h5 := card_sdiff_add_card_inter S₂.verts.toFinset V
      rw [inter_comm, h4, h3] at h5
      refine mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_left, h4⟩,
        mem_powersetCard.2 ⟨fun v hv => mem_compl.2 (mem_sdiff.1 hv).2, ?_⟩⟩
      simp only; omega
    · rintro ⟨A₁, A₂⟩ hA
      obtain ⟨hA₁, hA₂⟩ := mem_product.1 hA
      obtain ⟨hA₁, hj⟩ := mem_powersetCard.1 hA₁
      obtain ⟨-, hj'⟩ := mem_powersetCard.1 hA₂
      have hjk : j ≤ k := hj ▸ hV ▸ card_le_card hA₁
      simp only at hj hj'
      have h1 : #(A₁ ∪ A₂) ≤ k := (card_union_le _ _).trans (by omega)
      calc _ ≤ {S | S ∈ completeCopies B n ∧ S.verts ⊆ (A₁ ∪ A₂ : Finset (Fin n))}.ncard := by
            rw [← Set.ncard_coe_finset]
            refine Set.ncard_le_ncard (fun S₂ h₂ => ?_) (Set.toFinite _)
            simp only [coe_filter, mem_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at h₂
            refine ⟨h₂.1.1, fun v hv => ?_⟩
            simp only [mem_coe, mem_union, ← h₂.2.1, ← h₂.2.2, mem_inter, Finset.mem_sdiff,
              Set.mem_toFinset]
            tauto
        _ = (#(A₁ ∪ A₂)).choose k * labelledCount B := ncard_completeCopies_within B _
        _ ≤ 1 * labelledCount B := by
            refine Nat.mul_le_mul_right _ ((Nat.choose_le_choose k h1).trans_eq (Nat.choose_self k))
        _ = _ := one_mul _
  calc _ = ∑ S₁ ∈ completeCopies B n,
        #{S₂ ∈ completeCopies B n | (S₁.verts ∩ S₂.verts).ncard = j} := by
        simp only [card_filter, sum_product]
    _ ≤ ∑ S₁ ∈ completeCopies B n, labelledCount B * (k.choose j * (n - k).choose (k - j)) :=
        sum_le_sum key
    _ = _ := by rw [sum_const, smul_eq_mul, card_completeCopies]; ring

/-- The number of the pairs of elements of `𝓑^{(n)}_{k,l}` with at least `x` common points is
`O(n^{2k - x})`. -/
theorem Section1.card_pairs_common_points_ge_le (B : Set (SimpleGraph (Fin k))) {n : ℕ} (hn : 0 < n)
    (x : ℝ) (Q : (⊤ : SimpleGraph (Fin n)).Subgraph × (⊤ : SimpleGraph (Fin n)).Subgraph → Prop)
    [DecidablePred Q] (hQ : ∀ p ∈ completeCopies B n ×ˢ completeCopies B n, Q p →
      x ≤ (p.1.verts ∩ p.2.verts).ncard) :
    (#{p ∈ completeCopies B n ×ˢ completeCopies B n | Q p} : ℝ) ≤
      (labelledCount B : ℝ) ^ 2 * 2 ^ k * (k + 1) * (n : ℝ) ^ (2 * k - x) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ j ∈ range (k + 1), (#{p ∈ completeCopies B n ×ˢ completeCopies B n |
      Q p ∧ (p.1.verts ∩ p.2.verts).ncard = j} : ℝ) ≤
        (labelledCount B : ℝ) ^ 2 * 2 ^ k * (n : ℝ) ^ (2 * k - x) := by
    intro j hj
    have hj : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    by_cases hx : x ≤ j
    · have h1 : #{p ∈ completeCopies B n ×ˢ completeCopies B n |
          Q p ∧ (p.1.verts ∩ p.2.verts).ncard = j} ≤
          labelledCount B ^ 2 * (n ^ k * (2 ^ k * n ^ (k - j))) := by
        refine (card_le_card fun p hp => ?_).trans ((card_pairs_common_points_le B n j).trans ?_)
        · exact mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.2⟩
        · gcongr
          · exact Nat.choose_le_pow n k
          · exact Nat.choose_le_two_pow k j
          · exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n k) _)
      have h2 : (n : ℝ) ^ k * (n : ℝ) ^ (k - j) ≤ (n : ℝ) ^ (2 * k - x) := by
        rw [← pow_add, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        push_cast [Nat.cast_sub hj]
        linarith
      calc _ ≤ ((labelledCount B ^ 2 * (n ^ k * (2 ^ k * n ^ (k - j))) : ℕ) : ℝ) := by
            exact_mod_cast h1
        _ = (labelledCount B : ℝ) ^ 2 * 2 ^ k * ((n : ℝ) ^ k * (n : ℝ) ^ (k - j)) := by
            push_cast; ring
        _ ≤ _ := by gcongr
    · have h1 : {p ∈ completeCopies B n ×ˢ completeCopies B n |
          Q p ∧ (p.1.verts ∩ p.2.verts).ncard = j} = ∅ :=
        filter_eq_empty_iff.2 fun p h hp => hx (hp.2 ▸ hQ p h hp.1)
      rw [h1, card_empty, Nat.cast_zero]
      positivity
  have h1 : #{p ∈ completeCopies B n ×ˢ completeCopies B n | Q p} =
      ∑ j ∈ range (k + 1), #{p ∈ completeCopies B n ×ˢ completeCopies B n |
        Q p ∧ (p.1.verts ∩ p.2.verts).ncard = j} := by
    rw [card_eq_sum_card_fiberwise (f := fun p => (p.1.verts ∩ p.2.verts).ncard)
      (t := range (k + 1))]
    · simp only [filter_filter]
    · intro p hp
      have h2 := (mem_product.1 (mem_filter.1 hp).1).1
      rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff, ← verts_ncard_of_mem h2]
      exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  rw [h1, Nat.cast_sum]
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- `(N^l n^k / n^{2l})² (n^{2 - k/l} / N)^r`, the product of the order of the number of pairs with
`r` common edges and of the order of the probability that `Γ_{n,N}` contains both. -/
theorem Section1.pair_order {n N r : ℕ} (hn : 0 < n) (hN : 0 < N) (hr : r ≤ 2 * l) :
    (n : ℝ) ^ (2 * k - r * k / l : ℝ) * ((N : ℝ) / (n : ℝ) ^ 2) ^ (2 * l - r) =
      ((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) ^ 2 *
        ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨m, hm⟩ : ∃ m, 2 * l = m + r := ⟨2 * l - r, by omega⟩
  have h1 : (n : ℝ) ^ (2 * k - r * k / l : ℝ) =
      (n : ℝ) ^ (2 * k) * (n : ℝ) ^ (-(r * k / l) : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn', ← Real.rpow_natCast]
    push_cast; rfl
  have h2 : ((n : ℝ) ^ (2 - (k : ℝ) / l)) ^ r =
      (n : ℝ) ^ (2 * r) * (n : ℝ) ^ (-(r * k / l) : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 - (k : ℝ) / l)), ← Real.rpow_mul hn'.le,
      ← Real.rpow_natCast, ← Real.rpow_add hn']
    congr 1
    push_cast; ring
  have h3 : ((n : ℝ) ^ (2 * l)) ^ 2 = (n : ℝ) ^ (2 * m) * (n : ℝ) ^ (2 * r) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h4 : ((N : ℝ) ^ l) ^ 2 = (N : ℝ) ^ m * (N : ℝ) ^ r := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [show 2 * l - r = m by omega, h1, div_pow, div_pow, div_pow, mul_pow, h2, h3, h4, ← pow_mul,
    ← pow_mul, mul_comm k 2]
  field_simp

/-- The number of the points and of the edges of a class of Theorem 1. -/
theorem IsBalancedClass.le_edges {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) :
    k ≤ l + 1 := by
  obtain ⟨H, hH⟩ := hB.nonempty
  have h := (hB.connected H hH).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq, hB.edges H hH] at h
  exact h

open Classical in
/-- The pairs of elements of `𝓑^{(n)}_{k,l}` without a common edge. -/
theorem Section1.disjointPairs_eq_card (B : Set (SimpleGraph (Fin k))) (n : ℕ) :
    disjointPairs B n = #{p ∈ completeCopies B n ×ˢ completeCopies B n |
      #(edgesIn p.1 ∩ edgesIn p.2) = 0} := by
  rw [disjointPairs, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [coe_filter, mem_product, Set.mem_ofPred_eq, mem_completeCopies,
    card_eq_zero, ← disjoint_iff_inter_eq_empty, and_assoc]
  rw [← disjoint_coe, coe_edgesIn, coe_edgesIn]

open Classical in
/-- The number `n! B_{k,l}² / (k!² (n - 2k)!)` of the pairs of elements of `𝓑^{(n)}_{k,l}` without
a common point. -/
theorem Section1.card_pairs_disjoint_points (B : Set (SimpleGraph (Fin k))) (n : ℕ) :
    #{p ∈ completeCopies B n ×ˢ completeCopies B n | Disjoint p.1.verts p.2.verts} *
      k.factorial ^ 2 = n.descFactorial (2 * k) * labelledCount B ^ 2 := by
  have h := ncard_disjoint_tuples (n := n)
    (fun k' {V} G => ∃ H : SimpleGraph (Fin k), H ∈ B ∧ Nonempty (G ≃g H))
    (fun _ _ _ _ _ φ ⟨H, hH, ⟨ψ⟩⟩ => ⟨H, hH, ⟨φ.symm.trans ψ⟩⟩) (r := 2) (fun _ => k) univ
  rw [card_univ, Fintype.card_fin] at h
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [labelledCount, ← h]
  congr 1
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (finTwoArrowEquiv _).injective]
  congr 1
  ext p
  simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Set.mem_image, mem_completeCopies]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨![p.1, p.2], ⟨fun i => ?_, fun i j hij => ?_⟩, by simp [finTwoArrowEquiv]⟩
    · refine ⟨fun v _ => mem_coe.2 (mem_univ v), ?_⟩
      fin_cases i
      · exact ⟨verts_ncard_of_mem (mem_completeCopies.2 h1), h1⟩
      · exact ⟨verts_ncard_of_mem (mem_completeCopies.2 h2), h2⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h3
      · exact h3.symm
      · exact absurd rfl hij
  · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨(h1 0).2.2, (h1 1).2.2⟩, h2 (by decide : (0 : Fin 2) ≠ 1)⟩

/-- **(1.3)** (`eq:1.3:edges`). The second moment of the number of subgraphs from the class, for
`k - 1` edges or more: the main term counts the pairs without a common edge. The main term that the
paper prints counts the pairs without a common point, which is too small for trees when `N` is
large (`equation1_3` has it for `l ≥ k`).

Departure from the paper: the paper bounds the pairs with `r ≥ 1` common edges by the error term and
takes the pairs without a common point as the main term, so that the pairs with common points but
without a common edge are in neither. Here they belong to the main term. -/
theorem equation1_3_edges {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    ∃ C : ℝ, ∀ n N : ℕ, 0 < n → 2 * l ≤ N → N ≤ n.choose 2 →
      |mean n N (fun G => (copies B G : ℝ) ^ 2) - (mean n N (fun G => (copies B G : ℝ)) +
        disjointPairs B n *
          (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N))| ≤
        C * (((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) ^ 2 *
          ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r) := by
  classical
  have hl : 0 < l := by have := hB.le_edges; omega
  set K : ℝ := (labelledCount B : ℝ) ^ 2 * 2 ^ k * (k + 1) with hK
  refine ⟨K * 4 ^ (2 * l), fun n N hn hN h => ?_⟩
  have hN0 : 0 < N := by omega
  have hn2 : 2 ≤ n := by
    by_contra hn2
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2)] at h
    omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set 𝒮 := completeCopies B n with h𝒮
  let c : (⊤ : SimpleGraph (Fin n)).Subgraph × (⊤ : SimpleGraph (Fin n)).Subgraph → ℕ :=
    fun p => #(edgesIn p.1 ∩ edgesIn p.2)
  -- the pairs of equal subgraphs, the pairs without a common edge, and the others
  have hc : ∀ p ∈ 𝒮 ×ˢ 𝒮, #(edgesIn p.1 ∪ edgesIn p.2) = 2 * l - c p := by
    intro p hp
    have h1 := card_union_add_card_inter (edgesIn p.1) (edgesIn p.2)
    rw [card_edgesIn hB (mem_product.1 hp).1, card_edgesIn hB (mem_product.1 hp).2] at h1
    simp only [c]; omega
  have hcl : ∀ p ∈ 𝒮 ×ˢ 𝒮, c p ≤ l := fun p hp =>
    (card_le_card inter_subset_left).trans_eq (card_edgesIn hB (mem_product.1 hp).1)
  have hsplit : mean n N (fun G => (copies B G : ℝ) ^ 2) =
      (∑ p ∈ 𝒮 ×ˢ 𝒮 with p.1 = p.2, edgeProb n N l) +
        (∑ p ∈ 𝒮 ×ˢ 𝒮 with c p = 0, edgeProb n N (2 * l)) +
        ∑ p ∈ 𝒮 ×ˢ 𝒮 with p.1 ≠ p.2 ∧ c p ≠ 0, edgeProb n N (2 * l - c p) := by
    rw [mean_copies_sq, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [hc p hp]
    by_cases h1 : p.1 = p.2
    · have h2 : c p = l := by
        simp only [c, h1, inter_self]; exact card_edgesIn hB (mem_product.1 hp).2
      simp [h1, h2, hl.ne', show 2 * l - l = l by omega]
    · by_cases h2 : c p = 0 <;> simp [h1, h2]
  have hdiag : (∑ p ∈ 𝒮 ×ˢ 𝒮 with p.1 = p.2, edgeProb n N l) =
      mean n N fun G => (copies B G : ℝ) := by
    rw [mean_copies_eq hB, sum_const, nsmul_eq_mul]
    congr 2
    refine card_nbij' (fun p => p.1) (fun S => (S, S)) ?_ ?_ ?_ ?_
    · intro p hp; exact (mem_product.1 (mem_filter.1 hp).1).1
    · intro S hS; exact mem_filter.2 ⟨mem_product.2 ⟨hS, hS⟩, rfl⟩
    · intro p hp; exact Prod.ext rfl (mem_filter.1 hp).2
    · intro S _; rfl
  have hdisj : (∑ p ∈ 𝒮 ×ˢ 𝒮 with c p = 0, edgeProb n N (2 * l)) = disjointPairs B n *
      (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N) := by
    rw [sum_const, nsmul_eq_mul, edgeProb, ite_eq_left hN, disjointPairs_eq_card]
  rw [hsplit, hdiag, hdisj, add_sub_cancel_left, abs_of_nonneg
    (sum_nonneg fun p _ => edgeProb_nonneg _ _ _)]
  calc ∑ p ∈ 𝒮 ×ˢ 𝒮 with p.1 ≠ p.2 ∧ c p ≠ 0, edgeProb n N (2 * l - c p)
      ≤ ∑ p ∈ 𝒮 ×ˢ 𝒮 with c p ∈ Icc 1 l, edgeProb n N (2 * l - c p) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => edgeProb_nonneg _ _ _
        rw [mem_filter] at hp ⊢
        exact ⟨hp.1, mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hp.2.2, hcl p hp.1⟩⟩
    _ = ∑ r ∈ Icc 1 l, ∑ p ∈ 𝒮 ×ˢ 𝒮 with c p = r, edgeProb n N (2 * l - c p) := by
        rw [← sum_fiberwise_of_maps_to (g := c) (t := Icc 1 l)
          (fun p hp => (mem_filter.1 hp).2)]
        refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
        ext p
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hr⟩, h.2⟩⟩
    _ ≤ ∑ r ∈ Icc 1 l, K * 4 ^ (2 * l) * (((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) ^ 2 *
          ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r) := by
        refine sum_le_sum fun r hr => ?_
        have hr := mem_Icc.1 hr
        rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul,
          ← pair_order hn hN0 (by omega)]
        have h1 := card_pairs_common_points_ge_le B hn (r * k / l) (fun p => c p = r) ?_
        · calc _ ≤ K * (n : ℝ) ^ (2 * k - r * k / l : ℝ) *
                (4 * (N : ℝ) / (n : ℝ) ^ 2) ^ (2 * l - r) :=
              mul_le_mul h1 (edgeProb_le_pow hn2 h _) (edgeProb_nonneg _ _ _) (by positivity)
            _ = K * 4 ^ (2 * l - r) * ((n : ℝ) ^ (2 * k - r * k / l : ℝ) *
                ((N : ℝ) / (n : ℝ) ^ 2) ^ (2 * l - r)) := by rw [mul_div_assoc 4, mul_pow]; ring
            _ ≤ _ := by
              gcongr
              · norm_num
              · omega
        · intro p hp hpr
          have h2 := common_edges_le hB (S₂ := p.2) (mem_product.1 hp).1
          have h3 : (p.1 ⊓ p.2).edgeSet.ncard = r := by
            rw [← hpr]
            change _ = #(edgesIn p.1 ∩ edgesIn p.2)
            rw [← Set.ncard_coe_finset (edgesIn p.1 ∩ edgesIn p.2), coe_inter, coe_edgesIn,
              coe_edgesIn, SimpleGraph.Subgraph.edgeSet_inf]
          rw [h3, SimpleGraph.Subgraph.verts_inf] at h2
          rw [div_le_iff₀ (by exact_mod_cast hl)]
          exact_mod_cast h2
    _ = _ := by rw [← mul_sum, ← mul_sum]

/-- **(1.3)** (`eq:1.3`). The second moment of the number of subgraphs from the class, when they
have at least as many edges as points, with the main term of the paper, which counts the pairs
without a common point.

Departure from the paper: the pairs with common points but without a common edge, which the paper
does not mention, are estimated here. There are `O(n^{2k-1})` of them, and for `l ≥ k` their
contribution is at most of the order of the first term of the sum over `r`. -/
theorem equation1_3 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hl : k ≤ l)
    (hB : IsBalancedClass l B) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → 2 * l ≤ N → N ≤ n.choose 2 →
      |mean n N (fun G => (copies B G : ℝ) ^ 2) - (mean n N (fun G => (copies B G : ℝ)) +
        n.descFactorial (2 * k) * (labelledCount B : ℝ) ^ 2 / (k.factorial : ℝ) ^ 2 *
          (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N))| ≤
        C * (((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) ^ 2 *
          ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r) := by
  classical
  have hl0 : 0 < l := by omega
  obtain ⟨C, hC⟩ := equation1_3_edges hk hB
  set K : ℝ := (labelledCount B : ℝ) ^ 2 * 2 ^ k * (k + 1) with hK
  refine ⟨C + K * 4 ^ (2 * l), fun n N hn hN h => ?_⟩
  have hN0 : 0 < N := by omega
  have hn2 : 2 ≤ n := by
    by_contra hn2
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 2)] at h
    omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  set e : ℝ := ((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N with he
  have he' : edgeProb n N (2 * l) = e := by rw [edgeProb, ite_eq_left hN]
  set F : ℝ := (N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l) with hF
  set S : ℝ := ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r with hS
  -- the pairs without a common point, and the pairs with a common point and no common edge
  set D := #{p ∈ completeCopies B n ×ˢ completeCopies B n | Disjoint p.1.verts p.2.verts} with hD
  set D' := #{p ∈ completeCopies B n ×ˢ completeCopies B n |
    #(edgesIn p.1 ∩ edgesIn p.2) = 0 ∧ ¬ Disjoint p.1.verts p.2.verts} with hD'
  have h1 : (n.descFactorial (2 * k) * (labelledCount B : ℝ) ^ 2 / (k.factorial : ℝ) ^ 2) = D := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (card_pairs_disjoint_points B n).symm
  have h2 : disjointPairs B n = D + D' := by
    rw [disjointPairs_eq_card, hD, hD', ← card_filter_add_card_filter_not
      (s := (completeCopies B n ×ˢ completeCopies B n).filter fun p =>
        #(edgesIn p.1 ∩ edgesIn p.2) = 0) (fun p => Disjoint p.1.verts p.2.verts),
      filter_filter, filter_filter]
    congr 2
    refine filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, ← disjoint_coe, coe_edgesIn, coe_edgesIn]
    refine Set.disjoint_left.2 fun e => e.ind fun u v h1 h2 => ?_
    exact Set.disjoint_left.1 h (p.1.edge_vert h1) (p.2.edge_vert h2)
  have h3 : (D' : ℝ) ≤ K * (n : ℝ) ^ (2 * k - 1 : ℝ) := by
    refine card_pairs_common_points_ge_le B hn 1 _ fun p _ hp => ?_
    obtain ⟨v, hv⟩ := Set.not_disjoint_iff_nonempty_inter.1 hp.2
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hv⟩
  -- the number of the latter pairs is absorbed by the first term of the sum
  have h4 : (n : ℝ)⁻¹ ≤ S := by
    have h5 : (n : ℝ)⁻¹ ≤ ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ 1 := by
      have h6 : (n : ℝ) ≤ (n : ℝ) ^ (2 - (k : ℝ) / l) := by
        have h7 : (k : ℝ) / l ≤ 1 :=
          (div_le_one (by exact_mod_cast hl0)).2 (by exact_mod_cast hl)
        have := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (1 : ℝ) ≤ 2 - (k : ℝ) / l)
        rwa [Real.rpow_one] at this
      have h7 : (N : ℝ) ≤ (n : ℝ) * n := by
        have := h.trans (Nat.choose_le_pow n 2)
        rw [sq] at this
        exact_mod_cast this
      rw [pow_one, inv_eq_one_div, div_le_div_iff₀ hn' hN']
      nlinarith
    exact h5.trans (single_le_sum (f := fun r => ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r)
      (fun r _ => by positivity) (mem_Icc.2 ⟨le_rfl, hl0⟩))
  have h5 : (D' : ℝ) * e ≤ K * 4 ^ (2 * l) * (F ^ 2 * S) := by
    have h6 := pair_order (k := k) (l := l) (r := 0) hn hN0 (Nat.zero_le _)
    rw [pow_zero, mul_one, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero] at h6
    calc (D' : ℝ) * e ≤ (K * (n : ℝ) ^ (2 * k - 1 : ℝ)) * (4 * (N : ℝ) / (n : ℝ) ^ 2) ^ (2 * l) :=
          mul_le_mul h3 (he' ▸ edgeProb_le_pow hn2 h _) (by positivity) (by positivity)
      _ = K * 4 ^ (2 * l) * (F ^ 2 * (n : ℝ)⁻¹) := by
          rw [hF, ← h6, mul_div_assoc 4, mul_pow, Real.rpow_sub hn', Real.rpow_one]; ring
      _ ≤ _ := by gcongr
  have h6 := hC n N hn hN h
  rw [h2, Nat.cast_add] at h6
  rw [h1]
  have h7 : mean n N (fun G => (copies B G : ℝ) ^ 2) -
      (mean n N (fun G => (copies B G : ℝ)) + D * e) =
      (mean n N (fun G => (copies B G : ℝ) ^ 2) -
      (mean n N (fun G => (copies B G : ℝ)) + (D + D') * e)) + D' * e := by ring
  rw [h7, add_mul C]
  refine (abs_add_le _ _).trans (add_le_add h6 ?_)
  rw [abs_of_nonneg (by positivity)]
  exact h5

/-- `P(Γ_{n,N} ∋ e_1, …, e_{a+b}) ≤ P(Γ_{n,N} ∋ e_1, …, e_a) P(Γ_{n,N} ∋ e_{a+1}, …, e_{a+b})`. -/
theorem Section1.edgeProb_add_le {n N a b : ℕ} (hab : a + b ≤ N) (h : N ≤ n.choose 2) :
    edgeProb n N (a + b) ≤ edgeProb n N a * edgeProb n N b := by
  rw [edgeProb_eq_descFactorial hab h, edgeProb_eq_descFactorial (by omega) h,
    edgeProb_eq_descFactorial (by omega) h]
  set M := n.choose 2
  have h1 : ∀ X : ℕ, (X.descFactorial (a + b) : ℝ) =
      X.descFactorial a * (X - a).descFactorial b := by
    intro X
    have := Nat.descFactorial_mul_descFactorial (n := X) (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this]; push_cast; ring
  rw [h1, h1, mul_div_mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [← prod_div_distrib, ← prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hi := mem_range.1 hi
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast h
  have hiN : (a : ℝ) + i < N := by exact_mod_cast (by omega : a + i < N)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg ha0 (sub_nonneg.2 hNM)]

/-- **Section 1** (`eq:1.3:main`). The main term of (1.3) is at most the square of the mean. The
number of the pairs of subgraphs without a common edge is greater than the number
`(n! / (k!² (n - 2k)!)) B_{k,l}²` of the pairs without a common point, which the paper has, so that
the inequality of the paper follows. -/
theorem disjointPairs_term_le {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n N : ℕ}
    (hN : 2 * l ≤ N) (h : N ≤ n.choose 2) :
    disjointPairs B n * (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N) ≤
      mean n N (fun G => (copies B G : ℝ)) ^ 2 := by
  classical
  have h1 : (disjointPairs B n : ℝ) ≤ (#(completeCopies B n) : ℝ) ^ 2 := by
    rw [disjointPairs_eq_card, sq]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_product _ _)
  have h2 : ((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N ≤
      edgeProb n N l * edgeProb n N l := by
    have := edgeProb_add_le (a := l) (b := l) (by omega) h
    rwa [← two_mul, edgeProb, ite_eq_left hN] at this
  rw [mean_copies_eq hB, mul_pow, sq (edgeProb n N l)]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-! ### The order of magnitude `ω^l` of the mean -/

/-- `2 - k/l ≥ 0`: a connected graph with `k ≥ 2` points has at least `k - 1 ≥ k / 2` edges. -/
theorem IsBalancedClass.exponent_nonneg {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k)
    (hB : IsBalancedClass l B) : 0 ≤ 2 - (k : ℝ) / l := by
  have h := hB.le_edges
  have hl : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  rw [sub_nonneg, div_le_iff₀ hl]
  exact_mod_cast (by omega : k ≤ 2 * l)

/-- `2 - k/l > 0` for `k ≥ 3`. -/
theorem IsBalancedClass.exponent_pos {B : Set (SimpleGraph (Fin k))} (hk : 3 ≤ k)
    (hB : IsBalancedClass l B) : 0 < 2 - (k : ℝ) / l := by
  have h := hB.le_edges
  have hl : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  rw [sub_pos, div_lt_iff₀ hl]
  exact_mod_cast (by omega : k < 2 * l)

/-- `N^l n^k / n^{2l} = ω^l` with `ω = N / n^{2 - k/l}`. -/
theorem Section1.order_eq_pow {n : ℕ} (N : ℕ) (hn : 0 < n) (hl : 0 < l) :
    (N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l) = (N / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have h1 : ((n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l = (n : ℝ) ^ (2 * l) / (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 - (k : ℝ) / l)), ← Real.rpow_mul hn'.le,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hn']
    congr 1
    push_cast
    field_simp
  rw [div_pow, h1, div_div_eq_mul_div]

/-- When `ω = N / n^{2 - k/l}` tends to infinity, so does `N`. -/
theorem Section1.tendsto_edges_atTop {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k)
    (hB : IsBalancedClass l B) {N : ℕ → ℕ}
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    Tendsto N atTop atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono' _ ?_ hlim)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_self (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hn) (hB.exponent_nonneg hk))

/-- **(1.2)** (`eq:1.2:order`). The mean number of subgraphs from the class is of the order of
magnitude `ω^l`, where `ω = N / n^{2 - k/l}`. -/
theorem mean_copies_order {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N) (hlim : Tendsto N atTop atTop) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop,
      L * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l ≤ mean n (N n) (fun G => (copies B G : ℝ)) ∧
      mean n (N n) (fun G => (copies B G : ℝ)) ≤
        4 * L * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l := by
  have hl : 0 < l := by have := hB.le_edges; omega
  have hB0 : (0 : ℝ) < labelledCount B := by exact_mod_cast labelledCount_pos hB.nonempty
  refine ⟨labelledCount B / k.factorial * 2 ^ l / 2, by positivity, ?_⟩
  have h1 := (equation1_2 hk hB hN hlim).isLittleO.def (c := 1 / 2) (by norm_num)
  filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn
  have h2 : (labelledCount B : ℝ) / k.factorial *
      ((2 * N n : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) =
      labelledCount B / k.factorial * 2 ^ l * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l := by
    rw [← order_eq_pow _ hn hl, mul_pow]; ring
  rw [Pi.sub_apply, h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (a := (labelledCount B : ℝ) / k.factorial * 2 ^ l * _) (by positivity), abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- **(1.4)** (`eq:1.4`). The variance is `O(M² / ω)`, where `ω = N / n^{2 - k/l}`. -/
theorem equation1_4 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    (fun n => variance n (N n) fun G => (copies B G : ℝ)) =O[atTop] fun n =>
      (mean n (N n) fun G => (copies B G : ℝ)) ^ 2 / (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) := by
  have hl : 0 < l := by have := hB.le_edges; omega
  have hN' := tendsto_edges_atTop hk hB hlim
  obtain ⟨L, hL, hE⟩ := mean_copies_order hk hB hN hN'
  obtain ⟨C, hC⟩ := equation1_3_edges hk hB
  refine IsBigO.of_bound (L⁻¹ + |C| * l * (L⁻¹) ^ 2) ?_
  filter_upwards [hE, hN, hN'.eventually_ge_atTop (2 * l), hlim.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hE hNn hNl hω hn
  set E := mean n (N n) fun G => (copies B G : ℝ) with hEdef
  set ω : ℝ := N n / (n : ℝ) ^ (2 - (k : ℝ) / l) with hωdef
  have hω0 : 0 < ω := by linarith
  have hE0 : 0 ≤ E := mean_nonneg fun _ _ => Nat.cast_nonneg _
  -- `ω ≤ ω^l ≤ E / L`
  have h1 : ω ^ l ≤ L⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hL, mul_comm]; exact hE.1
  have h2 : ω ≤ L⁻¹ * E := (le_self_pow₀ hω hl.ne').trans h1
  -- the sum over `r` in (1.3) is at most `l / ω`
  have h3 : ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N n) ^ r ≤ l * ω⁻¹ := by
    have h4 : (n : ℝ) ^ (2 - (k : ℝ) / l) / N n = ω⁻¹ := (inv_div _ _).symm
    rw [h4]
    calc ∑ r ∈ Icc 1 l, ω⁻¹ ^ r ≤ ∑ r ∈ Icc 1 l, ω⁻¹ := sum_le_sum fun r hr =>
          pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hω)
            (by have := (mem_Icc.1 hr).1; omega)
      _ = l * ω⁻¹ := by simp
  have h5 := (abs_le.1 (hC n (N n) hn hNl hNn)).2
  have h6 := disjointPairs_term_le hB hNl hNn
  rw [order_eq_pow _ hn hl, ← hωdef] at h5
  have h7 : C * ((ω ^ l) ^ 2 * ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N n) ^ r) ≤
      |C| * ((L⁻¹ * E) ^ 2 * (l * ω⁻¹)) := by
    have h8 : 0 ≤ ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N n) ^ r :=
      sum_nonneg fun r _ => by positivity
    calc _ ≤ |C| * ((ω ^ l) ^ 2 * ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N n) ^ r) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ _ := by gcongr
  have h8 : E ≤ L⁻¹ * E * E * ω⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hω0, mul_comm E ω]
    exact mul_le_mul_of_nonneg_right h2 hE0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ E ^ 2 / ω), variance_eq hNn]
  calc mean n (N n) (fun G => (copies B G : ℝ) ^ 2) - E ^ 2
      ≤ E + |C| * ((L⁻¹ * E) ^ 2 * (l * ω⁻¹)) := by linarith
    _ ≤ L⁻¹ * E * E * ω⁻¹ + |C| * ((L⁻¹ * E) ^ 2 * (l * ω⁻¹)) := by linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Section 1** (`eq:1.5:chebyshev`). By the inequality of Chebyshev, the number of subgraphs from
the class differs from its mean by at least half of the mean with probability `O(1 / ω)`. -/
theorem prob_copies_sub_mean {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k)
    (hB : IsBalancedClass l B) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    (fun n => prob n (N n) fun G => 1 / 2 * mean n (N n) (fun G => (copies B G : ℝ)) ≤
      |(copies B G : ℝ) - mean n (N n) fun G => (copies B G : ℝ)|) =O[atTop] fun n =>
      1 / (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) := by
  obtain ⟨L, hL, hE⟩ := mean_copies_order hk hB hN (tendsto_edges_atTop hk hB hlim)
  obtain ⟨C, hC⟩ := (equation1_4 hk hB hN hlim).bound
  refine IsBigO.of_bound (4 * C) ?_
  filter_upwards [hE, hC, hlim.eventually_gt_atTop 0] with n hE hC hω
  set E := mean n (N n) fun G => (copies B G : ℝ)
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE.1
  set ω : ℝ := N n / (n : ℝ) ^ (2 - (k : ℝ) / l)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ E ^ 2 / ω)] at hC
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ 1 / ω)]
  refine (prob_abs_sub_mean_le _ (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine hC.trans_eq ?_
  field_simp
  ring

/-- **(1.5)** (`eq:1.5`). The number of subgraphs from the class is at most half its mean with
probability `O(1 / ω)`. -/
theorem equation1_5 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    (fun n => prob n (N n) fun G =>
      (copies B G : ℝ) ≤ 1 / 2 * mean n (N n) fun G => (copies B G : ℝ)) =O[atTop] fun n =>
      1 / (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)).trans
    (prob_copies_sub_mean hk hB hN hlim)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _),
    abs_of_nonneg (prob_nonneg _)]
  refine prob_mono fun G _ h => ?_
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- `1 / ω → 0` when `ω → ∞`. -/
theorem Section1.tendsto_one_div_order {N : ℕ → ℕ} {e : ℝ}
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ e) atTop atTop) :
    Tendsto (fun n => 1 / (N n / (n : ℝ) ^ e)) atTop (𝓝 0) := by
  simp only [one_div]
  exact hlim.inv_tendsto_atTop

/-- **Section 1** (`eq:1.5:order`). With probability tending to `1`, the number of subgraphs from
the class is of the order of magnitude `ω^l`. -/
theorem copies_order {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    ∃ a b : ℝ, 0 < a ∧ Tendsto (fun n => prob n (N n) fun G =>
      a * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l ≤ copies B G ∧
        copies B G ≤ b * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l) atTop (𝓝 1) := by
  obtain ⟨L, hL, hE⟩ := mean_copies_order hk hB hN (tendsto_edges_atTop hk hB hlim)
  have h0 := tendsto_one_div_order hlim
  have h1 := (equation1_5 hk hB hN hlim).trans_tendsto h0
  have h2 := (prob_copies_sub_mean hk hB hN hlim).trans_tendsto h0
  refine ⟨L / 2, 6 * L, by positivity, ?_⟩
  have h3 : Tendsto (fun n => 1 - ((prob n (N n) fun G =>
      (copies B G : ℝ) ≤ 1 / 2 * mean n (N n) fun G => (copies B G : ℝ)) +
      prob n (N n) fun G => 1 / 2 * mean n (N n) (fun G => (copies B G : ℝ)) ≤
        |(copies B G : ℝ) - mean n (N n) fun G => (copies B G : ℝ)|)) atTop (𝓝 1) := by
    simpa using (h1.add h2).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [hE, hN] with n hE hNn
  refine le_trans (sub_le_sub_left (prob_or_le _ _) 1) ?_
  rw [← prob_not hNn]
  refine prob_mono fun G _ hG => ?_
  push Not at hG
  have h4 := (abs_lt.1 hG.2).2
  exact ⟨by linarith [hG.1, hE.1], by linarith [hE.2]⟩

/-- **Theorem 1** (`thm:1`), the limits (1). Let `k ≥ 2`, and let `𝓑_{k,l}` be a nonempty class of
connected balanced graphs with `k` points and `l` edges. The threshold function of the property that
the random graph contains a subgraph isomorphic with some element of `𝓑_{k,l}` is `n^{2 - k/l}`. -/
theorem theorem1 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    HasThreshold (ContainsSome B) fun n => (n : ℝ) ^ (2 - (k : ℝ) / l) := by
  have hl : 0 < l := by have := hB.le_edges; omega
  refine ⟨fun N hN hlim => ?_, fun N hN hlim => ?_⟩
  · obtain ⟨C, hC⟩ := equation1_1_bigO hk hB
    have h1 : Tendsto (fun n => C * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l) atTop (𝓝 0) := by
      simpa [hl.ne'] using (hlim.pow l).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
    filter_upwards [hN, eventually_gt_atTop 0] with n hNn hn
    rw [← order_eq_pow _ hn hl]
    exact hC n (N n) hn hNn
  · have h1 := (equation1_5 hk hB hN hlim).trans_tendsto (tendsto_one_div_order hlim)
    have h2 := h1.const_sub 1
    rw [sub_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
      (Eventually.of_forall fun n => prob_le_one _)
    filter_upwards [hN] with n hNn
    rw [← prob_not hNn]
    refine prob_mono fun G _ hG => (containsSome_iff_copies_pos B G).2 ?_
    rw [not_le] at hG
    have h3 : (0 : ℝ) ≤ mean n (N n) fun G => (copies B G : ℝ) :=
      mean_nonneg fun _ _ => Nat.cast_nonneg _
    have h4 : (0 : ℝ) < copies B G := lt_of_le_of_lt (by positivity) hG
    exact_mod_cast h4

/-- **Theorem 1** (`thm:1:threshold`). For `k ≥ 3` the function `n^{2 - k/l}` tends monotonically to
infinity, so that it is a threshold function in the sense of the introduction. For `k = 2` it is the
constant `1`. -/
theorem theorem1_isThreshold {B : Set (SimpleGraph (Fin k))} (hk : 3 ≤ k)
    (hB : IsBalancedClass l B) :
    IsThreshold (ContainsSome B) fun n => (n : ℝ) ^ (2 - (k : ℝ) / l) where
  toHasThreshold := theorem1 (by omega) hB
  monotone := fun _ _ h => Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h)
    (hB.exponent_pos hk).le
  tendsto_atTop := (tendsto_rpow_atTop (hB.exponent_pos hk)).comp tendsto_natCast_atTop_atTop

end Erdos1960
