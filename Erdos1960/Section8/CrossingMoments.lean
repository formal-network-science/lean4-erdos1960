module

public import Erdos1960.Section8.CrossingOverlap

/-! # Section 8: the number of the cycles with three given diagonals

The mean and the second moment of the number of the cycles of order `k` in `Γ_{n,N}` with three
diagonals from a given class of triples, and the inequality of Chebyshev. A cycle is counted once
for each choice of its first point and of its direction, that is, `2 k` times. -/

@[expose] public section

namespace Erdos1960.CrossingCount

open Finset

variable {n N k g : ℕ} [NeZero k]

/-! ### The edges -/

/-- The diagonals of a crossing triple with long arcs are different, and they are diagonals. -/
theorem longTriples_subset (hg : 2 ≤ g) : longTriples k g ⊆ diagonalTriples k := by
  intro D hD
  obtain ⟨i, hi, rfl⟩ := mem_longTriples.1 hD
  have h01 := hi.arc 0
  have h12 := hi.arc 1
  have h23 := hi.arc 2
  have h34 := hi.arc 3
  have h45 := hi.arc 4
  have h50 := hi.last
  change (i 0 : ℕ) + g ≤ i 1 at h01
  change (i 1 : ℕ) + g ≤ i 2 at h12
  change (i 2 : ℕ) + g ≤ i 3 at h23
  change (i 3 : ℕ) + g ≤ i 4 at h34
  change (i 4 : ℕ) + g ≤ i 5 at h45
  -- a pair of points at a distance of at least `2` on both sides is a diagonal
  have key : ∀ a b : Fin k, (a : ℕ) + 2 ≤ b → (b : ℕ) + 2 ≤ a + k →
      s(a, b) ∈ pairs k \ cycleEdges id := by
    intro a b h1 h2
    have hval : ∀ j : Fin k, ((j + 1 : Fin k) : ℕ) = j + 1 ∨ ((j : ℕ) + 1 = k ∧
        ((j + 1 : Fin k) : ℕ) = 0) := by
      intro j
      have hb := b.isLt
      have h3 : ((1 : Fin k) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h3]
      rcases Nat.lt_or_ge ((j : ℕ) + 1) k with h | h
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · have h4 : (j : ℕ) + 1 = k := by have := j.isLt; omega
        exact Or.inr ⟨h4, by rw [h4, Nat.mod_self]⟩
    rw [mem_sdiff, mem_pairs, Sym2.mk_isDiag_iff, mem_cycleEdges]
    refine ⟨fun h => by rw [h] at h1; omega, ?_⟩
    rintro ⟨j, hj⟩
    rcases Sym2.eq_iff.1 hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [id] at h3 h4 <;>
      have h5 := congrArg Fin.val h3 <;> have h6 := congrArg Fin.val h4 <;>
      rcases hval j with h7 | ⟨h7, h8⟩ <;> omega
  have hne : ∀ a b c d : Fin k, (a : ℕ) < c → (a : ℕ) < d → s(a, b) ≠ s(c, d) := by
    intro a b c d h1 h2 h
    rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 h2 <;> omega
  rw [diagonalTriples, mem_powersetCard, crossingTriple]
  constructor
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact key _ _ (by omega) (by omega)
  · rw [card_insert_of_notMem, card_pair (hne _ _ _ _ (by omega) (by omega))]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (by omega) (by omega), hne _ _ _ _ (by omega) (by omega)⟩

/-- A cycle of order `k` and three diagonals have together `k + 3` edges. -/
theorem card_shapeEdges {α : Type*} [DecidableEq α] (hk : 3 ≤ k) {f : Fin k → α}
    (hf : Function.Injective f) {D : Finset (Sym2 (Fin k))} (hD : D ∈ diagonalTriples k) :
    #(shapeEdges f D) = k + 3 := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hD
  rw [shapeEdges, card_image_of_injective _ (Sym2.map.injective hf), card_union_of_disjoint,
    card_cycleEdges hk Function.injective_id, h2]
  exact disjoint_left.2 fun e he he' => (mem_sdiff.1 (h1 he')).2 he

theorem shapeEdges_subset_pairs (hk : 3 ≤ k) {f : Fin k → Fin n} (hf : Function.Injective f)
    {D : Finset (Sym2 (Fin k))} (hD : D ∈ diagonalTriples k) : shapeEdges f D ⊆ pairs n := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := mem_image.1 he'
  have h : e ∈ pairs k := by
    rcases mem_union.1 he with he | he
    · exact cycleEdges_subset_pairs hk Function.injective_id he
    · exact (mem_sdiff.1 ((mem_powersetCard.1 hD).1 he)).1
  rw [mem_pairs] at h ⊢
  rwa [Sym2.isDiag_map hf]

/-! ### The mean -/

open Classical in
/-- The number of the cycles of order `k` in `G` with three diagonals from the class `𝒟`, each
counted with the choices of its first point and of its direction. -/
noncomputable def shapeCount (𝒟 : Finset (Finset (Sym2 (Fin k)))) (G : SimpleGraph (Fin n)) : ℕ :=
  #{z ∈ (univ : Finset (Fin k ↪ Fin n)) ×ˢ 𝒟 |
    (shapeEdges z.1 z.2 : Set (Sym2 (Fin n))) ⊆ G.edgeSet}

/-- If the number is not `0`, one of these cycles is contained in `G` with its diagonals. -/
theorem exists_of_shapeCount_ne_zero {𝒟 : Finset (Finset (Sym2 (Fin k)))} {G : SimpleGraph (Fin n)}
    (h : shapeCount 𝒟 G ≠ 0) : ∃ f : Fin k ↪ Fin n, ∃ D ∈ 𝒟,
      (shapeEdges f D : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
  classical
  obtain ⟨⟨f, D⟩, hz⟩ := card_ne_zero.1 h
  exact ⟨f, D, (mem_product.1 (mem_filter.1 hz).1).2, (mem_filter.1 hz).2⟩

/-- The mean number of the cycles of order `k` with three diagonals from a class of triples is
proportional to the number of the triples. For the class of all triples of diagonals this is `2 k`
times `½ binom(n, k) (k - 1)! binom(k (k - 3) / 2, 3)` times the probability that `k + 3` given
edges are present, as in (8.3). -/
theorem mean_shapeCount (hk : 3 ≤ k) {𝒟 : Finset (Finset (Sym2 (Fin k)))}
    (h𝒟 : 𝒟 ⊆ diagonalTriples k) :
    mean n N (fun G => (shapeCount 𝒟 G : ℝ)) =
      #𝒟 * (n.descFactorial k * edgeProb n N (k + 3)) := by
  have h := mean_card (n := n) (N := N) ((univ : Finset (Fin k ↪ Fin n)) ×ˢ 𝒟)
    (fun z G => (shapeEdges z.1 z.2 : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
  refine (Eq.trans ?_ h).trans ?_
  · exact mean_congr fun G _ => by rw [shapeCount]
  · rw [sum_congr rfl (g := fun _ => edgeProb n N (k + 3)) fun z hz => ?_, sum_const, card_product,
      card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    · push_cast; ring
    · have hz := h𝒟 (mem_product.1 hz).2
      rw [prob_subset_eq_edgeProb (shapeEdges_subset_pairs hk z.1.injective hz),
        card_shapeEdges hk z.1.injective hz]

/-! ### The second moment -/

open Classical in
/-- The mean of the square of the number of the cycles. -/
theorem mean_shapeCount_sq_le (hk : 3 ≤ k) {𝒟 : Finset (Finset (Sym2 (Fin k)))}
    (h𝒟 : 𝒟 ⊆ diagonalTriples k) (h : N ≤ n.choose 2) (hN : 0 < N) {S : ℝ}
    (hS : ∀ f : Fin k ↪ Fin n, ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, ∑ x : Fin k ↪ Fin n,
      ((n.choose 2 : ℝ) / N) ^ #(shapeEdges f D ∩ shapeEdges x D') ≤ S) :
    mean n N (fun G => (shapeCount 𝒟 G : ℝ) ^ 2) ≤
      (((N : ℝ) / n.choose 2) ^ (k + 3) * #𝒟) ^ 2 * (n.descFactorial k * S) := by
  set p : ℝ := (N : ℝ) / n.choose 2 with hp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hM' : (0 : ℝ) < n.choose 2 := by exact_mod_cast hN.trans_le h
  have hp0 : 0 < p := by positivity
  have hq : (n.choose 2 : ℝ) / N = p⁻¹ := by rw [hp, inv_div]
  rw [hq] at hS
  set Z := (univ : Finset (Fin k ↪ Fin n)) ×ˢ 𝒟 with hZ
  have h1 : mean n N (fun G => (shapeCount 𝒟 G : ℝ) ^ 2) = ∑ z ∈ Z, ∑ z' ∈ Z, prob n N fun G =>
      ((shapeEdges z.1 z.2 ∪ shapeEdges z'.1 z'.2 : Finset _) : Set (Sym2 (Fin n))) ⊆
        G.edgeSet := by
    simp only [prob_eq_mean]
    simp only [← mean_sum]
    refine mean_congr fun G _ => ?_
    rw [shapeCount, ← sum_boole, sq, sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
    rw [coe_union, Set.union_subset_iff]
    by_cases h3 : (shapeEdges z.1 z.2 : Set (Sym2 (Fin n))) ⊆ G.edgeSet <;>
      by_cases h4 : (shapeEdges z'.1 z'.2 : Set (Sym2 (Fin n))) ⊆ G.edgeSet <;> simp [h3, h4]
  have h2 : ∀ z ∈ Z, ∀ z' ∈ Z, prob n N (fun G =>
      ((shapeEdges z.1 z.2 ∪ shapeEdges z'.1 z'.2 : Finset _) : Set (Sym2 (Fin n))) ⊆
        G.edgeSet) ≤ (p ^ (k + 3)) ^ 2 * p⁻¹ ^ #(shapeEdges z.1 z.2 ∩ shapeEdges z'.1 z'.2) := by
    intro z hz z' hz'
    have hz := h𝒟 (mem_product.1 hz).2
    have hz' := h𝒟 (mem_product.1 hz').2
    refine (prob_subset_le (union_subset (shapeEdges_subset_pairs hk z.1.injective hz)
      (shapeEdges_subset_pairs hk z'.1.injective hz')) h).trans (le_of_eq ?_)
    have h3 := card_union_add_card_inter (shapeEdges z.1 z.2) (shapeEdges z'.1 z'.2)
    rw [card_shapeEdges hk z.1.injective hz, card_shapeEdges hk z'.1.injective hz'] at h3
    rw [← hp, inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add, h3, ← pow_mul]
    ring_nf
  rw [h1]
  calc _ ≤ ∑ z ∈ Z, ∑ z' ∈ Z,
        (p ^ (k + 3)) ^ 2 * p⁻¹ ^ #(shapeEdges z.1 z.2 ∩ shapeEdges z'.1 z'.2) :=
        sum_le_sum fun z hz => sum_le_sum fun z' hz' => h2 z hz z' hz'
    _ = (p ^ (k + 3)) ^ 2 * ∑ z ∈ Z, ∑ D' ∈ 𝒟, ∑ x : Fin k ↪ Fin n,
        p⁻¹ ^ #(shapeEdges z.1 z.2 ∩ shapeEdges x D') := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [← mul_sum, hZ, sum_product_right]
    _ ≤ (p ^ (k + 3)) ^ 2 * ∑ _z ∈ Z, ∑ _D' ∈ 𝒟, S := by
        gcongr with z hz D' hD'
        exact hS z.1 z.2 (mem_product.1 hz).2 D' hD'
    _ = _ := by
        rw [sum_const, sum_const, hZ, card_product, card_univ, Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

/-- The inequality of Chebyshev for the number of the cycles: `ε` bounds the influence of the common
edges on the second moment. -/
theorem prob_shapeCount_eq_zero_le (hk : 3 ≤ k) {𝒟 : Finset (Finset (Sym2 (Fin k)))}
    (h𝒟 : 𝒟 ⊆ diagonalTriples k) (h : N ≤ n.choose 2)
    (hμ : 0 < mean n N fun G => (shapeCount 𝒟 G : ℝ)) {ε : ℝ}
    (hε : ∀ f : Fin k ↪ Fin n, ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, ∑ x : Fin k ↪ Fin n,
      ((n.choose 2 : ℝ) / N) ^ #(shapeEdges f D ∩ shapeEdges x D') ≤
        (1 + ε) * n.descFactorial k) :
    prob n N (fun G => shapeCount 𝒟 G = 0) ≤
      (((N : ℝ) / n.choose 2) ^ (k + 3) / edgeProb n N (k + 3)) ^ 2 * (1 + ε) - 1 := by
  have h1 := prob_eq_zero_le (n := n) (N := N) (shapeCount 𝒟) hμ
  refine h1.trans ?_
  rw [variance_eq h, sub_div, div_self (pow_pos hμ 2).ne']
  refine sub_le_sub_right ?_ 1
  rw [mean_shapeCount hk h𝒟] at hμ ⊢
  have hd0 : (#𝒟 : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hμ; exact hμ.false
  have hn0 : (n.descFactorial k : ℝ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, mul_zero] at hμ; exact hμ.false
  have he0 : edgeProb n N (k + 3) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, mul_zero] at hμ; exact hμ.false
  have hN0 : 0 < N := by
    by_contra hN
    exact he0 (by rw [edgeProb, ite_eq_right (by omega)])
  rw [div_le_iff₀ (pow_pos hμ 2)]
  refine (mean_shapeCount_sq_le hk h𝒟 h hN0 hε).trans (le_of_eq ?_)
  field_simp

end Erdos1960.CrossingCount
