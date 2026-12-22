module

public import Erdos1960.Section5.CycleSets
public import Mathlib.Data.Finset.Sym

/-! # Section 5: the number of short cycles

The number of the cycles of order at most `m`. For the law of large numbers, `m` is of smaller order
than `n^{1/3}`: then a cycle has in general no ear of length at most `m`, two cycles without such
ears have no common edge, and the inequality of Chebyshev applies. For the sieve, `m` is fixed: then
the binomial moments of the number tend to those of a Poisson distribution, because some cycles with
common edges have together more edges than points. -/

@[expose] public section

namespace Erdos1960.ShortCycles

open Finset Filter Topology

variable {n N : ℕ}

/-! ### The probability that given edges are contained -/

/-- The probability that given edges are contained is nonnegative. -/
theorem edgeProb_nonneg (n N m : ℕ) : 0 ≤ edgeProb n N m := by
  unfold edgeProb; split_ifs <;> positivity

/-- The probability is `1` when no edge is prescribed. -/
theorem edgeProb_zero (h : N ≤ n.choose 2) : edgeProb n N 0 = 1 := by
  have : ((n.choose 2).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  simp [edgeProb, this]

/-- One more edge. -/
theorem edgeProb_succ (h : N ≤ n.choose 2) (m : ℕ) : edgeProb n N (m + 1) =
    edgeProb n N m * (((N - m : ℕ) : ℝ) / ((n.choose 2 - m : ℕ) : ℝ)) := by
  rcases Nat.lt_or_ge m N with hm | hm
  · rw [edgeProb, edgeProb, ite_eq_left (by omega : m + 1 ≤ N), ite_eq_left hm.le]
    have key : ((n.choose 2 - m : ℕ) : ℝ) *
        ((n.choose 2 - (m + 1)).choose (N - (m + 1)) : ℝ) =
        ((N - m : ℕ) : ℝ) * ((n.choose 2 - m).choose (N - m) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (n.choose 2 - (m + 1)) (N - (m + 1))
      rw [show n.choose 2 - (m + 1) + 1 = n.choose 2 - m by omega,
        show N - (m + 1) + 1 = N - m by omega] at this
      rw [mul_comm ((N - m : ℕ) : ℝ)]
      exact_mod_cast this
    have h1 : ((n.choose 2 - m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : n.choose 2 - m ≠ 0)
    have h2 : ((n.choose 2).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    field_simp
    linarith
  · rw [edgeProb, ite_eq_right (by omega), Nat.sub_eq_zero_of_le hm]
    simp

private theorem ratio_anti (h : N ≤ n.choose 2) {a b : ℕ} (hab : a ≤ b) :
    ((N - b : ℕ) : ℝ) / ((n.choose 2 - b : ℕ) : ℝ) ≤
      ((N - a : ℕ) : ℝ) / ((n.choose 2 - a : ℕ) : ℝ) := by
  rcases Nat.lt_or_ge b N with hb | hb
  · have h1 : (0 : ℝ) < ((n.choose 2 - b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n.choose 2 - b)
    have h2 : (0 : ℝ) < ((n.choose 2 - a : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n.choose 2 - a)
    rw [div_le_div_iff₀ h1 h2, Nat.cast_sub hb.le, Nat.cast_sub (hb.le.trans h),
      Nat.cast_sub (hab.trans hb.le), Nat.cast_sub ((hab.trans hb.le).trans h)]
    have h3 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h4 : (N : ℝ) ≤ n.choose 2 := by exact_mod_cast h
    nlinarith
  · rw [Nat.sub_eq_zero_of_le hb]
    simp only [Nat.cast_zero, zero_div]
    positivity

/-- The probability that two disjoint sets of edges are both contained is at most the product of the
probabilities of the two sets. -/
theorem edgeProb_add_le (h : N ≤ n.choose 2) (a b : ℕ) :
    edgeProb n N (a + b) ≤ edgeProb n N a * edgeProb n N b := by
  induction b with
  | zero => rw [add_zero, edgeProb_zero h, mul_one]
  | succ b ih =>
    rw [← add_assoc, edgeProb_succ h, edgeProb_succ h, ← mul_assoc]
    exact mul_le_mul ih (ratio_anti h (Nat.le_add_left b a)) (by positivity)
      (mul_nonneg (edgeProb_nonneg _ _ _) (edgeProb_nonneg _ _ _))

/-- The probability that all sets of a family of disjoint sets of edges are contained is at most the
product of their probabilities. -/
theorem edgeProb_sum_le (h : N ≤ n.choose 2) {ι : Type*} (T : Finset ι) (f : ι → ℕ) :
    edgeProb n N (∑ i ∈ T, f i) ≤ ∏ i ∈ T, edgeProb n N (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [edgeProb_zero h]
  | insert i T hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (edgeProb_add_le h _ _).trans
      (mul_le_mul_of_nonneg_left ih (edgeProb_nonneg _ _ _))

private theorem ratio_le (h : N ≤ n.choose 2) (m : ℕ) :
    ((N - m : ℕ) : ℝ) / ((n.choose 2 - m : ℕ) : ℝ) ≤ (N : ℝ) / n.choose 2 := by
  simpa using ratio_anti h (Nat.zero_le m)

/-- The probability `N / binom(n, 2)` of a given edge is at most `1`. -/
theorem div_choose_le_one (h : N ≤ n.choose 2) : (N : ℝ) / n.choose 2 ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- The probability that given edges are contained decreases with their number. -/
theorem edgeProb_anti (h : N ≤ n.choose 2) : Antitone (edgeProb n N) :=
  antitone_nat_of_succ_le fun m => by
    rw [edgeProb_succ h]
    exact mul_le_of_le_one_right (edgeProb_nonneg _ _ _)
      ((ratio_le h m).trans (div_choose_le_one h))

/-- A lower bound for the probability that `t` given edges are contained. -/
theorem pow_le_edgeProb (h : N ≤ n.choose 2) {t : ℕ} (ht : t ≤ N) :
    (((N : ℝ) - t) / n.choose 2) ^ t ≤ edgeProb n N t := by
  have ht' : (0 : ℝ) ≤ (N : ℝ) - t := by rw [sub_nonneg]; exact_mod_cast ht
  have key : ∀ m ≤ t, (((N : ℝ) - t) / n.choose 2) ^ m ≤ edgeProb n N m := by
    intro m hm
    induction m with
    | zero => rw [pow_zero, edgeProb_zero h]
    | succ m ih =>
      rw [pow_succ, edgeProb_succ h]
      refine mul_le_mul (ih (by omega)) ?_ (by positivity) (edgeProb_nonneg _ _ _)
      have h1 : (0 : ℝ) < ((n.choose 2 - m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n.choose 2 - m)
      have h2 : ((n.choose 2 - m : ℕ) : ℝ) ≤ n.choose 2 := by exact_mod_cast Nat.sub_le _ _
      refine div_le_div₀ (Nat.cast_nonneg _) ?_ h1 h2
      rw [Nat.cast_sub (by omega)]
      have : (m : ℝ) ≤ t := by exact_mod_cast (by omega : m ≤ t)
      linarith
  exact key t le_rfl

/-! ### The number of the short cycles -/

/-- The cycles of order at most `m`. -/
noncomputable def cyclesUpTo (n m : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (Icc 3 m).biUnion (cycleSets n)

/-- The cycles of order at most `m` are the cycles with at most `m` edges. -/
theorem mem_cyclesUpTo {m : ℕ} {Z : Finset (Sym2 (Fin n))} :
    Z ∈ cyclesUpTo n m ↔ 3 ≤ #Z ∧ #Z ≤ m ∧ Z ∈ cycleSets n #Z := by
  rw [cyclesUpTo, mem_biUnion]
  constructor
  · rintro ⟨k, hk, hZ⟩
    have := card_of_mem_cycleSets hZ
    subst this
    exact ⟨(mem_Icc.1 hk).1, (mem_Icc.1 hk).2, hZ⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, mem_Icc.2 ⟨h1, h2⟩, h3⟩

open Classical in
/-- The number of the cycles of order at most `m`. -/
theorem sum_cycleCount_eq_card (m : ℕ) (G : SimpleGraph (Fin n)) :
    ∑ k ∈ Icc 3 m, cycleCount k G = #((cyclesUpTo n m).filter fun Z : Finset (Sym2 (Fin n)) =>
      (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
  rw [cyclesUpTo, filter_biUnion, card_biUnion]
  · exact sum_congr rfl fun k hk => cycleCount_eq_card (mem_Icc.1 hk).1 G
  · intro k _ k' _ hkk
    rw [Function.onFun, disjoint_left]
    intro Z hZ hZ'
    exact hkk ((card_of_mem_cycleSets (mem_filter.1 hZ).1).symm.trans
      (card_of_mem_cycleSets (mem_filter.1 hZ').1))

/-- The probability that `Γ_{n,N}` contains a given cycle. -/
theorem prob_subset_of_mem {m : ℕ} {Z : Finset (Sym2 (Fin n))} (hZ : Z ∈ cyclesUpTo n m) :
    prob n N (fun G => (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet) = edgeProb n N #Z :=
  prob_subset_eq_edgeProb (subset_pairs_of_mem_cycleSets (mem_cyclesUpTo.1 hZ).2.2)

/-- The mean number of the cycles of order at most `m`. -/
theorem mean_sum_cycleCount (n N m : ℕ) :
    mean n N (fun G => ((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ)) =
      ∑ Z ∈ cyclesUpTo n m, edgeProb n N #Z := by
  classical
  simp only [sum_cycleCount_eq_card]
  rw [mean_card]
  exact sum_congr rfl fun Z hZ => prob_subset_of_mem hZ

/-! ### Cycles without ears, and the inequality of Chebyshev -/

/-- The graph contains an ear of `Z` of length at most `m`. -/
def HasEar (m : ℕ) (Z : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ l ∈ Icc 1 m, ∃ y : Fin (l + 1) → Fin n, IsEar Z y ∧
    (pathEdges y : Set (Sym2 (Fin n))) ⊆ G.edgeSet

open Classical in
/-- The number of the ears of length `l` of a set of edges with `k` points is at most
`k² n^{l-1}`. -/
private theorem card_isEar_le (Z : Finset (Sym2 (Fin n))) (l : ℕ) :
    #{y : Fin (l + 1 + 1) → Fin n | IsEar Z y} ≤ #(endpoints Z) ^ 2 * n ^ l := by
  let s : Fin (l + 1 + 1) → Finset (Fin n) := fun i =>
    if i = 0 ∨ i = Fin.last (l + 1) then endpoints Z else univ
  calc #{y : Fin (l + 1 + 1) → Fin n | IsEar Z y} ≤ #(Fintype.piFinset s) := by
        refine card_le_card fun y hy => ?_
        have hy := (mem_filter.1 hy).2
        rw [Fintype.mem_piFinset]
        intro i
        simp only [s]
        split_ifs with h
        · rcases h with rfl | rfl
          · exact hy.first
          · exact hy.last
        · exact mem_univ _
    _ = ∏ i, #(s i) := Fintype.card_piFinset _
    _ = #(endpoints Z) ^ 2 * n ^ l := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
        have h0 : s 0 = endpoints Z := by simp [s]
        have h1 : s (Fin.last l).succ = endpoints Z := by simp [s]
        have h2 : ∀ i : Fin l, s i.castSucc.succ = univ := fun i => by
          simp only [s]
          refine ite_eq_right ?_
          rintro (h | h)
          · exact Fin.succ_ne_zero _ h
          · have := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this
            have := i.isLt
            omega
        rw [h0, h1]
        simp only [h2, prod_const, card_univ, Fintype.card_fin]
        ring

/-- The probability that a given cycle of order `k` is contained in `Γ_{n,N}` together with an ear
of length at most `m`. -/
private theorem prob_hasEar_le (hn : 0 < n) (h : N ≤ n.choose 2) {m : ℕ}
    {Z : Finset (Sym2 (Fin n))} (hZ : Z ∈ cyclesUpTo n m) :
    prob n N (fun G => (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ HasEar m Z G) ≤
      edgeProb n N #Z * ((m : ℝ) ^ 2 / n * ∑ l ∈ Icc 1 m, (n * ((N : ℝ) / n.choose 2)) ^ l) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hZm, hZc⟩ := mem_cyclesUpTo.1 hZ
  have hZp := subset_pairs_of_mem_cycleSets hZc
  set q : ℝ := (N : ℝ) / n.choose 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have h1 : ∀ l ∈ Icc 1 m, prob n N (fun G => ∃ y ∈ ({y | IsEar Z y} :
      Finset (Fin (l + 1) → Fin n)), ((Z ∪ pathEdges y : Finset (Sym2 (Fin n))) :
        Set (Sym2 (Fin n))) ⊆ G.edgeSet) ≤ edgeProb n N #Z * ((m : ℝ) ^ 2 / n * (n * q) ^ l) := by
    intro l hl
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by have := (mem_Icc.1 hl).1; omega⟩
    refine (prob_exists_le _ _).trans ?_
    calc ∑ y : Fin (l + 1 + 1) → Fin n with IsEar Z y, prob n N (fun G =>
          ((Z ∪ pathEdges y : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
        ≤ ∑ y : Fin (l + 1 + 1) → Fin n with IsEar Z y, edgeProb n N #Z * q ^ (l + 1) := by
          refine sum_le_sum fun y hy => ?_
          have hy := (mem_filter.1 hy).2
          rw [prob_subset_eq_edgeProb (union_subset hZp hy.subset),
            card_union_of_disjoint hy.disjoint.symm, hy.card]
          exact (edgeProb_add_le h _ _).trans
            (mul_le_mul_of_nonneg_left (edgeProb_le h _) (edgeProb_nonneg _ _ _))
      _ ≤ ((m : ℝ) ^ 2 * n ^ l) * (edgeProb n N #Z * q ^ (l + 1)) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (edgeProb_nonneg _ _ _) (by positivity))
          refine (Nat.cast_le.2 (card_isEar_le Z l)).trans ?_
          rw [card_endpoints_of_mem_cycleSets hZc]
          push_cast
          gcongr
      _ = _ := by
          rw [mul_pow, pow_succ (n : ℝ) l]
          field_simp
  calc prob n N (fun G => (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ HasEar m Z G)
      ≤ prob n N fun G => ∃ l ∈ Icc 1 m, ∃ y ∈ ({y | IsEar Z y} :
          Finset (Fin (l + 1) → Fin n)), ((Z ∪ pathEdges y : Finset (Sym2 (Fin n))) :
            Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
        refine prob_mono fun G _ => ?_
        rintro ⟨hZG, l, hl, y, hy, hyG⟩
        refine ⟨l, hl, y, mem_filter.2 ⟨mem_univ _, hy⟩, ?_⟩
        rw [coe_union]
        exact Set.union_subset hZG hyG
    _ ≤ ∑ l ∈ Icc 1 m, edgeProb n N #Z * ((m : ℝ) ^ 2 / n * (n * q) ^ l) :=
        (prob_exists_le _ _).trans (sum_le_sum h1)
    _ = _ := by rw [← mul_sum, ← mul_sum]

/-- Two different cycles of order at most `m` without ears have no common edge. -/
private theorem disjoint_of_not_hasEar {m : ℕ} {Z Z' : Finset (Sym2 (Fin n))}
    {G : SimpleGraph (Fin n)} (hZ : Z ∈ cyclesUpTo n m) (hZ' : Z' ∈ cyclesUpTo n m)
    (hG : (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hG' : (Z' : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (h : ¬ HasEar m Z G) (h' : ¬ HasEar m Z' G) (hne : Z ≠ Z') : Disjoint Z Z' := by
  have key : ∀ {Z Z'}, Z' ∈ cyclesUpTo n m → (Z' : Set (Sym2 (Fin n))) ⊆ G.edgeSet →
      ¬ HasEar m Z G → ¬ Disjoint Z' Z → Z' ⊆ Z := by
    intro Z Z' hZ' hG' h hd
    by_contra hs
    obtain ⟨-, hm, hc⟩ := mem_cyclesUpTo.1 hZ'
    obtain ⟨l, hl1, hl, y, hy, hyZ⟩ := exists_isEar hc hd hs
    exact h ⟨l, mem_Icc.2 ⟨hl1, hl.trans hm⟩, y, hy, fun e he => hG' (hyZ he)⟩
  by_contra hd
  exact hne ((key hZ hG h' hd).antisymm (key hZ' hG' h fun hd' => hd hd'.symm))

/-- The inequality of Chebyshev for the number of the cycles of order at most `m`: `ε` bounds the
mean number of the ears of a given cycle. -/
theorem prob_abs_sub_mean_short_le (hn : 0 < n) (h : N ≤ n.choose 2) {m : ℕ} {ε μ δ : ℝ}
    (hε : (m : ℝ) ^ 2 / n * ∑ l ∈ Icc 1 m, (n * ((N : ℝ) / n.choose 2)) ^ l ≤ ε)
    (hμ : mean n N (fun G => ((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ)) = μ) (hδ : 0 < δ) :
    prob n N (fun G => δ ≤ |((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ) - μ|) ≤
      2 * (ε * μ) / δ + 4 * (μ + 2 * (ε * μ ^ 2)) / δ ^ 2 := by
  classical
  set C := cyclesUpTo n m with hC
  let X : SimpleGraph (Fin n) → ℝ := fun G => ((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ)
  let S : SimpleGraph (Fin n) → Finset (Finset (Sym2 (Fin n))) := fun G =>
    C.filter fun Z : Finset (Sym2 (Fin n)) =>
      (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ ¬ HasEar m Z G
  let R : SimpleGraph (Fin n) → ℝ := fun G =>
    (#(C.filter fun Z : Finset (Sym2 (Fin n)) =>
      (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ HasEar m Z G) : ℝ)
  let Y : SimpleGraph (Fin n) → ℝ := fun G => (#(S G) : ℝ)
  have hμ' : μ = ∑ Z ∈ C, edgeProb n N #Z := by rw [← hμ, mean_sum_cycleCount]
  have hμ0 : 0 ≤ μ := by rw [hμ']; exact sum_nonneg fun _ _ => edgeProb_nonneg _ _ _
  have hXY : ∀ G, X G = Y G + R G := by
    intro G
    simp only [X, Y, R, S, sum_cycleCount_eq_card]
    rw [← Nat.cast_add, ← filter_filter, ← filter_filter, add_comm,
      card_filter_add_card_filter_not]
  -- the mean number of the cycles with ears
  have hR : mean n N R ≤ ε * μ := by
    have h1 : mean n N R = ∑ Z ∈ C, prob n N fun G =>
        (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ HasEar m Z G := by
      rw [← mean_card]
      exact mean_congr fun G _ => by simp only [R]; congr!
    rw [h1, hμ', mul_sum]
    refine sum_le_sum fun Z hZ => (prob_hasEar_le hn h hZ).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hε (edgeProb_nonneg _ _ _)
  -- the second moment of the number of the other ones
  have hY2 : mean n N (fun G => Y G ^ 2) ≤ μ + μ ^ 2 := by
    let D : Finset (Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n))) :=
      (C ×ˢ C).filter fun q => Disjoint q.1 q.2
    have h1 : ∀ G, Y G ^ 2 ≤ X G + #(D.filter fun q =>
        ((q.1 ∪ q.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
      intro G
      have h2 : #(S G ×ˢ S G) ≤ #((C.filter fun Z : Finset (Sym2 (Fin n)) =>
          (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet).image fun Z => (Z, Z)) + #(D.filter fun q =>
          ((q.1 ∪ q.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
        refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
        obtain ⟨hq1, hq2⟩ := mem_product.1 hq
        obtain ⟨hq1C, hq1G, hq1E⟩ := mem_filter.1 hq1
        obtain ⟨hq2C, hq2G, hq2E⟩ := mem_filter.1 hq2
        rw [mem_union]
        by_cases hqq : q.1 = q.2
        · left
          exact mem_image.2 ⟨q.1, mem_filter.2 ⟨hq1C, hq1G⟩, Prod.ext rfl hqq⟩
        · right
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hq1C, hq2C⟩,
            disjoint_of_not_hasEar hq1C hq2C hq1G hq2G hq1E hq2E hqq⟩, ?_⟩
          rw [coe_union]
          exact Set.union_subset hq1G hq2G
      rw [card_product, card_image_of_injective _ fun a b hab => (Prod.ext_iff.1 hab).1] at h2
      simp only [X, Y, sum_cycleCount_eq_card]
      rw [sq]
      exact_mod_cast h2
    calc mean n N (fun G => Y G ^ 2) ≤ mean n N X + mean n N fun G => (#(D.filter fun q =>
          ((q.1 ∪ q.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) : ℝ) := by
          rw [← mean_add]; exact mean_mono fun G _ => h1 G
      _ ≤ μ + μ ^ 2 := by
          refine add_le_add hμ.le ?_
          rw [mean_card, sq]
          nth_rw 1 [hμ']
          rw [hμ', sum_mul_sum, ← sum_product']
          refine (sum_le_sum fun q hq => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun q _ _ => mul_nonneg (edgeProb_nonneg _ _ _)
              (edgeProb_nonneg _ _ _))
          obtain ⟨hq, hd⟩ := mem_filter.1 hq
          obtain ⟨hq1, hq2⟩ := mem_product.1 hq
          rw [prob_subset_eq_edgeProb (union_subset
            (subset_pairs_of_mem_cycleSets (mem_cyclesUpTo.1 hq1).2.2)
            (subset_pairs_of_mem_cycleSets (mem_cyclesUpTo.1 hq2).2.2)),
            card_union_of_disjoint hd]
          exact edgeProb_add_le h _ _
  have hYm : μ - ε * μ ≤ mean n N Y := by
    have h1 : mean n N X = mean n N Y + mean n N R := by
      rw [← mean_add]; exact mean_congr fun G _ => hXY G
    have h2 : mean n N X = μ := hμ
    linarith
  have hYv : mean n N (fun G => (Y G - μ) ^ 2) ≤ μ + 2 * (ε * μ ^ 2) := by
    have h1 : mean n N (fun G => (Y G - μ) ^ 2) =
        mean n N (fun G => Y G ^ 2) - 2 * μ * mean n N Y + μ ^ 2 := by
      have : mean n N (fun G => (Y G - μ) ^ 2) =
          mean n N fun G => (Y G ^ 2 - 2 * μ * Y G) + μ ^ 2 := mean_congr fun G _ => by ring
      rw [this, mean_add, mean_sub, mean_const_mul, mean_const h]
    have h2 : 2 * μ * (μ - ε * μ) ≤ 2 * μ * mean n N Y := by gcongr
    rw [h1]
    linarith
  calc prob n N (fun G => δ ≤ |X G - μ|)
      ≤ prob n N (fun G => δ / 2 ≤ R G) + prob n N fun G => (δ / 2) ^ 2 ≤ (Y G - μ) ^ 2 := by
        refine (prob_mono fun G _ hG => ?_).trans (prob_or_le _ _)
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2⟩ := hcon
        have h3 := abs_lt_of_sq_lt_sq h2 (by positivity)
        have hR0 : 0 ≤ R G := Nat.cast_nonneg _
        rw [hXY] at hG
        have h4 : |Y G + R G - μ| ≤ |Y G - μ| + R G := by
          rw [show Y G + R G - μ = (Y G - μ) + R G by ring]
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hR0])
        linarith
    _ ≤ mean n N R / (δ / 2) + mean n N (fun G => (Y G - μ) ^ 2) / (δ / 2) ^ 2 :=
        add_le_add (prob_le_mean_div (fun G _ => Nat.cast_nonneg _) (by positivity))
          (prob_le_mean_div (fun G _ => sq_nonneg _) (by positivity))
    _ ≤ ε * μ / (δ / 2) + (μ + 2 * (ε * μ ^ 2)) / (δ / 2) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

end Erdos1960.ShortCycles
