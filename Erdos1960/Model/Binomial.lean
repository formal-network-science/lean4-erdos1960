module

public import Erdos1960.Model.Prob
public import Mathlib.RingTheory.Polynomial.Bernstein

/-! # Random subsets with independent elements

Two random subsets of a finite set `D`: a set of `N` elements, all of them equally probable, and a
set that contains each element independently with the probability `p`. The second is a mixture of
the first ones, so that the mean value of a function that is monotone in the set passes from the
second to the first. With `D` the set of the pairs of `n` points, the first is the set of the edges
of `Γ_{n,N}`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {α : Type*}

/-- The mean value of `f` over the subsets of `D` with `N` elements. -/
noncomputable def subsetMean (D : Finset α) (N : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ S ∈ D.powersetCard N, f S) / (#D).choose N

/-- The mean value of `f` for the random subset of `D` that contains each element independently with
the probability `p`. -/
noncomputable def binMean (p : ℝ) (D : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ D.powerset, p ^ #S * (1 - p) ^ (#D - #S) * f S

/-! ### Sets with a given number of elements -/

/-- The mean value of a nonnegative function is nonnegative. -/
theorem subsetMean_nonneg {D : Finset α} {N : ℕ} {f : Finset α → ℝ} (h : ∀ S ⊆ D, 0 ≤ f S) :
    0 ≤ subsetMean D N f :=
  div_nonneg (sum_nonneg fun S hS => h S (mem_powersetCard.1 hS).1) (Nat.cast_nonneg _)

/-- The mean value of `-f`. -/
theorem subsetMean_neg (D : Finset α) (N : ℕ) (f : Finset α → ℝ) :
    subsetMean D N (fun S => -f S) = -subsetMean D N f := by
  simp only [subsetMean, sum_neg_distrib, neg_div]

/-- The mean value of a function that is monotone in the set increases with the number of the
elements: one more element. -/
theorem subsetMean_le_succ {D : Finset α} {j : ℕ} (hj : j + 1 ≤ #D) {f : Finset α → ℝ}
    (hf : ∀ S T, S ⊆ T → T ⊆ D → f S ≤ f T) : subsetMean D j f ≤ subsetMean D (j + 1) f := by
  classical
  have key : ((#D - j : ℕ) : ℝ) * ∑ S ∈ D.powersetCard j, f S ≤
      ((j + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (j + 1), f T := by
    have h1 : ((#D - j : ℕ) : ℝ) * ∑ S ∈ D.powersetCard j, f S =
        ∑ S ∈ D.powersetCard j, ∑ T ∈ D.powersetCard (j + 1) with S ⊆ T, f S := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨hSD, hSc⟩ := mem_powersetCard.1 hS
      rw [sum_const, nsmul_eq_mul]
      congr 2
      rw [← hSc, ← card_sdiff_of_subset hSD]
      refine card_nbij (fun x => insert x S) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hxS⟩ := mem_sdiff.1 hx
        simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
        exact ⟨⟨insert_subset hx hSD, by rw [card_insert_of_notMem hxS]⟩, subset_insert _ _⟩
      · intro x hx y hy hxy
        have hxS := (mem_sdiff.1 hx).2
        have : x ∈ insert y S := by
          have h : insert x S = insert y S := hxy
          rw [← h]; exact mem_insert_self _ _
        exact (mem_insert.1 this).resolve_right hxS
      · intro T hT
        simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hT
        obtain ⟨⟨hTD, hTc⟩, hST⟩ := hT
        have : #(T \ S) = 1 := by rw [card_sdiff_of_subset hST]; omega
        obtain ⟨x, hx⟩ := card_eq_one.1 this
        have hxm : x ∈ T \ S := by rw [hx]; exact mem_singleton_self x
        refine ⟨x, ?_, ?_⟩
        · exact mem_coe.2 (mem_sdiff.2 ⟨hTD (mem_sdiff.1 hxm).1, (mem_sdiff.1 hxm).2⟩)
        · change insert x S = T
          rw [insert_eq, ← hx, sdiff_union_of_subset hST]
    have h2 : ((j + 1 : ℕ) : ℝ) * ∑ T ∈ D.powersetCard (j + 1), f T =
        ∑ T ∈ D.powersetCard (j + 1), ∑ S ∈ D.powersetCard j with S ⊆ T, f T := by
      rw [mul_sum]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hTD, hTc⟩ := mem_powersetCard.1 hT
      rw [sum_const, nsmul_eq_mul]
      congr 2
      have : {S ∈ D.powersetCard j | S ⊆ T} = T.powersetCard j := by
        ext S
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hTD, h.2⟩, h.1⟩⟩
      rw [this, card_powersetCard, hTc, Nat.choose_succ_self_right]
    rw [h1, h2]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun T hT => sum_le_sum fun S _ => ?_
    split_ifs with h
    · exact hf S T h (mem_powersetCard.1 hT).1
    · exact le_rfl
  have hc : (((#D).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      ((#D).choose j : ℝ) * ((#D - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq _ _
  have h1 : (0 : ℝ) < (#D).choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < (#D).choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  have h3 : (0 : ℝ) < ((#D - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < #D - j)
  rw [subsetMean, subsetMean, div_le_div_iff₀ h1 h2]
  refine le_of_mul_le_mul_left ?_ h3
  calc ((#D - j : ℕ) : ℝ) * ((∑ S ∈ D.powersetCard j, f S) * (#D).choose (j + 1))
      = ((#D - j : ℕ) : ℝ) * (∑ S ∈ D.powersetCard j, f S) * (#D).choose (j + 1) := by ring
    _ ≤ ((j + 1 : ℕ) : ℝ) * (∑ T ∈ D.powersetCard (j + 1), f T) * (#D).choose (j + 1) := by
        gcongr
    _ = (((#D).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
          ∑ T ∈ D.powersetCard (j + 1), f T := by ring
    _ = _ := by rw [hc]; ring

/-- The mean value of a function that is monotone in the set increases with the number of the
elements. -/
theorem subsetMean_mono {D : Finset α} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ #D) {f : Finset α → ℝ}
    (hf : ∀ S T, S ⊆ T → T ⊆ D → f S ≤ f T) : subsetMean D i f ≤ subsetMean D j f := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (subsetMean_le_succ hj hf)

/-- The mean value of a function that is antitone in the set decreases with the number of the
elements. -/
theorem subsetMean_anti {D : Finset α} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ #D) {f : Finset α → ℝ}
    (hf : ∀ S T, S ⊆ T → T ⊆ D → f T ≤ f S) : subsetMean D j f ≤ subsetMean D i f := by
  have := subsetMean_mono hij hj (f := fun S => -f S) fun S T h hT => neg_le_neg (hf S T h hT)
  rw [subsetMean_neg, subsetMean_neg] at this
  linarith

/-- When the set `Z` is contained in the random set of `N` elements, the other elements are a random
set of `N - #Z` of the elements that are not in `Z`. -/
theorem subsetMean_ite [DecidableEq α] {D Z : Finset α} {N : ℕ} (hZ : Z ⊆ D) (hN : #Z ≤ N)
    (hND : N ≤ #D) (f : Finset α → ℝ) : subsetMean D N (fun S => if Z ⊆ S then f S else 0) =
      ((#D - #Z).choose (N - #Z) : ℝ) / (#D).choose N *
        subsetMean (D \ Z) (N - #Z) fun S => f (S ∪ Z) := by
  have hc : #(D \ Z) = #D - #Z := card_sdiff_of_subset hZ
  have hpos : (0 : ℝ) < (#D - #Z).choose (N - #Z) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have key : ∑ S ∈ D.powersetCard N, (if Z ⊆ S then f S else 0) =
      ∑ S ∈ (D \ Z).powersetCard (N - #Z), f (S ∪ Z) := by
    rw [← sum_filter]
    refine sum_nbij' (fun S => S \ Z) (fun S => S ∪ Z) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      exact ⟨sdiff_subset_sdiff hS.1.1 subset_rfl, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      have hd : Disjoint S Z := disjoint_of_subset_left hS.1 sdiff_disjoint
      refine ⟨⟨union_subset (hS.1.trans sdiff_subset) hZ, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hd, hS.2]
      omega
    · intro S hS
      exact sdiff_union_of_subset (mem_filter.1 hS).2
    · intro S hS
      have hd : Disjoint S Z := disjoint_of_subset_left (mem_powersetCard.1 hS).1 sdiff_disjoint
      exact union_sdiff_cancel_right hd
    · intro S hS
      simp only [sdiff_union_of_subset (mem_filter.1 hS).2]
  rw [subsetMean, subsetMean, key, hc]
  field_simp

/-! ### Sets with independent elements -/

section binMean

variable {p : ℝ} {D : Finset α}

/-- The mean value depends only on the values at the subsets of `D`. -/
theorem binMean_congr {f g : Finset α → ℝ} (h : ∀ S ⊆ D, f S = g S) :
    binMean p D f = binMean p D g :=
  sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)]

/-- The mean value of a sum. -/
theorem binMean_sum {ι : Type*} (s : Finset ι) (f : ι → Finset α → ℝ) :
    binMean p D (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, binMean p D (f i) := by
  simp only [binMean, mul_sum]
  exact sum_comm

/-- The mean value of a constant. -/
theorem binMean_const (c : ℝ) : binMean p D (fun _ => c) = c := by
  rw [binMean, ← sum_mul, sum_pow_mul_eq_add_pow]
  simp

/-- The random subset with independent elements, by the number of its elements. -/
theorem binMean_eq_sum (f : Finset α → ℝ) : binMean p D f =
    ∑ j ∈ range (#D + 1), ((#D).choose j * p ^ j * (1 - p) ^ (#D - j)) * subsetMean D j f := by
  rw [binMean, sum_powerset]
  refine sum_congr rfl fun j hj => ?_
  have h : (0 : ℝ) < (#D).choose j := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [subsetMean, sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2], ← mul_sum]
  field_simp

/-- The variance of the number of the elements. -/
theorem sum_sq_mul_binomial (m : ℕ) (p : ℝ) :
    ∑ j ∈ range (m + 1), (m * p - j) ^ 2 * (m.choose j * p ^ j * (1 - p) ^ (m - j)) =
      m * p * (1 - p) := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance (R := ℝ) m)
  simpa [bernsteinPolynomial, Polynomial.eval_finsetSum] using this

/-- The probabilities of the binomial distribution have the sum `1`. -/
theorem sum_binomial (m : ℕ) (p : ℝ) :
    ∑ j ∈ range (m + 1), (m.choose j * p ^ j * (1 - p) ^ (m - j) : ℝ) = 1 := by
  have := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at this
  exact (sum_congr rfl fun j _ => by ring).trans this.symm

/-- Chebyshev's inequality for the number of the elements: a set `J` of numbers that are at a
distance of at least `d` from the mean value has probability at most `1/2`, if `2 m p ≤ d²`. -/
theorem sum_binomial_filter_ge {m : ℕ} {p d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (h : 2 * (m * p) ≤ d ^ 2) (J : ℕ → Prop) [DecidablePred J]
    (hJ : ∀ j, ¬ J j → d ≤ |m * p - j|) :
    1 / 2 ≤ ∑ j ∈ range (m + 1) with J j, (m.choose j * p ^ j * (1 - p) ^ (m - j) : ℝ) := by
  set w : ℕ → ℝ := fun j => m.choose j * p ^ j * (1 - p) ^ (m - j)
  have hw : ∀ j, 0 ≤ w j := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.2 hp1) _)
  have h1 : ∑ j ∈ range (m + 1) with J j, w j + ∑ j ∈ range (m + 1) with ¬ J j, w j = 1 := by
    rw [sum_filter_add_sum_filter_not]; exact sum_binomial m p
  have h2 : d ^ 2 * ∑ j ∈ range (m + 1) with ¬ J j, w j ≤ m * p * (1 - p) := by
    rw [← sum_sq_mul_binomial, mul_sum, sum_filter]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : J j
    · rw [ite_eq_right (not_not.2 hj)]
      exact mul_nonneg (sq_nonneg _) (hw j)
    · rw [ite_eq_left hj]
      refine mul_le_mul_of_nonneg_right ?_ (hw j)
      rw [← sq_abs (m * p - j : ℝ)]
      exact pow_le_pow_left₀ hd.le (hJ j hj) 2
  have hd2 : 0 < d ^ 2 := by positivity
  have h3 : ∑ j ∈ range (m + 1) with ¬ J j, w j ≤ 1 / 2 := by
    have h4 : (m : ℝ) * p * (1 - p) ≤ m * p := by
      have : 0 ≤ (m : ℝ) * p := by positivity
      nlinarith
    refine le_of_mul_le_mul_left ?_ hd2
    linarith
  linarith

/-- The mean value of a function that is monotone in the set, over the sets with `N` elements, is
at most twice the mean value for independent elements, if their mean number is a little larger than
`N`. -/
theorem subsetMean_le_two_mul_binMean {N : ℕ} {d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d)
    (h : 2 * (#D * p) ≤ d ^ 2) (hN : N + d ≤ #D * p) {f : Finset α → ℝ} (h0 : ∀ S ⊆ D, 0 ≤ f S)
    (hf : ∀ S T, S ⊆ T → T ⊆ D → f S ≤ f T) : subsetMean D N f ≤ 2 * binMean p D f := by
  classical
  have key := sum_binomial_filter_ge hp hp1 hd h (fun j => N ≤ j) fun j hj => by
    have : (j : ℝ) ≤ N := by exact_mod_cast (not_le.1 hj).le
    exact le_trans (by linarith) (le_abs_self _)
  have hw : ∀ j, 0 ≤ ((#D).choose j * p ^ j * (1 - p) ^ (#D - j) : ℝ) := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.2 hp1) _)
  have h1 : (1 / 2) * subsetMean D N f ≤ binMean p D f := by
    refine (mul_le_mul_of_nonneg_right key (subsetMean_nonneg h0)).trans ?_
    rw [binMean_eq_sum, sum_mul, sum_filter]
    refine sum_le_sum fun j hj => ?_
    split_ifs with hNj
    · exact mul_le_mul_of_nonneg_left
        (subsetMean_mono hNj (Nat.lt_succ_iff.1 (mem_range.1 hj)) hf) (hw j)
    · exact mul_nonneg (hw j) (subsetMean_nonneg h0)
  linarith

/-- The mean value of a function that is antitone in the set, over the sets with `N` elements, is
at most twice the mean value for independent elements, if their mean number is a little smaller than
`N`. -/
theorem subsetMean_le_two_mul_binMean_of_anti {N : ℕ} {d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 < d) (h : 2 * (#D * p) ≤ d ^ 2) (hN : #D * p + d ≤ N) (hND : N ≤ #D)
    {f : Finset α → ℝ} (h0 : ∀ S ⊆ D, 0 ≤ f S) (hf : ∀ S T, S ⊆ T → T ⊆ D → f T ≤ f S) :
    subsetMean D N f ≤ 2 * binMean p D f := by
  classical
  have key := sum_binomial_filter_ge hp hp1 hd h (fun j => j ≤ N) fun j hj => by
    have : (N : ℝ) ≤ j := by exact_mod_cast (not_le.1 hj).le
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hw : ∀ j, 0 ≤ ((#D).choose j * p ^ j * (1 - p) ^ (#D - j) : ℝ) := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.2 hp1) _)
  have h1 : (1 / 2) * subsetMean D N f ≤ binMean p D f := by
    refine (mul_le_mul_of_nonneg_right key (subsetMean_nonneg h0)).trans ?_
    rw [binMean_eq_sum, sum_mul, sum_filter]
    refine sum_le_sum fun j hj => ?_
    split_ifs with hNj
    · exact mul_le_mul_of_nonneg_left (subsetMean_anti hNj hND hf) (hw j)
    · exact mul_nonneg (hw j) (subsetMean_nonneg h0)
  linarith

/-- The elements in a subset `E` of `D` are independent of the other ones. -/
theorem binMean_split [DecidableEq α] {E : Finset α} (hE : E ⊆ D) (f : Finset α → ℝ) :
    binMean p D f = ∑ B ∈ E.powerset, p ^ #B * (1 - p) ^ (#E - #B) *
      binMean p (D \ E) fun S => f (S ∪ B) := by
  simp only [binMean, mul_sum]
  rw [← sum_product']
  refine sum_nbij' (fun S => (S ∩ E, S \ E)) (fun q => q.2 ∪ q.1) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_product, mem_powerset] at hS ⊢
    exact ⟨inter_subset_right, sdiff_subset_sdiff hS subset_rfl⟩
  · rintro ⟨B, S⟩ hq
    simp only [mem_product, mem_powerset] at hq ⊢
    exact union_subset (hq.2.trans sdiff_subset) (hq.1.trans hE)
  · intro S _
    ext e
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨B, S⟩ hq
    simp only [mem_product, mem_powerset] at hq
    have hS : ∀ e ∈ S, e ∉ E := fun e he => (mem_sdiff.1 (hq.2 he)).2
    refine Prod.ext ?_ ?_
    · ext e
      simp only [mem_union, mem_inter]
      exact ⟨fun h => h.1.resolve_left fun h' => hS e h' h.2, fun h => ⟨Or.inr h, hq.1 h⟩⟩
    · ext e
      simp only [mem_union, mem_sdiff]
      exact ⟨fun h => h.1.resolve_right fun h' => h.2 (hq.1 h'), fun h => ⟨Or.inl h, hS e h⟩⟩
  · intro S hS
    rw [mem_powerset] at hS
    have h1 : #S = #(S ∩ E) + #(S \ E) := (card_inter_add_card_sdiff S E).symm
    have h2 : #(S ∩ E) ≤ #E := card_le_card inter_subset_right
    have h3 : #(S \ E) ≤ #(D \ E) := card_le_card (sdiff_subset_sdiff hS subset_rfl)
    have h4 : #D = #E + #(D \ E) := by rw [card_sdiff_of_subset hE]; have := card_le_card hE; omega
    have h5 : #D - #S = (#E - #(S ∩ E)) + (#(D \ E) - #(S \ E)) := by omega
    have h6 : S \ E ∪ S ∩ E = S := by
      ext e
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    simp only [h6]
    rw [h5, h1, pow_add, pow_add]
    ring

end binMean

/-! ### The random graph -/

variable {n N : ℕ}

/-- A mean value for `Γ_{n,N}` is a mean value over the sets of `N` pairs. -/
theorem mean_eq_subsetMean (X : SimpleGraph (Fin n) → ℝ) :
    mean n N X = subsetMean (pairs n) N fun S => X (SimpleGraph.fromEdgeSet (S : Set _)) := by
  classical
  have hdiag : ∀ S ⊆ pairs n, (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeSet = S := by
    intro S hS
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Sym2.mem_diagSet, and_iff_left_iff_imp]
    exact fun he => mem_pairs.1 (hS he)
  rw [mean, subsetMean, card_graphs, card_pairs]
  congr 1
  refine sum_nbij' (fun G => G.edgeFinset) (fun S => SimpleGraph.fromEdgeSet (S : Set _))
    ?_ ?_ ?_ ?_ ?_
  · intro G hG
    rw [mem_powersetCard]
    refine ⟨fun e he => edgeSet_subset_pairs G (SimpleGraph.mem_edgeFinset.1 he), ?_⟩
    rw [← mem_graphs.1 hG, Set.ncard_eq_toFinset_card']
    rfl
  · intro S hS
    rw [mem_powersetCard] at hS
    rw [mem_graphs, hdiag S hS.1, Set.ncard_coe_finset, hS.2]
  · intro G _
    simp
  · intro S hS
    rw [mem_powersetCard] at hS
    apply Finset.coe_injective
    rw [SimpleGraph.coe_edgeFinset]
    exact hdiag S hS.1
  · intro G _
    simp

end Erdos1960
