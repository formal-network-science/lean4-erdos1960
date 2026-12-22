module

public import Erdos1960.Model.Evolution
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 9: the new edges that join points of a given set

When the graph after `N₁` steps is known, the number of the next edges that belong to a given set
`P` of pairs has a hypergeometric distribution. It is near its mean value with a probability close
to `1`, and when `m` of the new edges belong to `P`, the probability that they all avoid a subset
`X` of `P` is at most `(1 - |X| / |P|)^m`. -/

@[expose] public section

namespace Erdos1960.Section9

open Finset

/-! ### Counting subsets by their intersection with a given set -/

section Counting

variable {α : Type*} [DecidableEq α]

/-- The number of the sets of `s` elements of `U` that have `j` elements in `P`, none of them
in `X`. -/
theorem card_powersetCard_inter {U P X : Finset α} (hP : P ⊆ U) (hX : X ⊆ P) {s j : ℕ}
    (hj : j ≤ s) :
    #{S ∈ U.powersetCard s | #(S ∩ P) = j ∧ Disjoint S X} =
      (#P - #X).choose j * (#U - #P).choose (s - j) := by
  rw [← card_sdiff_of_subset hP, ← card_sdiff_of_subset hX, ← card_powersetCard,
    ← card_powersetCard, ← card_product]
  refine card_nbij' (fun S => (S ∩ P, S \ P)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hS
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    obtain ⟨⟨hSU, hSs⟩, hSP, hSX⟩ := hS
    refine ⟨⟨fun e he => ?_, hSP⟩, sdiff_subset_sdiff hSU subset_rfl, ?_⟩
    · rw [mem_inter] at he
      exact mem_sdiff.2 ⟨he.2, fun h => disjoint_left.1 hSX he.1 h⟩
    · have := card_sdiff_add_card_inter S P
      omega
  · rintro ⟨S, T⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨hS, hSj⟩, hT, hTj⟩ := h
    have hd : Disjoint S T := disjoint_left.2 fun e he he' =>
      (mem_sdiff.1 (hT he')).2 (mem_sdiff.1 (hS he)).1
    have hTP : T ∩ P = ∅ := by
      ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
      exact fun h => (mem_sdiff.1 (hT h)).2
    have hSP : S ∩ P = S := inter_eq_left.2 fun e he => (mem_sdiff.1 (hS he)).1
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset (fun e he => hP (mem_sdiff.1 (hS he)).1)
      (fun e he => (mem_sdiff.1 (hT he)).1), ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint hd]; omega
    · rw [union_inter_distrib_right, hTP, hSP, union_empty, hSj]
    · refine disjoint_union_left.2 ⟨disjoint_left.2 fun e he => (mem_sdiff.1 (hS he)).2,
        disjoint_left.2 fun e he he' => (mem_sdiff.1 (hT he)).2 (hX he')⟩
  · intro S _
    change S ∩ P ∪ S \ P = S
    rw [union_comm]; exact sdiff_union_inter S P
  · rintro ⟨S, T⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨hS, -⟩, hT, -⟩ := h
    have hTP : T ∩ P = ∅ := by
      ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]
      exact fun h => (mem_sdiff.1 (hT h)).2
    have hTP' : T \ P = T := sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.2 hTP)
    have hSP : S ⊆ P := fun e he => (mem_sdiff.1 (hS he)).1
    simp only [Prod.mk.injEq]
    constructor
    · rw [union_inter_distrib_right, hTP, inter_eq_left.2 hSP, union_empty]
    · rw [union_sdiff_distrib, hTP', sdiff_eq_empty_iff_subset.2 hSP, empty_union]

/-- The binomial moments of the number of the elements in `P` of a set of `s` elements of `U`. -/
theorem sum_powersetCard_choose_inter {U P : Finset α} (hP : P ⊆ U) {s r : ℕ} (hr : r ≤ s) :
    ∑ S ∈ U.powersetCard s, (#(S ∩ P)).choose r = (#P).choose r * (#U - r).choose (s - r) := by
  have h1 : ∀ S ∈ U.powersetCard s, (#(S ∩ P)).choose r =
      ∑ T ∈ P.powersetCard r, if T ⊆ S then 1 else 0 := fun S _ => by
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  rw [sum_congr rfl h1, sum_comm, ← card_powersetCard r P, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powersetCard] at hT
  rw [← card_filter, card_filter_powersetCard_subset T U s (hT.1.trans hP) (hT.2 ▸ hr), hT.2]

/-- The second moment about the mean value `μ = s |P| / |U|` of the number of the elements in `P`
of a set of `s` elements of `U` is at most `μ`. -/
theorem sum_sq_inter_sub_le {U P : Finset α} (hP : P ⊆ U) {s : ℕ} (hs : s ≤ #U) :
    ∑ S ∈ U.powersetCard s, ((#(S ∩ P) : ℝ) - s * #P / #U) ^ 2 ≤
      s * #P / #U * (#U).choose s := by
  have hpu : (#P : ℝ) ≤ #U := by exact_mod_cast card_le_card hP
  have hp0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  have hU : 0 < #U := by omega
  have hU' : (0 : ℝ) < #U := by exact_mod_cast hU
  set K : ℝ := ((#U).choose s : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- the mean value
  have e1 : ∑ S ∈ U.powersetCard s, (#(S ∩ P) : ℝ) = s * #P / #U * K := by
    have h1 := sum_powersetCard_choose_inter hP hs1
    have h2 : (#U) * (#U - 1).choose (s - 1) = (#U).choose s * s := by
      have := Nat.add_one_mul_choose_eq (#U - 1) (s - 1)
      rwa [Nat.sub_add_cancel hU, Nat.sub_add_cancel hs1] at this
    simp only [Nat.choose_one_right] at h1
    have h1' : ∑ S ∈ U.powersetCard s, (#(S ∩ P) : ℝ) = #P * ((#U - 1).choose (s - 1) : ℕ) := by
      exact_mod_cast h1
    have h2' : (#U : ℝ) * ((#U - 1).choose (s - 1) : ℕ) = K * s := by
      rw [hK]; exact_mod_cast h2
    rw [h1', div_mul_eq_mul_div, eq_div_iff hU'.ne']
    linear_combination (#P : ℝ) * h2'
  -- the second factorial moment
  have e2 : ∑ S ∈ U.powersetCard s, ((#(S ∩ P) : ℝ) * (#(S ∩ P) - 1)) ≤
      (s * #P / #U) ^ 2 * K := by
    have hc : ∀ x : ℕ, (x : ℝ) * (x - 1) = 2 * (x.choose 2 : ℝ) := fun x => by
      rw [Nat.cast_choose_two]; ring
    rcases Nat.lt_or_ge s 2 with hs2 | hs2
    · refine (sum_nonpos fun S hS => ?_).trans (by positivity)
      have h3 : #(S ∩ P) ≤ 1 := (card_le_card inter_subset_left).trans
        ((mem_powersetCard.1 hS).2.trans_le (by omega))
      have h4 : (#(S ∩ P) : ℝ) ≤ 1 := by exact_mod_cast h3
      nlinarith [(Nat.cast_nonneg #(S ∩ P) : (0 : ℝ) ≤ _)]
    · have h1 := sum_powersetCard_choose_inter hP hs2
      have h2 : (#U) * ((#U - 1) * (#U - 2).choose (s - 2)) = (#U).choose s * s * (s - 1) := by
        have a1 := Nat.add_one_mul_choose_eq (#U - 1) (s - 1)
        have a2 := Nat.add_one_mul_choose_eq (#U - 2) (s - 2)
        rw [Nat.sub_add_cancel hU, Nat.sub_add_cancel hs1] at a1
        rw [show #U - 2 + 1 = #U - 1 by omega, show s - 2 + 1 = s - 1 by omega] at a2
        rw [a2, ← mul_assoc, a1]
      have h1' : ∑ S ∈ U.powersetCard s, ((#(S ∩ P)).choose 2 : ℝ) =
          (#P).choose 2 * ((#U - 2).choose (s - 2) : ℕ) := by exact_mod_cast h1
      have hu1 : ((#U - 1 : ℕ) : ℝ) = #U - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hs1' : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2' : (#U : ℝ) * ((#U - 1) * ((#U - 2).choose (s - 2) : ℕ)) = K * s * (s - 1) := by
        rw [← hu1, ← hs1', hK]; exact_mod_cast h2
      have hu2 : (2 : ℝ) ≤ #U := by exact_mod_cast hs2.trans hs
      have hs2' : (2 : ℝ) ≤ s := by exact_mod_cast hs2
      have h3 : ((#U - 2).choose (s - 2) : ℝ) = K * s * (s - 1) / (#U * (#U - 1)) := by
        rw [eq_div_iff (by nlinarith), ← h2']; ring
      simp only [hc]
      rw [← mul_sum, h1', h3, ← mul_assoc, ← hc, div_pow, mul_div_assoc', div_mul_eq_mul_div,
        div_le_div_iff₀ (by nlinarith) (by positivity)]
      have h4 : (#P - 1 : ℝ) * #U ≤ #P * (#U - 1) := by nlinarith
      have h5 : (#P - 1 : ℝ) * #U * (s - 1) ≤ #P * (#U - 1) * s := by
        have : 0 ≤ (#P : ℝ) * (#U - 1) := mul_nonneg hp0 (by linarith)
        nlinarith
      have h6 : 0 ≤ (#P : ℝ) * K * s * #U := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have e3 : ∑ S ∈ U.powersetCard s, ((#(S ∩ P) : ℝ) - s * #P / #U) ^ 2 =
      ∑ S ∈ U.powersetCard s, ((#(S ∩ P) : ℝ) * (#(S ∩ P) - 1)) +
        (1 - 2 * (s * #P / #U)) * ∑ S ∈ U.powersetCard s, (#(S ∩ P) : ℝ) +
        (s * #P / #U) ^ 2 * K := by
    have h7 : (s * #P / #U : ℝ) ^ 2 * K = ∑ _S ∈ U.powersetCard s, (s * #P / #U : ℝ) ^ 2 := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [h7, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  rw [e3, e1]
  nlinarith

end Counting

/-! ### The new edges in a set of pairs -/

variable {n s : ℕ} {G : SimpleGraph (Fin n)}

/-- The pairs that connect a point of `W'` with a point of `W''`: there are `H' H''` of them. -/
theorem card_pairs_between [DecidableEq (Sym2 (Fin n))] {W' W'' : Finset (Fin n)}
    (h : Disjoint W' W'') : #((W' ×ˢ W'').image fun p => s(p.1, p.2)) = #W' * #W'' := by
  rw [card_image_of_injOn, card_product]
  rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 h3
  simp only [coe_product, Set.mem_prod, mem_coe] at h1 h2
  rcases Sym2.eq_iff.1 h3 with h4 | h4
  · exact Prod.ext h4.1 h4.2
  · have h5 : u = v' := h4.1
    subst h5
    exact absurd h1.1 (disjoint_right.1 h h2.2)

/-- The law of large numbers for the number of the new edges that belong to a set `P` of pairs, by
the inequality of Chebyshev. -/
theorem probNew_card_inter_lt_le [DecidableEq (Sym2 (Fin n))] {P : Finset (Sym2 (Fin n))}
    (hP : P ⊆ newPairs G) (hs : s ≤ #(newPairs G)) {a : ℝ} (ha : 0 < a) :
    probNew s G (fun S => (#(S ∩ P) : ℝ) ≤ s * #P / #(newPairs G) - a) ≤
      s * #P / #(newPairs G) / a ^ 2 := by
  classical
  have hK : (0 : ℝ) < (#(newPairs G)).choose s := by exact_mod_cast Nat.choose_pos hs
  rw [probNew, card_powersetCard, div_le_div_iff₀ hK (by positivity)]
  refine le_trans ?_ (sum_sq_inter_sub_le hP hs)
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun S hS => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
  have h := (mem_filter.1 hS).2
  rw [← sq_abs ((#(S ∩ P) : ℝ) - _)]
  refine pow_le_pow_left₀ ha.le ?_ 2
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- The probability that at least `m` of the new edges belong to `P`, and that none of them belongs
to the subset `X` of `P`, is at most `(1 - |X| / |P|)^m`: the possible number of choices of `ν` new
edges in `P` is `binom(|P|, ν)`, and `binom(|P| - |X|, ν)` when they avoid `X`. -/
theorem probNew_card_inter_disjoint_le [DecidableEq (Sym2 (Fin n))]
    {P X : Finset (Sym2 (Fin n))} (hP : P ⊆ newPairs G) (hX : X ⊆ P) {q m : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hq : ((#P : ℝ) - #X) ≤ q * #P) :
    probNew s G (fun S => m ≤ #(S ∩ P) ∧ Disjoint S X) ≤ q ^ m := by
  classical
  rcases Nat.eq_zero_or_pos ((#(newPairs G)).choose s) with hK | hK
  · rw [probNew, card_powersetCard, hK, Nat.cast_zero, div_zero]; positivity
  have hK' : (0 : ℝ) < (#(newPairs G)).choose s := by exact_mod_cast hK
  rw [probNew, card_powersetCard, div_le_iff₀ hK']
  set U := newPairs G
  have hXP : #X ≤ #P := card_le_card hX
  -- the sets with `j` edges in `P`
  have h1 : ∀ j ∈ range (s + 1), (#{S ∈ U.powersetCard s | #(S ∩ P) = j ∧ Disjoint S X} : ℝ) ≤
      q ^ j * #{S ∈ U.powersetCard s | #(S ∩ P) = j ∧ Disjoint S ∅} := fun j hj => by
    have hj' : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [card_powersetCard_inter hP hX hj', card_powersetCard_inter hP (empty_subset _) hj',
      card_empty, Nat.sub_zero]
    push_cast
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h2 := choose_sub_mul_pow_le hXP j
    have h2' : ((#P - #X).choose j : ℝ) * (#P : ℝ) ^ j ≤ (#P).choose j * (#P - #X : ℝ) ^ j := by
      rw [← Nat.cast_sub hXP]; exact_mod_cast h2
    rcases Nat.eq_zero_or_pos #P with hP0 | hP0
    · have hX0 : #X = 0 := by omega
      rw [hP0, hX0, Nat.sub_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [Nat.choose_eq_zero_of_lt hj0]; simp
    · have hP0' : (0 : ℝ) < #P := by exact_mod_cast hP0
      have h3 : (#P - #X : ℝ) ^ j ≤ q ^ j * (#P : ℝ) ^ j := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (sub_nonneg.2 (by exact_mod_cast hXP)) hq j
      refine le_of_mul_le_mul_right (h2'.trans ?_) (pow_pos hP0' j)
      calc ((#P).choose j : ℝ) * (#P - #X : ℝ) ^ j ≤ (#P).choose j * (q ^ j * (#P : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = _ := by ring
  have hmem : ∀ S ∈ U.powersetCard s, #(S ∩ P) ∈ range (s + 1) := fun S hS =>
    mem_range.2 (Nat.lt_succ_iff.2 ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.1 hS).2))
  have h2 : (#{S ∈ U.powersetCard s | m ≤ #(S ∩ P) ∧ Disjoint S X} : ℝ) =
      ∑ j ∈ range (s + 1) with m ≤ (j : ℕ),
        (#{S ∈ U.powersetCard s | #(S ∩ P) = j ∧ Disjoint S X} : ℝ) := by
    norm_cast
    rw [card_eq_sum_card_fiberwise (f := fun S => #(S ∩ P))
      (t := (range (s + 1)).filter fun j : ℕ => m ≤ j)]
    · refine sum_congr rfl fun j hj => ?_
      congr 1
      ext S
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h, -, h'⟩, h''⟩; exact ⟨h, h'', h'⟩
      · rintro ⟨h, h', h''⟩; exact ⟨⟨h, h' ▸ (mem_filter.1 hj).2, h''⟩, h'⟩
    · intro S hS
      have := mem_filter.1 (mem_coe.1 hS)
      exact mem_coe.2 (mem_filter.2 ⟨hmem S this.1, this.2.1⟩)
  have h3 : ((#U).choose s : ℝ) = ∑ j ∈ range (s + 1),
      (#{S ∈ U.powersetCard s | #(S ∩ P) = j ∧ Disjoint S ∅} : ℝ) := by
    rw [← card_powersetCard, card_eq_sum_card_fiberwise (f := fun S => #(S ∩ P))
      (t := range (s + 1)) hmem]
    push_cast
    exact sum_congr rfl fun j _ => by congr 2; ext S; simp
  have h4 : (#{S ∈ U.powersetCard s | m ≤ #(S ∩ P) ∧ Disjoint S X} : ℝ) ≤
      q ^ m * (#U).choose s := by
    rw [h2, h3, mul_sum]
    refine (sum_le_sum fun j hj => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    refine (h1 j (mem_filter.1 hj).1).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (mem_filter.1 hj).2
  refine le_trans (le_of_eq ?_) h4
  congr!

end Erdos1960.Section9
