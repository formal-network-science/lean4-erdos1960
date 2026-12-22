module

public import Erdos1960.Model.Count
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum

/-! # Probabilities and mean values in `Γ_{n,N}`

The elementary calculus of `P_{n,N}` and `M_{n,N}`: monotonicity, linearity, the inequalities of
Markov and of Chebyshev, the binomial moments of a number of events, and the probability that
`Γ_{n,N}` contains given edges and avoids others. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-! ### Mean values -/

/-- `D²_{n,N}(X)`: the variance of `X` over the graphs with `n` vertices and `N` edges. -/
noncomputable def variance (n N : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  mean n N fun G => (X G - mean n N X) ^ 2

theorem mean_congr {X Y : SimpleGraph (Fin n) → ℝ} (h : ∀ G ∈ graphs n N, X G = Y G) :
    mean n N X = mean n N Y := by
  rw [mean, mean, sum_congr rfl h]

theorem mean_mono {X Y : SimpleGraph (Fin n) → ℝ} (h : ∀ G ∈ graphs n N, X G ≤ Y G) :
    mean n N X ≤ mean n N Y :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_nonneg {X : SimpleGraph (Fin n) → ℝ} (h : ∀ G ∈ graphs n N, 0 ≤ X G) :
    0 ≤ mean n N X :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem mean_add (X Y : SimpleGraph (Fin n) → ℝ) :
    mean n N (fun G => X G + Y G) = mean n N X + mean n N Y := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (X Y : SimpleGraph (Fin n) → ℝ) :
    mean n N (fun G => X G - Y G) = mean n N X - mean n N Y := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_const_mul (c : ℝ) (X : SimpleGraph (Fin n) → ℝ) :
    mean n N (fun G => c * X G) = c * mean n N X := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_sum {ι : Type*} (s : Finset ι) (X : ι → SimpleGraph (Fin n) → ℝ) :
    mean n N (fun G => ∑ i ∈ s, X i G) = ∑ i ∈ s, mean n N (X i) := by
  simp only [mean]
  rw [sum_comm, sum_div]

theorem mean_const (h : N ≤ n.choose 2) (c : ℝ) : mean n N (fun _ => c) = c := by
  have : (0 : ℝ) < #(graphs n N) := by exact_mod_cast card_graphs_pos h
  rw [mean, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ this.ne']

/-- The variance is the mean of the square minus the square of the mean. -/
theorem variance_eq (h : N ≤ n.choose 2) (X : SimpleGraph (Fin n) → ℝ) :
    variance n N X = mean n N (fun G => X G ^ 2) - mean n N X ^ 2 := by
  have h1 : variance n N X = mean n N (fun G => (X G ^ 2 - 2 * mean n N X * X G)
      + mean n N X ^ 2) := mean_congr fun G _ => by ring
  rw [h1, mean_add, mean_sub, mean_const_mul, mean_const h]
  ring

theorem variance_nonneg (X : SimpleGraph (Fin n) → ℝ) : 0 ≤ variance n N X :=
  mean_nonneg fun _ _ => sq_nonneg _

/-! ### Probabilities -/

open Classical in
/-- A probability is the mean of an indicator. -/
theorem prob_eq_mean (A : SimpleGraph (Fin n) → Prop) :
    prob n N A = mean n N fun G => if A G then 1 else 0 := by
  rw [prob, mean, sum_boole]

theorem prob_nonneg (A : SimpleGraph (Fin n) → Prop) : 0 ≤ prob n N A := by
  unfold prob; positivity

theorem prob_le_one (A : SimpleGraph (Fin n) → Prop) : prob n N A ≤ 1 := by
  classical
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem prob_mono {A B : SimpleGraph (Fin n) → Prop} (h : ∀ G ∈ graphs n N, A G → B G) :
    prob n N A ≤ prob n N B := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun G hG => by
    rw [mem_filter] at hG ⊢; exact ⟨hG.1, h G hG.1 hG.2⟩

theorem prob_congr {A B : SimpleGraph (Fin n) → Prop} (h : ∀ G ∈ graphs n N, (A G ↔ B G)) :
    prob n N A = prob n N B :=
  le_antisymm (prob_mono fun G hG => (h G hG).1) (prob_mono fun G hG => (h G hG).2)

theorem prob_true (h : N ≤ n.choose 2) : prob n N (fun _ => True) = 1 := by
  classical
  rw [prob_eq_mean]; simpa using mean_const h 1

theorem prob_false : prob n N (fun _ => False) = 0 := by
  classical
  rw [prob_eq_mean]; simp [mean]

theorem prob_not (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    prob n N (fun G => ¬ A G) = 1 - prob n N A := by
  classical
  rw [prob_eq_mean, prob_eq_mean, ← mean_const (n := n) h 1, ← mean_sub]
  exact mean_congr fun G _ => by by_cases hA : A G <;> simp [hA, mean_const h]

/-- Boole's inequality for two events. -/
theorem prob_or_le (A B : SimpleGraph (Fin n) → Prop) :
    prob n N (fun G => A G ∨ B G) ≤ prob n N A + prob n N B := by
  classical
  rw [prob_eq_mean, prob_eq_mean, prob_eq_mean, ← mean_add]
  exact mean_mono fun G _ => by by_cases hA : A G <;> by_cases hB : B G <;> simp [hA, hB]

/-- Boole's inequality for a finite family of events. -/
theorem prob_exists_le {ι : Type*} (s : Finset ι) (A : ι → SimpleGraph (Fin n) → Prop) :
    prob n N (fun G => ∃ i ∈ s, A i G) ≤ ∑ i ∈ s, prob n N (A i) := by
  classical
  simp only [prob_eq_mean]
  rw [← mean_sum]
  refine mean_mono fun G _ => ?_
  split_ifs with h
  · obtain ⟨i, hi, hA⟩ := h
    have := single_le_sum (f := fun i => if A i G then (1 : ℝ) else 0) (s := s)
      (fun i _ => by split_ifs <;> norm_num) hi
    simpa [hA] using this
  · exact sum_nonneg fun i _ => by split_ifs <;> norm_num

/-! ### The inequalities of Markov and Chebyshev -/

/-- Markov's inequality. -/
theorem prob_le_mean_div {X : SimpleGraph (Fin n) → ℝ} (hX : ∀ G ∈ graphs n N, 0 ≤ X G) {a : ℝ}
    (ha : 0 < a) : prob n N (fun G => a ≤ X G) ≤ mean n N X / a := by
  classical
  rw [prob_eq_mean, div_eq_inv_mul, ← mean_const_mul]
  refine mean_mono fun G hG => ?_
  split_ifs with h
  · rw [inv_mul_eq_div]; exact (one_le_div ha).2 h
  · exact mul_nonneg (inv_nonneg.2 ha.le) (hX G hG)

/-- Markov's inequality for a number of objects: it is positive with probability at most its
mean. -/
theorem prob_pos_le_mean (X : SimpleGraph (Fin n) → ℕ) :
    prob n N (fun G => 0 < X G) ≤ mean n N fun G => (X G : ℝ) := by
  have := prob_le_mean_div (n := n) (N := N) (X := fun G => (X G : ℝ))
    (fun _ _ => Nat.cast_nonneg _) one_pos
  rw [div_one] at this
  exact (prob_mono fun G _ h => by exact_mod_cast h).trans this

/-- Chebyshev's inequality. -/
theorem prob_abs_sub_mean_le (X : SimpleGraph (Fin n) → ℝ) {a : ℝ} (ha : 0 < a) :
    prob n N (fun G => a ≤ |X G - mean n N X|) ≤ variance n N X / a ^ 2 := by
  refine le_trans (prob_mono fun G _ h => ?_) (prob_le_mean_div
    (X := fun G => (X G - mean n N X) ^ 2) (fun _ _ => sq_nonneg _) (pow_pos ha 2))
  rw [← sq_abs (X G - _)]
  exact pow_le_pow_left₀ ha.le h 2

/-- A number of objects vanishes with probability at most its variance over the square of its
mean. -/
theorem prob_eq_zero_le (X : SimpleGraph (Fin n) → ℕ) (h : 0 < mean n N fun G => (X G : ℝ)) :
    prob n N (fun G => X G = 0) ≤
      variance n N (fun G => (X G : ℝ)) / mean n N (fun G => (X G : ℝ)) ^ 2 :=
  (prob_mono fun G _ hG => by simp [hG, abs_of_pos h]).trans (prob_abs_sub_mean_le _ h)

/-! ### Binomial moments -/

open Classical in
/-- The `r`-th binomial moment of the number of the events `A i` that happen is the sum of the
probabilities that `r` of them happen together. -/
theorem mean_choose_card {ι : Type*} (s : Finset ι) (A : ι → SimpleGraph (Fin n) → Prop) (r : ℕ) :
    (mean n N fun G => ((#{i ∈ s | A i G}).choose r : ℝ)) =
      ∑ t ∈ s.powersetCard r, prob n N fun G => ∀ i ∈ t, A i G := by
  simp only [prob_eq_mean]
  rw [← mean_sum]
  refine mean_congr fun G _ => ?_
  have h : #((s.filter fun i => A i G).powersetCard r) =
      #{t ∈ s.powersetCard r | ∀ i ∈ t, A i G} := congrArg _ <| by
    ext t
    simp only [mem_powersetCard, mem_filter, subset_iff]
    exact ⟨fun h => ⟨⟨fun i hi => (h.1 hi).1, h.2⟩, fun i hi => (h.1 hi).2⟩,
      fun h => ⟨fun i hi => ⟨h.1.1 hi, h.2 i hi⟩, h.1.2⟩⟩
  rw [← card_powersetCard, h, card_filter]
  push_cast
  exact sum_congr rfl fun t _ => by congr

open Classical in
/-- The mean number of the events `A i` that happen is the sum of their probabilities. -/
theorem mean_card {ι : Type*} (s : Finset ι) (A : ι → SimpleGraph (Fin n) → Prop) :
    (mean n N fun G => (#{i ∈ s | A i G} : ℝ)) = ∑ i ∈ s, prob n N (A i) := by
  simp only [prob_eq_mean]
  rw [← mean_sum]
  exact mean_congr fun G _ => by rw [sum_boole]

/-! ### Given edges -/

/-- The probability that `Γ_{n,N}` contains every pair of `S` and no pair of `T`. -/
theorem prob_edges {S T : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) (hT : T ⊆ pairs n)
    (hST : Disjoint S T) (hN : #S ≤ N) :
    prob n N (fun G => (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint (T : Set (Sym2 (Fin n))) G.edgeSet) =
      ((n.choose 2 - #S - #T).choose (N - #S) : ℝ) / (n.choose 2).choose N := by
  classical
  rw [prob, card_graphs, ← card_graphs_filter hS hT hST hN]
  congr!

/-- The probability that `Γ_{n,N}` contains every pair of `S`. -/
theorem prob_subset {S : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) (hN : #S ≤ N) :
    prob n N (fun G => (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet) =
      ((n.choose 2 - #S).choose (N - #S) : ℝ) / (n.choose 2).choose N := by
  have := prob_edges (N := N) hS (empty_subset _) (disjoint_empty_right _) hN
  simpa using this

/-- More edges than `N` are never contained. -/
theorem prob_subset_eq_zero {S : Finset (Sym2 (Fin n))} (hN : N < #S) :
    prob n N (fun G => (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet) = 0 := by
  rw [← prob_false (n := n) (N := N)]
  refine prob_congr fun G hG => iff_of_false (fun h => ?_) id
  have := Set.ncard_le_ncard h (Set.toFinite _)
  rw [Set.ncard_coe_finset, mem_graphs.1 hG] at this
  omega

/-- The probability `binom(binom(n, 2) - m, N - m) / binom(binom(n, 2), N)` that `Γ_{n,N}` contains
`m` given edges. The binomial coefficient is `0` when `N < m`. -/
noncomputable def edgeProb (n N m : ℕ) : ℝ :=
  if m ≤ N then ((n.choose 2 - m).choose (N - m) : ℝ) / (n.choose 2).choose N else 0

theorem prob_subset_eq_edgeProb {S : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) :
    prob n N (fun G => (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet) = edgeProb n N #S := by
  unfold edgeProb
  split_ifs with h
  · exact prob_subset hS h
  · exact prob_subset_eq_zero (not_le.1 h)

/-- `binom(M - m, N - m) / binom(M, N) ≤ (N / M) ^ m`. -/
theorem choose_sub_div_choose_le {M N : ℕ} (hNM : N ≤ M) {m : ℕ} (hm : m ≤ N) :
    ((M - m).choose (N - m) : ℝ) / M.choose N ≤ ((N : ℝ) / M) ^ m := by
  induction m with
  | zero => simp [div_self (Nat.cast_ne_zero.2 (Nat.choose_pos hNM).ne' : (M.choose N : ℝ) ≠ 0)]
  | succ m ih =>
    have hm' : m < N := hm
    have key : ((M - m : ℕ) : ℝ) * ((M - (m + 1)).choose (N - (m + 1)) : ℝ) =
        ((N - m : ℕ) : ℝ) * ((M - m).choose (N - m) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (M - (m + 1)) (N - (m + 1))
      rw [show M - (m + 1) + 1 = M - m by omega, show N - (m + 1) + 1 = N - m by omega] at this
      rw [mul_comm ((N - m : ℕ) : ℝ)]
      exact_mod_cast this
    have hMm : (0 : ℝ) < (M - m : ℕ) := by exact_mod_cast (by omega : 0 < M - m)
    have hC : (0 : ℝ) < M.choose N := by exact_mod_cast Nat.choose_pos hNM
    have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hfrac : ((N - m : ℕ) : ℝ) / (M - m : ℕ) ≤ N / M := by
      rw [div_le_div_iff₀ hMm hM, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc ((M - (m + 1)).choose (N - (m + 1)) : ℝ) / M.choose N
        = ((N - m : ℕ) : ℝ) / (M - m : ℕ) * (((M - m).choose (N - m) : ℝ) / M.choose N) := by
          field_simp; linarith [key]
      _ ≤ N / M * ((N : ℝ) / M) ^ m :=
          mul_le_mul hfrac (ih hm'.le) (by positivity) (by positivity)
      _ = ((N : ℝ) / M) ^ (m + 1) := by ring

theorem edgeProb_le (h : N ≤ n.choose 2) (m : ℕ) :
    edgeProb n N m ≤ ((N : ℝ) / n.choose 2) ^ m := by
  unfold edgeProb
  split_ifs with hm
  · exact choose_sub_div_choose_le h hm
  · positivity

/-- `Γ_{n,N}` contains `m` given edges with probability at most `(N / binom(n, 2)) ^ m`. -/
theorem prob_subset_le {S : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) (h : N ≤ n.choose 2) :
    prob n N (fun G => (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet) ≤ ((N : ℝ) / n.choose 2) ^ #S := by
  rw [prob_subset_eq_edgeProb hS]; exact edgeProb_le h _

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

/-- The quotient `(N - m) / (binom(n, 2) - m)` decreases in `m`. -/
theorem ratio_anti (h : N ≤ n.choose 2) {a b : ℕ} (hab : a ≤ b) :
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

/-- The probability that `Γ_{n,N}` contains `m` given edges as a quotient of falling factorials,
`N (N - 1) ⋯ (N - m + 1) / M (M - 1) ⋯ (M - m + 1)` with `M = binom(n, 2)`. -/
theorem edgeProb_eq_descFactorial (h : N ≤ n.choose 2) (m : ℕ) :
    edgeProb n N m = (N.descFactorial m : ℝ) / (n.choose 2).descFactorial m := by
  rcases Nat.lt_or_ge N m with hm | hm
  · rw [edgeProb, ite_eq_right (by omega), Nat.descFactorial_of_lt hm, Nat.cast_zero, zero_div]
  have h1 : 0 < (n.choose 2).choose N := Nat.choose_pos h
  have h2 : 0 < (n.choose 2).descFactorial m := Nat.descFactorial_pos.2 (hm.trans h)
  rw [edgeProb, ite_eq_left hm, div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h3 := Nat.choose_mul (n := n.choose 2) (k := N) (s := m) hm
  calc (n.choose 2 - m).choose (N - m) * (m.factorial * (n.choose 2).choose m)
      = m.factorial * ((n.choose 2).choose m * (n.choose 2 - m).choose (N - m)) := by ring
    _ = _ := by rw [← h3]; ring

end Erdos1960
