module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section2.Moments
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 2: a recursion for the central moments of the number of isolated trees

By the exact formula of the binomial moments (2.16), `M(τ f(τ)) = M(τ) M'(f(τ + 1))` for every
function `f` of the number `τ` of isolated trees of order `k`, where `M'` is the mean value in the
random graph with `n - k` points and `N - (k - 1)` edges, which remains when an isolated tree is
taken away. For the powers of `τ - M(τ)` this is a recursion for the central moments. -/

@[expose] public section

namespace Erdos1960

open Finset
open scoped fwdDiff

variable {n N k : ℕ}

/-- There are at most `n` isolated trees of order `k` among `n` points. -/
theorem treeCount_le (k : ℕ) (G : SimpleGraph (Fin n)) : treeCount k G ≤ n := by
  have h1 : treeCount k G ≤ Nat.card G.ConnectedComponent := by
    rw [treeCount, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have h2 := Nat.card_le_card_of_surjective G.connectedComponentMk Quot.mk_surjective
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h2
  exact h1.trans h2

/-- The pairs of points of `j` disjoint groups of `k` points are at least `j (k - 1)`. -/
theorem choose_two_sub_trees_add_le {p j : ℕ} (hk : 1 ≤ k) (h : j * k ≤ p) :
    (p - j * k).choose 2 + j * (k - 1) ≤ p.choose 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have h1 : (((j * (1 + e) + q).choose 2 : ℕ) : ℝ) =
      (j * (1 + e) + q) * (j * (1 + e) + q - 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have h2 : ((q.choose 2 : ℕ) : ℝ) = q * (q - 1) / 2 := by rw [Nat.cast_choose_two]
  have h3 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h4 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h5 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  suffices ((q.choose 2 : ℕ) : ℝ) + j * e ≤ (((j * (1 + e) + q).choose 2 : ℕ) : ℝ) by
    exact_mod_cast this
  rw [h1, h2]
  have h6 : (0 : ℝ) ≤ j * (1 + e) * q := by positivity
  have h7 : (j : ℝ) * (2 * e) ≤ j * ((1 + e) * (j * (1 + e) - 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp; linarith
    · have h8 : (1 : ℝ) ≤ e := by exact_mod_cast he
      have h9 : (e : ℝ) ≤ j * (1 + e) - 1 := by nlinarith
      nlinarith
  nlinarith

/-- The binomial moments of one order more, from those of the random graph that remains when an
isolated tree is taken away. -/
theorem mean_choose_treeCount_succ (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hN : k - 1 ≤ N) (j : ℕ) :
    (j + 1) * mean n N (fun G => ((treeCount k G).choose (j + 1) : ℝ)) =
      mean n N (fun G => (treeCount k G : ℝ)) *
        mean (n - k) (N - (k - 1)) fun G => ((treeCount k G).choose j : ℝ) := by
  have h1 := mean_choose_treeCount_eq_isoProb (n := n) (N := N) hk 1
  simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    one_mul] at h1
  rw [h1, mean_choose_treeCount_eq_isoProb hk, mean_choose_treeCount_eq_isoProb hk]
  have h2 := Nat.descFactorial_mul_descFactorial (k := k) (m := (j + 1) * k) (n := n)
    (Nat.le_mul_of_pos_left k (Nat.succ_pos j))
  rw [show (j + 1) * k - k = j * k by rw [Nat.succ_mul, Nat.add_sub_cancel]] at h2
  have h3 : ((n.descFactorial ((j + 1) * k) : ℕ) : ℝ) =
      (n - k).descFactorial (j * k) * n.descFactorial k := by rw [← h2]; push_cast; ring
  rw [h3, Nat.factorial_succ]
  rcases Nat.lt_or_ge (n - k) (j * k) with h4 | h4
  · rw [Nat.descFactorial_of_lt h4]; simp
  · have h5 := isoProb_add (v := k) (e := k - 1) (v' := j * k) (e' := j * (k - 1)) hN h (by
      rw [← Nat.sub_sub]; exact choose_two_sub_trees_add_le hk h4)
    rw [show (j + 1) * k = k + j * k by ring, show (j + 1) * (k - 1) = k - 1 + j * (k - 1) by ring,
      h5]
    have h6 : ((j.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    generalize (k : ℝ) ^ (k - 2) / k.factorial = κ
    push_cast
    field_simp
    ring

/-- `M(τ f(τ)) = M(τ) M'(f(τ + 1))`: when a tree is isolated, the rest of the random graph is a
random graph on the other points. -/
theorem mean_treeCount_mul (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hN : k - 1 ≤ N) (f : ℕ → ℝ) :
    mean n N (fun G => (treeCount k G : ℝ) * f (treeCount k G)) =
      mean n N (fun G => (treeCount k G : ℝ)) *
        mean (n - k) (N - (k - 1)) fun G => f (treeCount k G + 1) := by
  have h1 : ∀ x : ℕ, x ≤ n → f (x + 1) =
      ∑ j ∈ range (n + 1), Δ_[1]^[j] f 1 * (x.choose j : ℝ) := by
    intro x hx
    have h2 := shift_eq_sum_fwdDiff_iter 1 f x 1
    rw [smul_eq_mul, mul_one, add_comm] at h2
    rw [h2]
    refine (sum_subset (range_mono (by omega)) fun j _ hj => ?_).trans
      (sum_congr rfl fun j _ => by rw [nsmul_eq_mul, mul_comm])
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
  have h2 : ∀ x : ℕ, x ≤ n → (x : ℝ) * f x =
      ∑ j ∈ range (n + 1), Δ_[1]^[j] f 1 * ((j + 1) * (x.choose (j + 1) : ℝ)) := by
    intro x hx
    rcases x with _ | x
    · simp
    · rw [h1 x (by omega), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h3 : ((x + 1 : ℕ) : ℝ) * (x.choose j : ℝ) =
          ((x + 1).choose (j + 1) : ℝ) * (j + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq x j
      linear_combination Δ_[1]^[j] f 1 * h3
  rw [mean_congr fun G _ => h2 _ (treeCount_le k G),
    mean_congr (n := n - k) fun G _ => h1 _ ((treeCount_le k G).trans (Nat.sub_le _ _)),
    mean_sum, mean_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mean_const_mul, mean_const_mul, mean_const_mul, mean_choose_treeCount_succ hk h hN]
  ring

/-- The mean number of isolated trees of order `k` when `j` such trees are taken away. -/
noncomputable def treeMu (k n N j : ℕ) : ℝ :=
  mean (n - k * j) (N - (k - 1) * j) fun G => (treeCount k G : ℝ)

/-- The central moments of the number of isolated trees of order `k` when `j` such trees are taken
away. -/
noncomputable def treeCentralMoment (k n N r j : ℕ) : ℝ :=
  mean (n - k * j) (N - (k - 1) * j) fun G => ((treeCount k G : ℝ) - treeMu k n N j) ^ r

/-- The recursion of the central moments of the number of isolated trees. -/
theorem treeCentralMoment_succ (hk : 1 ≤ k) (r : ℕ) {j : ℕ}
    (h : N - (k - 1) * j ≤ (n - k * j).choose 2) (hN : (k - 1) * (j + 1) ≤ N) :
    treeCentralMoment k n N (r + 1) j = treeMu k n N j * (∑ i ∈ range (r + 1),
      (r.choose i : ℝ) * (1 + treeMu k n N (j + 1) - treeMu k n N j) ^ (r - i) *
        treeCentralMoment k n N i (j + 1) - treeCentralMoment k n N r j) := by
  have h1 := mean_treeCount_mul hk h (by rw [mul_add, mul_one] at hN; omega)
    fun x => ((x : ℝ) - treeMu k n N j) ^ r
  have hn' : n - k * j - k = n - k * (j + 1) := by rw [Nat.sub_sub, Nat.mul_succ]
  have hN' : N - (k - 1) * j - (k - 1) = N - (k - 1) * (j + 1) := by
    rw [Nat.sub_sub, Nat.mul_succ]
  rw [hn', hN'] at h1
  have h2 : mean (n - k * (j + 1)) (N - (k - 1) * (j + 1))
      (fun G => (((treeCount k G + 1 : ℕ) : ℝ) - treeMu k n N j) ^ r) =
      ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
        (1 + treeMu k n N (j + 1) - treeMu k n N j) ^ (r - i) *
          treeCentralMoment k n N i (j + 1) := by
    simp only [treeCentralMoment, ← mean_const_mul]
    rw [← mean_sum]
    refine mean_congr fun G _ => ?_
    rw [show ((treeCount k G + 1 : ℕ) : ℝ) - treeMu k n N j =
      ((treeCount k G : ℝ) - treeMu k n N (j + 1)) +
        (1 + treeMu k n N (j + 1) - treeMu k n N j) by push_cast; ring, add_pow]
    exact sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [mul_sub]
  have h3 : treeMu k n N j = mean (n - k * j) (N - (k - 1) * j)
    fun G => (treeCount k G : ℝ) := rfl
  rw [← h3] at h1
  rw [← h1, treeCentralMoment, treeCentralMoment, ← mean_const_mul, ← mean_sub]
  exact mean_congr fun G _ => by ring

/-- The central moment of the order `0` is `1`. -/
theorem treeCentralMoment_zero {j : ℕ} (h : N - (k - 1) * j ≤ (n - k * j).choose 2) :
    treeCentralMoment k n N 0 j = 1 := by
  simpa [treeCentralMoment] using mean_const h 1

/-- The variance is the central moment of the second order. -/
theorem variance_treeCount (k n N : ℕ) :
    variance n N (fun G => (treeCount k G : ℝ)) = treeCentralMoment k n N 2 0 := rfl

end Erdos1960
