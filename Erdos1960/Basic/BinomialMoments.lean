module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum

/-! # Convergence of laws on the integers from their generating functions and binomial moments

A sequence of laws on `ℕ` converges to a law when its generating functions converge on `(0, 1]`, and
it converges when its binomial moments converge to numbers whose alternating series converge. -/

@[expose] public section

open Filter Topology Finset

/-- If the generating functions of the nonnegative sequences `p n`, of total mass at most `1`,
converge on `(0, 1]` to the generating function of `q`, then `p n s` tends to `q s` for every
`s`. -/
theorem tendsto_of_tendsto_tsum_mul_pow {p : ℕ → ℕ → ℝ} {q : ℕ → ℝ} (hp : ∀ n j, 0 ≤ p n j)
    (hps : ∀ n, Summable (p n)) (hp1 : ∀ n, ∑' j, p n j ≤ 1) (hq : ∀ j, 0 ≤ q j)
    (hqs : Summable q) (hq1 : ∑' j, q j ≤ 1)
    (h : ∀ x : ℝ, 0 < x → x ≤ 1 →
      Tendsto (fun n => ∑' j, p n j * x ^ j) atTop (𝓝 (∑' j, q j * x ^ j))) (s : ℕ) :
    Tendsto (fun n => p n s) atTop (𝓝 (q s)) := by
  -- the tail of a generating function, divided by `x ^ s`, differs from its first term by `≤ x`
  have summ : ∀ {a : ℕ → ℝ}, (∀ j, 0 ≤ a j) → Summable a → ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 →
      Summable fun j => a j * x ^ j := fun ha has x hx hx1 =>
    has.of_nonneg_of_le (fun j => mul_nonneg (ha j) (pow_nonneg hx j))
      fun j => mul_le_of_le_one_right (ha j) (pow_le_one₀ hx hx1)
  have tail : ∀ (s : ℕ) {a : ℕ → ℝ}, (∀ j, 0 ≤ a j) → Summable a → ∑' j, a j ≤ 1 →
      ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → |∑' j, a (j + s) * x ^ j - a s| ≤ x := by
    intro s a ha has ha1 x hx hx1
    have h1 : Summable fun j => a (j + s) := (summable_nat_add_iff s).2 has
    have h2 : Summable fun j => a (j + 1 + s) := (summable_nat_add_iff 1).2 h1
    have h3 := summ (fun j => ha (j + s)) h1 hx hx1
    have h4 := summ (fun j => ha (j + 1 + s)) h2 hx hx1
    rw [h3.tsum_eq_zero_add]
    have h5 : ∑' j, a (j + 1 + s) * x ^ (j + 1) = x * ∑' j, a (j + 1 + s) * x ^ j := by
      rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
    have h6 : ∑' j, a (j + 1 + s) * x ^ j ≤ 1 := by
      refine (h4.tsum_le_tsum
        (fun j => mul_le_of_le_one_right (ha _) (pow_le_one₀ hx hx1)) h2).trans
        (le_trans ?_ ha1)
      have := (h2.tsum_le_tsum_of_inj (fun j => j + 1 + s) (fun i j hij => by simpa using hij)
        (fun j _ => ha j) (fun j => le_rfl) has)
      exact this
    have h7 : 0 ≤ ∑' j, a (j + 1 + s) * x ^ j :=
      tsum_nonneg fun j => mul_nonneg (ha _) (pow_nonneg hx j)
    simp only [zero_add, pow_zero, mul_one, h5, add_sub_cancel_left]
    rw [abs_of_nonneg (mul_nonneg hx h7)]
    exact mul_le_of_le_one_right hx h6
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    -- the tails converge as well, by the terms already treated
    have htail : ∀ x : ℝ, 0 < x → x ≤ 1 → Tendsto (fun n => ∑' j, p n (j + s) * x ^ j) atTop
        (𝓝 (∑' j, q (j + s) * x ^ j)) := by
      intro x hx hx1
      have key : ∀ {a : ℕ → ℝ}, (∀ j, 0 ≤ a j) → Summable a →
          ∑' j, a (j + s) * x ^ j = (∑' j, a j * x ^ j - ∑ j ∈ range s, a j * x ^ j) / x ^ s := by
        intro a ha has
        rw [← (summ ha has hx.le hx1).sum_add_tsum_nat_add s, add_sub_cancel_left,
          eq_div_iff (pow_pos hx s).ne', ← tsum_mul_right]
        exact tsum_congr fun j => by ring
      rw [key hq hqs]
      simp_rw [fun n => key (hp n) (hps n)]
      exact ((h x hx hx1).sub (tendsto_finsetSum _ fun j hj =>
        (ih j (mem_range.1 hj)).mul_const _)).div_const _
    rw [Metric.tendsto_atTop]
    intro ε hε
    set x : ℝ := min 1 (ε / 4) with hxdef
    have hx : 0 < x := lt_min one_pos (by linarith)
    have hx1 : x ≤ 1 := min_le_left _ _
    have hx2 : x ≤ ε / 4 := min_le_right _ _
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (htail x hx hx1) (ε / 2) (by linarith)
    refine ⟨n₀, fun n hn => ?_⟩
    have e1 := hn₀ n hn
    have e2 := tail s (hp n) (hps n) (hp1 n) hx.le hx1
    have e3 := tail s hq hqs hq1 hx.le hx1
    rw [Real.dist_eq] at e1 ⊢
    rw [abs_lt] at e1 ⊢
    rw [abs_le] at e2 e3
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- The alternating sums of binomial coefficients: for `k = j` the sum is `1`, and otherwise it has
the sign of its last term. This is what makes the inequalities of Bonferroni work. -/
theorem sum_alternating_choose_mul_choose (j k m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * (k.choose (i + j) : ℝ) =
      if k = j then 1 else (-1) ^ m * (k.choose j : ℝ) * ((k - j - 1).choose m : ℝ) := by
  have h1 : ∀ i, ((i + j).choose j : ℝ) * (k.choose (i + j) : ℝ) =
      (k.choose j : ℝ) * ((k - j).choose i : ℝ) := by
    intro i
    rcases le_or_gt (i + j) k with h | h
    · have := Nat.choose_mul (n := k) (k := i + j) (s := j) (by omega)
      rw [show i + j - j = i by omega] at this
      rw [mul_comm]
      exact_mod_cast this
    · rcases lt_or_ge k j with hkj | hkj
      · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt hkj]
      · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : k - j < i)]
  simp_rw [mul_assoc, h1]
  split_ifs with hk
  · subst hk
    rw [sum_range_succ']
    simp
  · rcases lt_or_gt_of_ne hk with hk | hk
    · simp [Nat.choose_eq_zero_of_lt hk]
    · obtain ⟨t, ht⟩ : ∃ t, k - j = t + 1 := ⟨k - j - 1, by omega⟩
      have h2 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((t + 1).choose i : ℝ) =
          (-1) ^ m * (t.choose m : ℝ) := by
        exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := t) (m := m)
      rw [show k - j - 1 = t by omega, ht]
      calc ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((k.choose j : ℝ) * ((t + 1).choose i : ℝ))
          = (k.choose j : ℝ) * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((t + 1).choose i : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [h2]; ring

/-- **The method of moments** for laws on the integers. Let `p n` be nonnegative with finite
support. If its binomial moments tend to `b r`, and the series `∑ binom(i + j, j) b (i + j)`
converges, then `p n j` tends to the alternating series `∑ (-1)^i binom(i + j, j) b (i + j)`. -/
theorem tendsto_of_binomialMoments {p : ℕ → ℕ → ℝ} (hp : ∀ n j, 0 ≤ p n j)
    (hfin : ∀ n, (Function.support (p n)).Finite) {b : ℕ → ℝ}
    (h : ∀ r, Tendsto (fun n => ∑ᶠ k, (k.choose r : ℝ) * p n k) atTop (𝓝 (b r))) (j : ℕ)
    (hb : Summable fun i => ((i + j).choose j : ℝ) * b (i + j)) :
    Tendsto (fun n => p n j) atTop
      (𝓝 (∑' i, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j))) := by
  -- the partial sums for the laws `p n`, and for the limit
  set S : ℕ → ℕ → ℝ := fun n m =>
    ∑ i ∈ range (m + 1),
      (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * ∑ᶠ k, (k.choose (i + j) : ℝ) * p n k
  set T : ℕ → ℝ := fun m =>
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j)
  have hST : ∀ m, Tendsto (fun n => S n m) atTop (𝓝 (T m)) := fun m =>
    tendsto_finsetSum _ fun i _ => (h (i + j)).const_mul _
  have hsum : Summable fun i => (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j) := by
    refine Summable.of_norm ?_
    simpa [mul_assoc, abs_mul] using hb.abs
  have hT : Tendsto T atTop (𝓝 (∑' i, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j))) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  -- Bonferroni's inequalities
  have hdiff : ∀ n m, S n m - p n j = (-1) ^ m * ∑ k ∈ (hfin n).toFinset,
      (if k = j then 0 else (k.choose j : ℝ) * ((k - j - 1).choose m : ℝ)) * p n k := by
    intro n m
    have hs : ∀ g : ℕ → ℝ, ∑ᶠ k, g k * p n k = ∑ k ∈ (hfin n).toFinset, g k * p n k := fun g =>
      finsum_eq_sum_of_support_subset _ fun k hk => by
        simp only [Set.Finite.coe_toFinset, Function.mem_support] at hk ⊢
        exact right_ne_zero_of_mul hk
    have h1 : S n m = ∑ k ∈ (hfin n).toFinset, (if k = j then 1 else
        (-1) ^ m * (k.choose j : ℝ) * ((k - j - 1).choose m : ℝ)) * p n k := by
      simp only [S, hs, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_alternating_choose_mul_choose, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    have h2 : p n j = ∑ k ∈ (hfin n).toFinset, (if k = j then (1 : ℝ) else 0) * p n k := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', Set.Finite.mem_toFinset,
        Function.mem_support]
      split_ifs with h0
      · rfl
      · exact not_not.1 h0
    rw [h1]
    nth_rewrite 1 [h2]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hnn : ∀ n m, 0 ≤ ∑ k ∈ (hfin n).toFinset,
      (if k = j then 0 else (k.choose j : ℝ) * ((k - j - 1).choose m : ℝ)) * p n k := fun n m =>
    sum_nonneg fun k _ => mul_nonneg (by split_ifs <;> positivity) (hp n k)
  have hup : ∀ n m, p n j ≤ S n (2 * m) := fun n m => by
    have := hdiff n (2 * m)
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at this
    linarith [hnn n (2 * m)]
  have hlo : ∀ n m, S n (2 * m + 1) ≤ p n j := fun n m => by
    have := hdiff n (2 * m + 1)
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at this
    linarith [hnn n (2 * m + 1)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 hT (ε / 2) (by linarith)
  obtain ⟨n₁, h₁⟩ := Metric.tendsto_atTop.1 (hST (2 * m₀)) (ε / 2) (by linarith)
  obtain ⟨n₂, h₂⟩ := Metric.tendsto_atTop.1 (hST (2 * m₀ + 1)) (ε / 2) (by linarith)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have a1 := h₁ n (le_of_max_le_left hn)
  have a2 := h₂ n (le_of_max_le_right hn)
  have a3 := hm₀ (2 * m₀) (by omega)
  have a4 := hm₀ (2 * m₀ + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [hup n m₀, hlo n m₀, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
