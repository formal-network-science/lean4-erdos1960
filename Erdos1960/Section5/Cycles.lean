module

public import Erdos1960.Model.Exploration
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section5.CriticalCycles
public import Erdos1960.Section5.CycleMoments
public import Erdos1960.Section5.Theorem5a

/-! # Section 5: Theorem 5b, and the number of cycles at `N ~ n/2`

The limit of the probability that `Γ_{n,N}` contains a cycle, and the law of large numbers for the
number of all cycles when `N = n/2 + O(n^{2/3})`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-! ### The probability of a cycle -/

/-- A graph without cycles is a graph whose number of cycles is `0`. -/
theorem allCycles_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    allCycles G = 0 ↔ G.IsAcyclic := by
  rw [allCycles_eq, sum_eq_zero_iff]
  constructor
  · intro h v p hp
    have h3 := hp.three_le_length
    have : NeZero p.length := ⟨by omega⟩
    obtain ⟨f, hf, -, -⟩ := exists_cycleEdges_of_isCycle hp
    have h1 := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin, Fintype.card_fin] at h1
    have h2 := (cycleCount_pos_iff h3 G).2 ⟨v, p, hp, rfl⟩
    exact h2.ne' (h _ (mem_Icc.2 ⟨h3, h1⟩))
  · intro h k hk
    by_contra h0
    obtain ⟨v, p, hp, -⟩ := (cycleCount_pos_iff (mem_Icc.1 hk).1 G).1 (Nat.pos_of_ne_zero h0)
    exact h p hp

/-- The mean number of all cycles in the limit is the sum of the mean numbers of the cycles of each
order: `∑_{3 ≤ k ≤ A} (2c)^k / 2k` tends to `(1/2) log (1 / (1 - 2c)) - c - c²`. -/
private theorem tendsto_sum_pow_div (hc : 0 < c) (hc' : c < 1 / 2) :
    Tendsto (fun A : ℕ => ∑ k ∈ Icc 3 A, (2 * c) ^ k / (2 * k : ℝ)) atTop
      (𝓝 (1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2)) := by
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 2 * c)
    (by rw [abs_of_pos (by linarith)]; linarith)).tendsto_sum_nat
  have h2 := ((h1.const_mul (1 / 2)).sub_const c).sub_const (c ^ 2)
  have e : 1 / 2 * -Real.log (1 - 2 * c) - c - c ^ 2 =
      1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2 := by rw [one_div (1 - 2 * c), Real.log_inv]
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with A hA
  induction A, hA using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ]
    ring
  | succ A hA ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 3 ≤ A + 1), sum_insert (by simp), ← ih,
      sum_range_succ]
    push_cast
    field_simp
    ring

private theorem exp_neg_limit (hc' : c < 1 / 2) :
    Real.exp (-(1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2)) =
      √(1 - 2 * c) * Real.exp (c + c ^ 2) := by
  have h : 0 < 1 - 2 * c := by linarith
  rw [one_div (1 - 2 * c), Real.log_inv,
    show -(1 / 2 * -Real.log (1 - 2 * c) - c - c ^ 2) = Real.log (1 - 2 * c) / 2 + (c + c ^ 2) by
      ring, Real.exp_add, Real.exp_half, Real.exp_log h]

/-- **(5.7)** (`eq:5.7`). For `N(n) ~ cn` with `0 < c < 1/2` the probability that `Γ_{n,N}` contains
no cycle tends to `e^{-λ} = √(1-2c) e^{c+c²}`, where `λ` is the limit (5.1) of the mean number of
all cycles.

Departure from the paper: the paper applies the sieve to all cycles at once, because "according to
Theorem 1" two cycles with a common point have a negligible probability. Theorem 1 is about
subgraphs of a fixed order, and does not control the pairs of cycles of all orders together. The
binomial moments of the number of all cycles are not controlled uniformly, neither in the order of
the moment, where dense graphs have a large contribution, nor in the order of the cycles. The sieve
is applied here to the cycles of order at most `A`, by Lemma 1 for each order of the moments, and
`A` then tends to infinity: by Theorem 5a the mean number of the longer cycles is small. -/
theorem equation5_7 (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop
      (𝓝 (√(1 - 2 * c) * Real.exp (c + c ^ 2))) := by
  rw [← exp_neg_limit hc']
  set l := 1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2 with hl
  have hadm := ShortCycles.admissible_of_tendsto hN
  have hA := tendsto_sum_pow_div hc hc'
  have hA' : Tendsto (fun A : ℕ => Real.exp (-∑ k ∈ Icc 3 A, (2 * c) ^ k / (2 * k : ℝ))) atTop
      (𝓝 (Real.exp (-l))) := (Real.continuous_exp.tendsto _).comp hA.neg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA1, hA2⟩ := ((hA.eventually (Metric.ball_mem_nhds l (by positivity : 0 < ε / 8))).and
    (hA'.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))).exists
  set lA := ∑ k ∈ Icc 3 A, (2 * c) ^ k / (2 * k : ℝ) with hlA
  -- the cycles of order at most `A`
  have h1 : Tendsto (fun n => prob n (N n) fun G => ∑ k ∈ Icc 3 A, cycleCount k G = 0) atTop
      (𝓝 (Real.exp (-lA))) := by
    have := tendsto_prob_poisson hadm (fun n G => ∑ k ∈ Icc 3 A, cycleCount k G) (a := lA)
      (fun r _ => ShortCycles.tendsto_mean_choose_short hc hN A r) 0
    simpa using this
  -- the longer cycles
  have h2 := (theorem5a hc hc' hN).sub (ShortCycles.tendsto_mean_short hc hN A)
  rw [← hl, ← hlA] at h2
  have h3 : ∀ᶠ n in atTop, |(prob n (N n) fun G => G.IsAcyclic) -
      prob n (N n) fun G => ∑ k ∈ Icc 3 A, cycleCount k G = 0| ≤
      mean n (N n) (fun G => (allCycles G : ℝ)) -
        mean n (N n) fun G => ((∑ k ∈ Icc 3 A, cycleCount k G : ℕ) : ℝ) := by
    filter_upwards [hadm, eventually_ge_atTop A] with n hn hAn
    have hle : ∀ G : SimpleGraph (Fin n), ∑ k ∈ Icc 3 A, cycleCount k G ≤ allCycles G :=
      fun G => by
        rw [allCycles_eq]
        exact sum_le_sum_of_subset (Icc_subset_Icc_right hAn)
    have h4 : (prob n (N n) fun G => G.IsAcyclic) ≤
        prob n (N n) fun G => ∑ k ∈ Icc 3 A, cycleCount k G = 0 :=
      prob_mono fun G _ hG => Nat.le_zero.1 ((hle G).trans ((allCycles_eq_zero_iff G).2 hG).le)
    have h5 : (prob n (N n) fun G => ∑ k ∈ Icc 3 A, cycleCount k G = 0) ≤
        (prob n (N n) fun G => G.IsAcyclic) + prob n (N n) fun G =>
          0 < allCycles G - ∑ k ∈ Icc 3 A, cycleCount k G := by
      refine (prob_mono fun G _ hG => ?_).trans (prob_or_le _ _)
      rcases Nat.eq_zero_or_pos (allCycles G) with h0 | h0
      · exact Or.inl ((allCycles_eq_zero_iff G).1 h0)
      · exact Or.inr (by rw [hG]; exact h0)
    have h6 : mean n (N n) (fun G => ((allCycles G - ∑ k ∈ Icc 3 A, cycleCount k G : ℕ) : ℝ)) =
        mean n (N n) (fun G => (allCycles G : ℝ)) -
          mean n (N n) fun G => ((∑ k ∈ Icc 3 A, cycleCount k G : ℕ) : ℝ) := by
      rw [← mean_sub]
      exact mean_congr fun G _ => Nat.cast_sub (hle G)
    have h7 := prob_pos_le_mean (n := n) (N := N n) fun G =>
      allCycles G - ∑ k ∈ Icc 3 A, cycleCount k G
    rw [h6] at h7
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rw [Real.dist_eq] at hA1 hA2
  have h4 : l - lA < ε / 4 := by have := (abs_lt.1 hA1).1; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h3.and ((h2.eventually_lt_const h4).and
    (h1.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h5, h6, h7⟩ := hn₀ n hn
  rw [Real.dist_eq] at h7
  rw [Real.dist_eq]
  have h8 := abs_lt.1 hA2
  have h9 := abs_lt.1 h7
  have h10 := abs_le.1 h5
  rw [abs_lt]
  constructor <;> linarith

/-- If the limit of `N(n) / n` is at least `1/2`, the probability that `Γ_{n,N}` contains no cycle
tends to `0`: it is at most the probability for `N ~ c' n` with `c' < 1/2`, whose limit
`√(1-2c') e^{c'+c'²}` tends to `0` for `c' → 1/2`. -/
private theorem tendsto_prob_isAcyclic_zero (hc : 1 / 2 ≤ c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 0) := by
  have hadm := ShortCycles.admissible_of_tendsto hN
  have hcont : Tendsto (fun x : ℝ => √(1 - 2 * x) * Real.exp (x + x ^ 2)) (𝓝[<] (1 / 2)) (𝓝 0) := by
    have h1 : Continuous fun x : ℝ => √(1 - 2 * x) * Real.exp (x + x ^ 2) := by fun_prop
    have h2 := h1.tendsto (1 / 2)
    norm_num at h2
    norm_num
    exact h2.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] (1 / 2), 0 < x ∧ x < 1 / 2 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨c', h2, hc0, hc1⟩ := ((hcont.eventually_lt_const (by positivity : 0 < ε)).and h1).exists
  have hN' : Tendsto (fun n : ℕ => ((⌊c' * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 c') :=
    (tendsto_nat_floor_mul_div_atTop hc0.le).comp tendsto_natCast_atTop_atTop
  have h3 := equation5_7 hc0 hc1 hN'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((h3.eventually_lt_const h2).and (hadm.and
    ((hN.eventually_const_lt (by linarith : c' < c)).and (eventually_gt_atTop 0))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h4, h5, h6, h7⟩ := hn₀ n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h7
  rw [lt_div_iff₀ hn0] at h6
  have hle : ⌊c' * n⌋₊ ≤ N n := Nat.floor_le_of_le h6.le
  have h8 := prob_mono_edges hle h5 (A := fun G => ¬ G.IsAcyclic)
    fun G H hGH hG hH => hG (hH.anti hGH)
  rw [prob_not h5, prob_not (hle.trans h5)] at h8
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg _)]
  linarith

/-- **Theorem 5b** (`thm:5b`). Let `K` denote the property that a graph contains at least one cycle.
If `N(n) ~ cn` with `0 < c ≤ 1/2`, then the probability of `K` tends to `1 - √(1-2c) e^{c+c²}`. -/
theorem theorem5b (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop
      (𝓝 (1 - √(1 - 2 * c) * Real.exp (c + c ^ 2))) := by
  have h1 : Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop
      (𝓝 (√(1 - 2 * c) * Real.exp (c + c ^ 2))) := by
    rcases hc'.lt_or_eq with h | rfl
    · exact equation5_7 hc h hN
    · have := tendsto_prob_isAcyclic_zero le_rfl hN
      norm_num at this ⊢
      exact this
  refine (h1.const_sub 1).congr' ?_
  filter_upwards [ShortCycles.admissible_of_tendsto hN] with n hn
  exact (prob_not hn _).symm

/-- **Theorem 5b** (`thm:5b:almost-sure`). For `c = 1/2` it is almost sure that `Γ_{n,N(n)}`
contains at least one cycle. -/
theorem theorem5b_critical (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop (𝓝 1) := by
  have := theorem5b (by norm_num) le_rfl hN
  norm_num at this
  exact this

/-- **Theorem 5b** (`thm:5b:less`). For `c < 1/2` the limit of the probability of a cycle is less
than `1`. -/
theorem theorem5b_limit_lt (hc : 0 < c) (hc' : c < 1 / 2) :
    1 - √(1 - 2 * c) * Real.exp (c + c ^ 2) < 1 := by
  have h : 0 < 1 - 2 * c := by linarith
  have h1 : 1 < Real.exp (c + c ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  have := mul_pos (Real.sqrt_pos.2 h) (zero_lt_one.trans h1)
  linarith

/-- **Section 4** (`s4:4a-fails`). If `N(n) ~ cn` with `c > 0`, the assertion of Theorem 4a is not
true: the probability that `Γ_{n,N(n)}` is a union of disjoint trees does not tend to `1`. For
`c ≥ 1/2` it tends to `0`. -/
theorem not_tendsto_prob_isAcyclic (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    ¬ Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 1) ∧
      (1 / 2 ≤ c → Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 0)) := by
  refine ⟨fun h => ?_, fun h => tendsto_prob_isAcyclic_zero h hN⟩
  rcases lt_or_ge c (1 / 2) with hc' | hc'
  · have h1 := tendsto_nhds_unique h (equation5_7 hc hc' hN)
    rw [← exp_neg_limit hc', eq_comm, Real.exp_eq_one_iff] at h1
    -- the mean number of triangles is positive in the limit
    have h2 : (2 * c) ^ 3 / (2 * (3 : ℕ) : ℝ) ≤
        1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2 := by
      refine ge_of_tendsto (tendsto_sum_pow_div hc hc') ?_
      filter_upwards [eventually_ge_atTop 3] with A hA
      exact single_le_sum (f := fun k : ℕ => (2 * c) ^ k / (2 * k : ℝ))
        (fun k _ => by positivity) (mem_Icc.2 ⟨le_rfl, hA⟩)
    have h3 : 0 < (2 * c) ^ 3 / (2 * (3 : ℕ) : ℝ) := by positivity
    linarith
  · exact zero_ne_one (tendsto_nhds_unique (tendsto_prob_isAcyclic_zero hc' hN) h)

/-! ### The number of cycles at `N ~ n/2` -/

/-- `n/2 + a n^{2/3}` is at most `binom(n, 2)` from some point on. -/
private theorem eventually_window_le (a : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) → N ≤ n.choose 2 := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ (-(1 / 3) : ℝ) < 1 := by
    have := h1.const_mul a
    rw [mul_zero] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [h2, eventually_ge_atTop 4] with n h4 h5 N h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h5' : (4 : ℝ) ≤ n := by exact_mod_cast h5
  have h6 : (n : ℝ) ^ (2 / 3 : ℝ) = n * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
  have h7 : a * (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
    rw [h6]; nlinarith
  have h8 : (N : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two ℝ]; nlinarith
  exact_mod_cast h8

/-- For `N ≤ n/2 + O(n^{2/3})` no cycle is longer than `ω_n n^{1/3}`, with probability tending to
`1`, if `ω_n` tends arbitrarily slowly to infinity. -/
theorem tendsto_prob_longCycle {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      ∃ k : ℕ, 3 ≤ k ∧ ω n * (n : ℝ) ^ (1 / 3 : ℝ) < k ∧ 0 < cycleCount k G) atTop (𝓝 0) := by
  obtain ⟨C, hC, hlong⟩ := prob_longCycle_small_component_le (|a| + 1)
  set ω' : ℕ → ℝ := fun n => √(ω n / (4 * C)) with hω'
  have hω't : Tendsto ω' atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hω.atTop_div_const (by positivity))
  set N' : ℕ → ℕ := fun n => ⌈(n : ℝ) / 2 + |a| * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ with hN'
  have hn23 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hN'up : ∀ᶠ n : ℕ in atTop, (N' n : ℝ) ≤ n / 2 + (|a| + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [hn23] with n hn
    have h1 : (N' n : ℝ) < (n : ℝ) / 2 + |a| * (n : ℝ) ^ (2 / 3 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hN'adm : Admissible N' := by
    filter_upwards [hN'up, eventually_window_le (|a| + 1)] with n h1 h2 using h2 _ h1
  have hcomp := tendsto_prob_component_large hN'adm hN'up hω't
  have hlim : Tendsto (fun n => (prob n (N' n) fun G => ∃ D : G.ConnectedComponent,
      ω' n * (n : ℝ) ^ (2 / 3 : ℝ) < D.supp.ncard) + 1 / ω n) atTop (𝓝 0) := by
    have := hcomp.add (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hω)
    rwa [add_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ hlim
  filter_upwards [hN, hn23, hN'up, hN'adm, hω't.eventually_ge_atTop 1, hω.eventually_ge_atTop 3,
    eventually_ge_atTop 1] with n hNn hn23 hup hadm hω1 hω3 hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_rpow hn1' (by norm_num)
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hω2 : 4 * C * ω' n ^ 2 = ω n := by
    rw [hω', Real.sq_sqrt (by positivity)]; field_simp
  have hNN' : N n ≤ N' n := by
    have h1 : (N n : ℝ) ≤ N' n := by
      refine hNn.trans (le_trans ?_ (Nat.le_ceil _))
      gcongr
      exact le_abs_self a
    exact_mod_cast h1
  -- more edges
  have h1 : prob n (N n) (fun G => ∃ k : ℕ, 3 ≤ k ∧ ω n * (n : ℝ) ^ (1 / 3 : ℝ) < k ∧
      0 < cycleCount k G) ≤ prob n (N' n) fun G => ∃ k : ℕ, 3 ≤ k ∧
        ω n * (n : ℝ) ^ (1 / 3 : ℝ) < k ∧ 0 < cycleCount k G := by
    refine prob_mono_edges hNN' hadm fun G H hGH => ?_
    rintro ⟨k, hk, hk', h⟩
    obtain ⟨v, p, hp, hpk⟩ := (cycleCount_pos_iff hk G).1 h
    exact ⟨k, hk, hk', (cycleCount_pos_iff hk H).2 ⟨v, p.mapLe hGH, hp.mapLe hGH, by simpa⟩⟩
  -- the bound of the size of the component of a cycle
  set L := ⌈ω' n * r ^ 2⌉₊ with hL
  set K := ⌈ω n * r⌉₊ with hK
  have hL1 : ω' n * r ^ 2 ≤ L := Nat.le_ceil _
  have hr21 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  have hL2 : (L : ℝ) ≤ 2 * (ω' n * r ^ 2) := by
    have h2 : (L : ℝ) < ω' n * r ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hK1 : ω n * r ≤ K := Nat.le_ceil _
  have hω0 : 0 < ω n := by linarith
  have h2 := hlong n (N' n) K L (by omega) hadm (le_trans (by
      have : 0 ≤ |a| * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      linarith) (Nat.le_ceil _)) hup (by
      have : (3 : ℝ) ≤ K := by nlinarith
      exact_mod_cast this) (by rw [hr2]; nlinarith) (by
      refine le_trans ?_ hK1
      calc C * ((L : ℝ) ^ 2 / n) ≤ C * ((2 * (ω' n * r ^ 2)) ^ 2 / n) := by gcongr
        _ = 4 * C * ω' n ^ 2 * r := by rw [← hr3]; field_simp; ring
        _ = ω n * r := by rw [hω2])
  have h3 : C * ((L : ℝ) / (K : ℝ) ^ 2) ≤ 1 / ω n := by
    calc C * ((L : ℝ) / (K : ℝ) ^ 2) ≤ C * (2 * (ω' n * r ^ 2) / (ω n * r) ^ 2) := by gcongr
      _ = 2 * C * ω' n / ω n ^ 2 := by field_simp
      _ ≤ ω n / ω n ^ 2 := by
          gcongr
          have h4 : ω' n ≤ ω' n ^ 2 := by nlinarith
          have h5 : C * ω' n ≤ C * ω' n ^ 2 := by gcongr
          nlinarith [mul_nonneg hC.le (sq_nonneg (ω' n))]
      _ = 1 / ω n := by field_simp
  refine h1.trans (((prob_mono fun G _ hG => ?_).trans (prob_or_le _ _)).trans
    (add_le_add le_rfl (h2.trans h3)))
  by_cases hD : ∃ D : G.ConnectedComponent, ω' n * (n : ℝ) ^ (2 / 3 : ℝ) < D.supp.ncard
  · exact Or.inl hD
  · right
    push Not at hD
    obtain ⟨k, hk, hk', h⟩ := hG
    obtain ⟨v, p, hp, rfl⟩ := (cycleCount_pos_iff hk G).1 h
    rw [← hr] at hk'
    refine ⟨v, p, hp, Nat.ceil_le.2 hk'.le, ?_⟩
    have h4 := (hD (G.connectedComponentMk v)).trans (hr2 ▸ hL1)
    exact_mod_cast h4

/-- **(5.5)** (`eq:5.5`). For `N = n/2 + O(n^{2/3})` the number of all cycles, divided by `log n`,
tends to `1/6` in probability. The paper prints `1/4`, the constant of the mean value, and assumes
only `N ~ n/2`, which is not enough: the limit is smaller when `n/2 - N` is a greater power of `n`
than `n^{2/3}`.

Departure from the paper: the paper refers to the estimate of the variance and to the inequality of
Chebyshev, without details. They are applied here to the cycles of order at most `n^{1/3} / ω_n`,
where `ω_n` tends to infinity slowly; their mean number is asymptotically `(log n) / 6`. The mean
number of the cycles of order between `n^{1/3} / ω_n` and `ω_n n^{1/3}` is of smaller order than
`log n`, and with probability tending to `1` no cycle has an order greater than `ω_n n^{1/3}`. The
inequality of Chebyshev cannot be applied to the number of all cycles: when `N = n/2`,
asymptotically a third of the mean value `(log n) / 4` comes from cycles of order greater than
`ω_n n^{1/3}`, which exist with a probability that tends to `0`. -/
theorem equation5_5
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => |(allCycles G : ℝ) / Real.log n - 1 / 6| < ε) atTop
      (𝓝 1) := by
  obtain ⟨a₀, ha₀⟩ := isBigO_iff.1 hN
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |a₀| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact abs_nonneg _
  have hNa : ∀ᶠ n in atTop, |(N n : ℝ) - n / 2| ≤ a * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [ha₀] with n h
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at h
    refine h.trans ?_
    rw [ha]
    gcongr
    exact le_abs_self _
  have hNup : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [hNa] with n h
    linarith [(abs_le.1 h).2]
  have hadm : Admissible N := by
    filter_upwards [hNup, eventually_window_le a] with n h1 h2 using h2 _ h1
  obtain ⟨C, hC0, hC⟩ := ShortCycles.abs_mean_short_sub_log_le ha0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 + 4 * |a| := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by rw [hB]; linarith [abs_nonneg a]
  have hB0 : 0 < B := by linarith
  -- the slowly growing bound
  have hu : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let w : ℕ → ℝ := fun n => Real.log (Real.log n) / (2 * B)
  have hw : Tendsto w atTop atTop :=
    (Real.tendsto_log_atTop.comp hu).atTop_div_const (by positivity)
  let m : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (1 / 3 : ℝ) / w n⌋₊
  let m' : ℕ → ℕ := fun n => ⌊w n * (n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hlogr : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 1 / 4 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).bound
      (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n h2 h3
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at h2
    exact (le_abs_self _).trans h2
  -- the orders of the cycles
  have hranges : ∀ᶠ n : ℕ in atTop, 2 ≤ m n ∧ m n ≤ m' n ∧ m' n ≤ n ∧ w n ≤ Real.log n := by
    filter_upwards [hlogr, hw.eventually_ge_atTop 1, hu.eventually_gt_atTop 0,
      eventually_ge_atTop 1] with n h1 h2 h3 h4
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h4
    have hr1 : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hr0 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := by linarith
    have hw0 : 0 < w n := by linarith
    have hwu : w n ≤ Real.log n := by
      have h5 : Real.log (Real.log n) ≤ Real.log n := (Real.log_le_sub_one_of_pos h3).trans
        (by linarith)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    refine ⟨Nat.le_floor ?_, Nat.floor_le_floor ?_, ?_, hwu⟩
    · rw [le_div_iff₀ hw0]
      push_cast
      linarith
    · calc (n : ℝ) ^ (1 / 3 : ℝ) / w n ≤ (n : ℝ) ^ (1 / 3 : ℝ) := div_le_self hr0.le h2
        _ ≤ w n * (n : ℝ) ^ (1 / 3 : ℝ) := le_mul_of_one_le_left hr0.le h2
    · refine Nat.floor_le_of_le ?_
      calc w n * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
            gcongr
            linarith
        _ = (n : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one _
  -- the mean number of the short cycles
  let μ : ℕ → ℝ := fun n =>
    mean n (N n) fun G => ((∑ k ∈ Icc 3 (m n), cycleCount k G : ℕ) : ℝ)
  have hlogu : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hμ : Tendsto (fun n => μ n / Real.log n) atTop (𝓝 (1 / 6)) := by
    have hg : Tendsto (fun y : ℝ => (C + 1 / 2) * (1 / y) + 1 / (4 * B) * (Real.log y / y)) atTop
        (𝓝 ((C + 1 / 2) * 0 + 1 / (4 * B) * 0)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul _).add
        (hlogu.const_mul _)
    rw [mul_zero, mul_zero, add_zero] at hg
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ (hg.comp hu)
    filter_upwards [hC, hNa, hadm, hranges, hw.eventually_ge_atTop 1, hu.eventually_gt_atTop 0,
      eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6 h7
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h7
    have hr0 : 0 < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hw0 : 0 < w n := by linarith
    have hm0 : (0 : ℝ) < m n := by exact_mod_cast (by omega : 0 < m n)
    have hm1 : (m n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / w n := Nat.floor_le (by positivity)
    have hm2 : (n : ℝ) ^ (1 / 3 : ℝ) / w n < m n + 1 := Nat.lt_floor_add_one _
    have hmr : (m n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := hm1.trans (div_le_self hr0.le h5)
    have h8 := h1 (N n) (m n) h3 h2 h4.1 hmr
    have hlr : Real.log ((n : ℝ) ^ (1 / 3 : ℝ)) = 1 / 3 * Real.log n :=
      Real.log_rpow (by linarith) _
    have h9 : Real.log (m n) ≤ 1 / 3 * Real.log n := by
      rw [← hlr]; exact Real.log_le_log hm0 hmr
    have h10 : 1 / 3 * Real.log n - w n - 1 ≤ Real.log (m n) := by
      have h11 : (n : ℝ) ^ (1 / 3 : ℝ) / w n ≤ 2 * m n := by
        have : (1 : ℝ) ≤ m n := by exact_mod_cast (by omega : 1 ≤ m n)
        linarith
      have h12 := Real.log_le_log (by positivity) h11
      rw [Real.log_div hr0.ne' hw0.ne', hlr, Real.log_mul two_ne_zero hm0.ne'] at h12
      have h13 := Real.log_le_sub_one_of_pos hw0
      have h14 := Real.log_two_lt_d9
      linarith
    have h11 : |μ n - 1 / 6 * Real.log n| ≤ C + 1 / 2 + 1 / 2 * w n := by
      have h12 := abs_le.1 h8
      rw [abs_le]
      constructor
      · linarith [h12.1]
      · linarith [h12.2]
    rw [Real.dist_eq, show μ n / Real.log n - 1 / 6 =
      (μ n - 1 / 6 * Real.log n) / Real.log n by field_simp, abs_div, abs_of_pos h6]
    calc |μ n - 1 / 6 * Real.log n| / Real.log n ≤ (C + 1 / 2 + 1 / 2 * w n) / Real.log n := by
          gcongr
      _ = _ := by
          simp only [w, Function.comp]
          field_simp
          ring
  -- the three rare events
  have hP1 := tendsto_prob_longCycle hNup hw
  have hP2 : Tendsto (fun n => prob n (N n) fun G =>
      ε / 4 * Real.log n ≤ ((∑ k ∈ Ioc (m n) (m' n), cycleCount k G : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hg : Tendsto (fun y : ℝ => 2 / ε * (1 / y ^ (1 / 2 : ℝ)) +
        2 / (ε * B) * (Real.log y / y ^ (1 / 2 : ℝ))) atTop
        (𝓝 (2 / ε * 0 + 2 / (ε * B) * 0)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_rpow_atTop (by norm_num))).const_mul _).add
          ((isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero.const_mul _)
    rw [mul_zero, mul_zero, add_zero] at hg
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ (hg.comp hu)
    filter_upwards [hNup, hadm, hranges, hw.eventually_ge_atTop 1, hu.eventually_gt_atTop 0,
      eventually_ge_atTop 2] with n h2 h3 h4 h5 h6 h7
    have hw0 : 0 < w n := by linarith
    have hr0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h8 := ShortCycles.mean_middle_le h7 h3 h2 h5 h4.1 h4.2.1 (Nat.lt_floor_add_one _).le
      (Nat.floor_le (by positivity))
    rw [← hB] at h8
    have h9 : Real.exp (B * w n) = Real.log n ^ (1 / 2 : ℝ) := by
      rw [show B * w n = Real.log (Real.log n) * (1 / 2) by simp only [w]; field_simp,
        ← Real.rpow_def_of_pos h6]
    have h10 : Real.log (w n) ≤ w n := (Real.log_le_sub_one_of_pos hw0).trans (by linarith)
    have hs0 : 0 < Real.log n ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h6 _
    have hss : Real.log n ^ (1 / 2 : ℝ) * Real.log n ^ (1 / 2 : ℝ) = Real.log n := by
      rw [← Real.rpow_add h6]; norm_num
    refine (prob_le_mean_div (fun G _ => Nat.cast_nonneg _) (by positivity)).trans ?_
    calc _ ≤ Real.log n ^ (1 / 2 : ℝ) * (1 + 2 * w n) / 2 / (ε / 4 * Real.log n) := by
          rw [h9] at h8
          gcongr
          refine h8.trans ?_
          gcongr
      _ = Real.log n ^ (1 / 2 : ℝ) * (1 + 2 * w n) / 2 /
            (ε / 4 * (Real.log n ^ (1 / 2 : ℝ) * Real.log n ^ (1 / 2 : ℝ))) := by rw [hss]
      _ = 2 / ε * ((1 + 2 * w n) / Real.log n ^ (1 / 2 : ℝ)) := by field_simp; norm_num
      _ = _ := by
          simp only [w, Function.comp]
          field_simp
  have hP3 : Tendsto (fun n => prob n (N n) fun G =>
      ε / 4 * Real.log n ≤ |((∑ k ∈ Icc 3 (m n), cycleCount k G : ℕ) : ℝ) - μ n|) atTop
        (𝓝 0) := by
    have he : Tendsto (fun n => Real.exp B / w n ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hw)
    have hinv : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hu
    have hg : Tendsto (fun n : ℕ => 2 * (Real.exp B / w n ^ 3 * (μ n / Real.log n)) / (ε / 4) +
        4 * (μ n / Real.log n * (1 / Real.log n) +
          2 * (Real.exp B / w n ^ 3 * (μ n / Real.log n) ^ 2)) / (ε / 4) ^ 2) atTop
        (𝓝 (2 * (0 * (1 / 6)) / (ε / 4) +
          4 * (1 / 6 * 0 + 2 * (0 * (1 / 6) ^ 2)) / (ε / 4) ^ 2)) :=
      (((he.mul hμ).const_mul 2).div_const _).add
        ((((hμ.mul hinv).add ((he.mul (hμ.pow 2)).const_mul 2)).const_mul 4).div_const _)
    simp only [zero_mul, mul_zero, add_zero, zero_div] at hg
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ hg
    filter_upwards [hNup, hadm, hw.eventually_ge_atTop 1, hu.eventually_gt_atTop 0,
      eventually_ge_atTop 2] with n h2 h3 h5 h6 h7
    have hw0 : 0 < w n := by linarith
    have h8 := ShortCycles.ear_bound h7 h2 h5 (m := m n) (Nat.floor_le (by positivity))
    rw [← hB] at h8
    refine (ShortCycles.prob_abs_sub_mean_short_le (by omega) h3 h8 rfl
      (by positivity : 0 < ε / 4 * Real.log n)).trans (le_of_eq ?_)
    change 2 * (Real.exp B / w n ^ 3 * μ n) / (ε / 4 * Real.log n) +
      4 * (μ n + 2 * (Real.exp B / w n ^ 3 * μ n ^ 2)) / (ε / 4 * Real.log n) ^ 2 = _
    field_simp
  -- the conclusion
  have hlim := (hP1.add (hP2.add hP3)).const_sub 1
  rw [add_zero, add_zero, sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  have hμε : ∀ᶠ n in atTop, |μ n / Real.log n - 1 / 6| < ε / 4 := by
    have := hμ.eventually (Metric.ball_mem_nhds (1 / 6) (by positivity : 0 < ε / 4))
    simpa only [Metric.mem_ball, Real.dist_eq] using this
  filter_upwards [hadm, hranges, hu.eventually_gt_atTop 0, hμε] with n h1 h2 h3 h4
  obtain ⟨hm2, hmm, hmn, -⟩ := h2
  have h5 : (prob n (N n) fun G => ¬ |(allCycles G : ℝ) / Real.log n - 1 / 6| < ε) ≤
      (prob n (N n) fun G => ∃ k : ℕ, 3 ≤ k ∧ w n * (n : ℝ) ^ (1 / 3 : ℝ) < k ∧
        0 < cycleCount k G) + ((prob n (N n) fun G =>
          ε / 4 * Real.log n ≤ ((∑ k ∈ Ioc (m n) (m' n), cycleCount k G : ℕ) : ℝ)) +
        prob n (N n) fun G =>
          ε / 4 * Real.log n ≤ |((∑ k ∈ Icc 3 (m n), cycleCount k G : ℕ) : ℝ) - μ n|) := by
    refine (prob_mono fun G _ hG => ?_).trans ((prob_or_le _ _).trans
      (add_le_add le_rfl (prob_or_le _ _)))
    by_contra hcon
    push Not at hcon
    obtain ⟨h6, h7, h8⟩ := hcon
    refine hG ?_
    -- no cycle has an order greater than `m' n`
    have h9 : allCycles G = ∑ k ∈ Icc 3 (m n), cycleCount k G +
        ∑ k ∈ Ioc (m n) (m' n), cycleCount k G := by
      have h10 : Icc 3 (m' n) = Icc 3 (m n) ∪ Ioc (m n) (m' n) := by
        ext k; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      rw [allCycles_eq, ← sum_union (disjoint_left.2 fun k h h' => by
        rw [mem_Icc] at h; rw [mem_Ioc] at h'; omega), ← h10]
      refine (sum_subset (Icc_subset_Icc_right hmn) fun k hk hk' => ?_).symm
      have hk3 := (mem_Icc.1 hk).1
      have hkm : m' n < k := by
        by_contra h
        exact hk' (mem_Icc.2 ⟨hk3, not_lt.1 h⟩)
      exact Nat.le_zero.1 (h6 k hk3 (Nat.lt_of_floor_lt hkm))
    rw [h9]
    push_cast at h7 h8 ⊢
    set X := ∑ k ∈ Icc 3 (m n), (cycleCount k G : ℝ)
    set Y := ∑ k ∈ Ioc (m n) (m' n), (cycleCount k G : ℝ)
    have hY : 0 ≤ Y := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h10 : (X + Y) / Real.log n - 1 / 6 =
        (X - μ n) / Real.log n + Y / Real.log n + (μ n / Real.log n - 1 / 6) := by
      field_simp
      ring
    have h11 : |(X - μ n) / Real.log n| < ε / 4 := by
      rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3]
      exact h8
    have h12 : |Y / Real.log n| < ε / 4 := by
      rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3, abs_of_nonneg hY]
      exact h7
    rw [h10]
    refine (abs_add_three _ _ _).trans_lt ?_
    linarith
  rw [prob_not h1] at h5
  linarith

end Erdos1960
