module

public import Erdos1960.External.Berge1958.Cyclomatic
public import Erdos1960.External.Renyi1959Trees.Series
public import Erdos1960.Model.Exploration
public import Erdos1960.Section5.Theorem5a
public import Erdos1960.Section6.NewEdge
public import Erdos1960.Section6.Orders
public import Erdos1960.Section6.Paths
public import Erdos1960.Section6.Subcritical
public import Erdos1960.Section6.TreeSeries
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Section 6: the number of components

The mean number of components of `Γ_{n,N}`: `n - N + O(1)` for `N ~ cn` with `c < 1/2`,
`n - N + O(log n)` for `N ≤ n/2 + O(n^{2/3})`, and asymptotically `(n / 2c) (x(c) - x(c)²/2)` for
`c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- When `N = O(n)` there are more pairs of points than `N`, from some `n` on. -/
private theorem eventually_edges_le_choose_two
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    ∀ᶠ n in atTop, N n ≤ n.choose 2 := by
  obtain ⟨b, hb⟩ := hO.bound
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * b + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hb, h1] with n hb h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have h2 : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact_mod_cast h2

/-- When `N / n` has a limit, `N = O(n)`. -/
private theorem edges_isBigO_of_tendsto (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
  refine isBigO_of_div_tendsto_nhds ?_ c hN
  filter_upwards [eventually_gt_atTop 0] with n hn h
  exact absurd h (by positivity)

/-- **Section 6** (`eq:6.14:lower`). `ζ_{n,N} ≥ n - N`. -/
theorem le_components_add {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    n ≤ components G + N := by
  rw [mem_graphs] at hG
  subst hG
  refine External.Berge1958.edge_induction
    (P := fun G : SimpleGraph (Fin n) => n ≤ components G + G.edgeSet.ncard) ?_ ?_ G
  · have h := (SimpleGraph.isAcyclic_bot (V := Fin n)).ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_fin] at h
    exact (h.symm.trans (add_comm _ _)).le
  · intro G u v huv hn ih
    rw [External.Berge1958.ncard_edgeSet_sup_edge huv hn]
    by_cases h : G.Reachable u v
    · have := External.Berge1958.card_connectedComponent_sup_edge_of_reachable h
      unfold components at ih ⊢
      omega
    · have := External.Berge1958.card_connectedComponent_sup_edge_of_not_reachable h
      unfold components at ih ⊢
      omega

/-- `ζ_{n,N} ≤ n`. -/
private theorem components_le_points {n : ℕ} (G : SimpleGraph (Fin n)) : components G ≤ n := by
  have h := Nat.card_le_card_of_surjective G.connectedComponentMk Quot.mk_surjective
  rwa [Nat.card_fin] at h

/-- **Section 6** (`eq:6.5:edge`). A new edge either connects two components, and then lowers their
number by `1`, or it does not change this number and makes at least one new cycle. -/
theorem components_sup_edge {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (h : ¬ G.Adj u v) :
    (¬ G.Reachable u v ∧ components (G ⊔ SimpleGraph.edge u v) + 1 = components G) ∨
      (G.Reachable u v ∧ components (G ⊔ SimpleGraph.edge u v) = components G ∧
        allCycles G < allCycles (G ⊔ SimpleGraph.edge u v)) := by
  by_cases hr : G.Reachable u v
  · exact Or.inr ⟨hr, External.Berge1958.card_connectedComponent_sup_edge_of_reachable hr,
      allCycles_lt_sup_edge huv h hr⟩
  · exact Or.inl ⟨hr, External.Berge1958.card_connectedComponent_sup_edge_of_not_reachable hr⟩

/-- **(6.5)** (`eq:6.5`). `ζ_{n,N} - (n - N) ≤ H_{n,N}`. -/
theorem equation6_5 {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    components G + N ≤ n + allCycles G := by
  rw [mem_graphs] at hG
  subst hG
  refine External.Berge1958.edge_induction
    (P := fun G : SimpleGraph (Fin n) => components G + G.edgeSet.ncard ≤ n + allCycles G) ?_ ?_ G
  · have h := (SimpleGraph.isAcyclic_bot (V := Fin n)).ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_fin] at h
    exact ((add_comm _ _).trans h).le.trans (Nat.le_add_right _ _)
  · intro G u v huv hn ih
    rw [External.Berge1958.ncard_edgeSet_sup_edge huv hn]
    rcases components_sup_edge G huv hn with ⟨h, h1⟩ | ⟨h, h1, h2⟩
    · have h2 := allCycles_le_of_le (le_sup_left : G ≤ G ⊔ SimpleGraph.edge u v)
      omega
    · omega

/-- **Section 6** (`fn:2:number`), the footnote. `N - n + ζ_{n,N}` is the cyclomatic number
`ϰ*_{n,N}` of the random graph, the maximal number of independent cycles. -/
theorem cyclomaticNumber_graphs {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    IsGreatest {m | ∃ S : Finset (Fin n × Fin n → ℝ), #S = m ∧
      (∀ w ∈ S, ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧
        w = External.Berge1958.cycleVector p) ∧
      LinearIndependent ℝ (fun w : S => (w : Fin n × Fin n → ℝ))}
      (N + components G - n) := by
  have h := External.Berge1958.cyclomaticNumber (G := G)
  rwa [mem_graphs.1 hG, Nat.card_fin] at h

/-- The mean number of cycles of order `k` is at most `(2N/n)^k / 2k`, for every `k`. -/
theorem mean_cycleCount_le_pow_div {n N k : ℕ} (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) ≤ (2 * N / n : ℝ) ^ k / (2 * k) := by
  have h1 : n.descFactorial k ≤ (n - 1) ^ k := by
    induction k, hk using Nat.le_induction with
    | base =>
      rcases n with _ | _ | m
      · simp
      · simp [Nat.descFactorial]
      · simp only [Nat.descFactorial, Nat.add_sub_cancel]
        have : m + 1 + 1 - 2 = m := by omega
        rw [this]
        simp only [Nat.sub_zero, mul_one]
        nlinarith [Nat.zero_le m]
    | succ k hk ih =>
      rw [Nat.descFactorial_succ, pow_succ, mul_comm]
      exact Nat.mul_le_mul ih (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : (n.choose k : ℝ) * (k - 1).factorial = n.descFactorial k / k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, eq_div_iff hk0.ne',
      ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
    push_cast
    ring
  have h3 : ((n - 1 : ℕ) : ℝ) * ((N : ℝ) / n.choose 2) = 2 * N / n := by
    rcases Nat.lt_or_ge n 2 with h4 | h4
    · have : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt h4
      have : N = 0 := by omega
      simp [this]
    · have h5 : (1 : ℝ) < n := by exact_mod_cast h4
      rw [Nat.cast_choose_two, Nat.cast_sub (by omega), Nat.cast_one]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
  calc mean n N (fun G => (cycleCount k G : ℝ))
      = 1 / (2 * k) * (n.descFactorial k * edgeProb n N k) := by
        rw [mean_cycleCount hk h, mul_assoc (1 / 2 : ℝ), h2]
        field_simp
    _ ≤ 1 / (2 * k) * (((n - 1 : ℕ) : ℝ) ^ k * ((N : ℝ) / n.choose 2) ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul (by exact_mod_cast h1) (edgeProb_le h k) ?_ (by positivity)
        unfold edgeProb
        split_ifs <;> positivity
    _ = (2 * N / n : ℝ) ^ k / (2 * k) := by
        rw [← mul_pow, h3]
        ring

/-- The bound of the mean number of all cycles behind Theorem 5a, for every `N < n/2`. -/
theorem mean_allCycles_le_one_div {n N : ℕ} (h : N ≤ n.choose 2) (h2 : (2 * N / n : ℝ) < 1) :
    mean n N (fun G => (allCycles G : ℝ)) ≤ 1 / (1 - 2 * N / n) := by
  have h0 : (0 : ℝ) ≤ 2 * N / n := by positivity
  calc mean n N (fun G => (allCycles G : ℝ))
      = ∑ k ∈ Icc 3 n, mean n N (fun G => (cycleCount k G : ℝ)) := by
        rw [← mean_sum]
        exact mean_congr fun G _ => by rw [allCycles_eq]; push_cast; rfl
    _ ≤ ∑ k ∈ Icc 3 n, (2 * N / n : ℝ) ^ k := by
        refine sum_le_sum fun k hk => (mean_cycleCount_le_pow_div (mem_Icc.1 hk).1 h).trans ?_
        refine div_le_self (pow_nonneg h0 k) ?_
        have : (3 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.1 hk).1
        linarith
    _ ≤ ∑ k ∈ range (n + 1), (2 * N / n : ℝ) ^ k := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => pow_nonneg h0 k
        exact mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hk).2)
    _ ≤ 1 / (1 - 2 * N / n) := geom_sum_le_one_div_one_sub h0 h2 _

/-- **(6.5)** (`eq:6.5:mean`), for the mean values: `0 ≤ M(ζ_{n,N}) - (n - N) ≤ M(H_{n,N})`. -/
theorem equation6_5_mean {n N : ℕ} (h : N ≤ n.choose 2) :
    0 ≤ mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N) ∧
      mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N) ≤
        mean n N (fun G => (allCycles G : ℝ)) := by
  have h1 : mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N) =
      mean n N (fun G => (components G : ℝ) - ((n : ℝ) - N)) := by
    rw [mean_sub, mean_const h]
  rw [h1]
  constructor
  · refine mean_nonneg fun G hG => ?_
    have : (n : ℝ) ≤ components G + N := by exact_mod_cast le_components_add hG
    linarith
  · refine mean_mono fun G hG => ?_
    have : (components G : ℝ) + N ≤ n + allCycles G := by exact_mod_cast equation6_5 hG
    linarith

/-- **Theorem 6** (`thm:6`), (6.1). For `N / n` below a number less than `1/2`, the mean number of
components is `n - N + O(1)`, with a bound that depends only on this number. By (6.5) the difference
is at most the mean number of all cycles; the paper bounds it by Theorem 5a, and the bound
`1 / (1 - 2N/n)` that is used here, from the exact formula of (3.8), holds for all `n` and `N`. -/
theorem theorem6 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  refine ⟨1 / (1 - 2 * b), fun n N _ h hNb => ?_⟩
  have h1 : (2 * N / n : ℝ) ≤ 2 * b := by rw [mul_div_assoc]; linarith
  obtain ⟨h2, h3⟩ := equation6_5_mean h
  rw [abs_of_nonneg h2]
  refine h3.trans ((mean_allCycles_le_one_div h (by linarith)).trans ?_)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **Theorem 6** (`thm:6:critical`), (6.2). For `N ≤ n/2 + O(n^{2/3})` the mean number of
components is `n - N + O(log n)`. The paper assumes only `N ~ n/2`.

Departure from the paper: the paper deduces (6.2) from (6.5) and from the mean number of all
cycles, (5.2), but this mean value is not `O(log n)` for all these `N`, because rare graphs have
very many cycles. Here the edges are added one after another, as in the proof of (6.5), and in place
of all the new cycles only the steps in which the new edge joins two points of one component are
counted. Such a step has probability at most `8 M(∑_v |C(v)|) / n²`. For `t = (n - s)/2` edges with
`s ≥ n^{2/3}` this is `O(1/s)`, by counting the paths of `Γ_{n,t}`, and the sum over these steps is
`O(log n)`. In each of the other `O(n^{2/3})` steps it is `O(n^{-2/3})`. -/
theorem theorem6_critical {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
      fun n : ℕ => Real.log n := by
  obtain ⟨C, hC, hS⟩ := mean_sum_componentSize_le a
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hpow : ∀ᶠ n : ℕ in atTop, (|a| + 1) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h1.eventually_ge_atTop (|a| + 1), eventually_gt_atTop 0] with n h1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (|a| + 1) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = n := by rw [← Real.rpow_add hn']; norm_num
  refine IsBigO.of_bound (16 + 8 * C * (|a| + 1)) ?_
  filter_upwards [hN, hlog, hpow, eventually_ge_atTop 14] with n hN hlog hpow hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn14 : (14 : ℝ) ≤ n := by exact_mod_cast hn
  set y : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hay : a * y ≤ |a| * y := mul_le_mul_of_nonneg_right (le_abs_self a) hy0.le
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  -- the number of pairs that are not yet edges
  have hMN : (n : ℝ) ^ 2 / 8 ≤ (n.choose 2 : ℝ) - N n := by
    rw [hM]
    nlinarith
  have hNM : N n ≤ n.choose 2 := by
    have : (N n : ℝ) ≤ n.choose 2 := by nlinarith [sq_nonneg (n : ℝ)]
    exact_mod_cast this
  have hy3 : y ^ 3 = (n : ℝ) ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]
    norm_num
  have hy2 : (n : ℝ) ^ (4 / 3 : ℝ) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  -- the probability that the new edge joins two points of one component
  have hterm : ∀ t ∈ range (N n),
      mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤
        8 / (n : ℝ) ^ 2 * mean n t (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) := by
    intro t ht
    have ht' : (t : ℝ) ≤ N n := by exact_mod_cast (mem_range.1 ht).le
    have h1 : mean n t (fun G => (#(innerPairs G) : ℝ)) ≤
        mean n t (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) :=
      mean_mono fun G _ => by exact_mod_cast card_innerPairs_le G
    have h2 : 0 ≤ mean n t (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) :=
      mean_nonneg fun G _ => by positivity
    rw [div_mul_eq_mul_div, mul_comm (8 : ℝ), ← div_div_eq_mul_div]
    exact div_le_div₀ h2 h1 (by positivity) (by linarith)
  have hA : ∀ t ∈ (range (N n)).filter (fun t : ℕ => 2 * (t : ℝ) + y ≤ n),
      mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤
        8 * ((n - 2 * t : ℕ) : ℝ)⁻¹ := by
    intro t ht
    obtain ⟨ht, hty⟩ := mem_filter.1 ht
    have h2t : 2 * t < n := by
      have : (2 * t : ℝ) < n := by linarith
      exact_mod_cast this
    refine (hterm t ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (mean_sum_componentSize_le_div
      ((mem_range.1 ht).le.trans hNM) h2t) (by positivity)).trans (le_of_eq ?_)
    have : (0 : ℝ) < n - 2 * t := by linarith
    rw [Nat.cast_sub h2t.le]
    push_cast
    field_simp
  have hB : ∀ t ∈ (range (N n)).filter (fun t : ℕ => ¬ 2 * (t : ℝ) + y ≤ n),
      mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤ 8 * C / y := by
    intro t ht
    have ht := (mem_filter.1 ht).1
    have ht' : (t : ℝ) ≤ N n := by exact_mod_cast (mem_range.1 ht).le
    refine (hterm t ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (hS n t (by omega) ((mem_range.1 ht).le.trans hNM)
      (ht'.trans hN)) (by positivity)).trans (le_of_eq ?_)
    rw [hy2, ← hy3]
    field_simp
  have hcardB : (#((range (N n)).filter (fun t : ℕ => ¬ 2 * (t : ℝ) + y ≤ n)) : ℝ) ≤
      (|a| + 1) * y := by
    have h1 : (range (N n)).filter (fun t : ℕ => ¬ 2 * (t : ℝ) + y ≤ n) ⊆
        Ico ⌈((n : ℝ) - y) / 2⌉₊ (N n) := by
      intro t ht
      obtain ⟨ht, hty⟩ := mem_filter.1 ht
      exact mem_Ico.2 ⟨Nat.ceil_le.2 (by linarith), mem_range.1 ht⟩
    have h2 : (#((range (N n)).filter (fun t : ℕ => ¬ 2 * (t : ℝ) + y ≤ n)) : ℝ) ≤
        ((N n - ⌈((n : ℝ) - y) / 2⌉₊ : ℕ) : ℝ) := by
      have := card_le_card h1
      rw [Nat.card_Ico] at this
      exact_mod_cast this
    refine h2.trans ?_
    rcases le_total ⌈((n : ℝ) - y) / 2⌉₊ (N n) with h3 | h3
    · rw [Nat.cast_sub h3]
      have := Nat.le_ceil (((n : ℝ) - y) / 2)
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h3, Nat.cast_zero]
      positivity
  have hharm : ∑ t ∈ (range (N n)).filter (fun t : ℕ => 2 * (t : ℝ) + y ≤ n),
      ((n - 2 * t : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log n := by
    refine le_trans ?_ (harmonic_le_one_add_log n)
    rw [harmonic_eq_sum_Icc]
    push_cast
    have h2t : ∀ t ∈ (range (N n)).filter (fun t : ℕ => 2 * (t : ℝ) + y ≤ n), 2 * t < n := by
      intro t ht
      have : (2 * t : ℝ) < n := by linarith [(mem_filter.1 ht).2]
      exact_mod_cast this
    rw [← sum_image (s := (range (N n)).filter (fun t : ℕ => 2 * (t : ℝ) + y ≤ n))
      (g := fun t => n - 2 * t) (f := fun j : ℕ => ((j : ℝ))⁻¹)]
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => by positivity
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
      have := h2t t ht
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro t ht t' ht' heq
      have h1 := h2t t ht
      have h2 := h2t t' ht'
      simp only at heq
      omega
  have hsum : ∑ t ∈ range (N n),
      mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤
        8 * (1 + Real.log n) + 8 * C * (|a| + 1) := by
    rw [← sum_filter_add_sum_filter_not (range (N n)) (fun t : ℕ => 2 * (t : ℝ) + y ≤ n)]
    refine add_le_add ((sum_le_sum hA).trans ?_) ?_
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hharm (by norm_num)
    · refine (sum_le_card_nsmul _ _ _ hB).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcardB (by positivity)).trans (le_of_eq ?_)
      field_simp
  have hpos := (equation6_5_mean hNM).1
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by linarith), mean_components_eq hNM,
    add_sub_cancel_left]
  refine hsum.trans ?_
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC.le)
    (by positivity : (0 : ℝ) ≤ |a| + 1)]

/-- **(6.8)** (`eq:6.8`). For `N / n` below a number less than `1/2`, the mean number of components
that are trees is `n - N + O(1)` as well: it is the sum of (2.18) over all orders `k`, and by (6.6)
this sum is `(n²/2N) (2N/n - (2N/n)²/2) + O(1)`. The paper's (2.18) is for a fixed order; it is used
here with an error that is uniform for `k² ≤ N`, and the trees of greater order are bounded by
`∑ k M(τ_k) ≤ n`. -/
theorem equation6_8 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_sum_mean_treeCount_sub_le hb
  refine ⟨C, fun n N hn h hNb => ?_⟩
  rw [sum_Icc_one_eq_sum_range]
  exact hC n N hn h hNb

/-- **(6.9)** (`eq:6.9`). The number of components of order greater than `A` is at most `n / A`. -/
theorem equation6_9 {n : ℕ} (G : SimpleGraph (Fin n)) {A : ℝ} (hA : 0 < A) :
    ({C : G.ConnectedComponent | A < C.supp.ncard}.ncard : ℝ) ≤ n / A :=
  (le_div_iff₀ hA).2 (ncard_large_mul_le G A)

/-- **(6.9)** (`eq:6.9:mean`). The mean number of components differs from the mean number of
components of order at most `A` by `O(n / A)`. -/
theorem equation6_9_mean (n N : ℕ) {A : ℝ} (hA : 0 < A) :
    |mean n N (fun G => (components G : ℝ)) - mean n N (fun G =>
      ({C : G.ConnectedComponent | C.supp.ncard ≤ A}.ncard : ℝ))| ≤ n / A := by
  have h1 : ∀ G : SimpleGraph (Fin n), (components G : ℝ) -
      ({C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A}.ncard : ℝ) =
        ({C : G.ConnectedComponent | A < C.supp.ncard}.ncard : ℝ) := by
    intro G
    have h2 := Set.ncard_add_ncard_compl {C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A}
      (Set.toFinite _) (Set.toFinite _)
    have h3 : {C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A}ᶜ =
        {C : G.ConnectedComponent | A < C.supp.ncard} := by
      ext C
      simp
    rw [h3] at h2
    rw [components, ← h2]
    push_cast
    ring
  have h0 : 0 ≤ (n : ℝ) / A := by positivity
  rw [← mean_sub, mean_congr fun G _ => h1 G, abs_of_nonneg (mean_nonneg fun G _ => by positivity)]
  rcases le_or_gt N (n.choose 2) with h | h
  · exact (mean_mono fun G _ => equation6_9 G hA).trans (mean_const h _).le
  · have : #(graphs n N) = 0 := by rw [card_graphs, Nat.choose_eq_zero_of_lt h]
    rw [mean, this, Nat.cast_zero, div_zero]
    exact h0

/-- **Section 6** (`eq:6.10:bounded`). The mean number of components of a fixed order `k` which
contain at least `k` edges is bounded when `N = O(n)`. -/
theorem mean_components_edges_ge {k : ℕ} (hk : 1 ≤ k)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G =>
      (({C : G.ConnectedComponent | C.supp.ncard = k ∧ k ≤ edgesOf C}.ncard : ℕ) : ℝ)) =O[atTop]
      fun n => ((N n : ℝ) / n) ^ k := by
  refine IsBigO.of_bound (4 ^ k * ((k + 1).choose 2).choose k) ?_
  filter_upwards [eventually_edges_le_choose_two hO, eventually_ge_atTop 2] with n h hn
  rw [Real.norm_of_nonneg (mean_nonneg fun G _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact mean_denseCount_le hk hn h

/-- The components of order at most `A` that are not trees have a bounded mean number, and those of
order greater than `A` are at most `n / A`. -/
private theorem exists_mean_components_sub_le
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) {A : ℕ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, mean n (N n) (fun G => (components G : ℝ)) -
      ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) ≤ K + n / A := by
  obtain ⟨b, hb⟩ := hO.bound
  refine ⟨∑ k ∈ Icc 1 A, 4 ^ k * ((k + 1).choose 2).choose k * |b| ^ k,
    sum_nonneg fun k _ => by positivity, ?_⟩
  filter_upwards [hb, eventually_edges_le_choose_two hO, eventually_ge_atTop 2] with n hb h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hb' : (N n : ℝ) / n ≤ |b| := (div_le_iff₀ hn').2
    (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self b) hn'.le))
  have h1 : mean n (N n) (fun G => (components G : ℝ)) ≤
      ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) +
        ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (denseCount k G : ℝ)) + n / A := by
    refine (mean_mono fun G _ => components_le_add hA G).trans (le_of_eq ?_)
    rw [mean_add, mean_add, mean_const h, mean_sum, mean_sum]
  have h2 : ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (denseCount k G : ℝ)) ≤
      ∑ k ∈ Icc 1 A, 4 ^ k * ((k + 1).choose 2).choose k * |b| ^ k := by
    refine sum_le_sum fun k hk => (mean_denseCount_le (mem_Icc.1 hk).1 hn h).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' k) (by positivity)
  linarith

/-- **(6.10)** (`eq:6.10:difference`), the step behind it: `M(ζ_{n,N}) - ∑ M(τ_k) = o(n)` when
`N ~ cn`, by (6.9) with a number `A` that can be chosen arbitrarily large. -/
theorem tendsto_mean_components_sub (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) (fun G => (components G : ℝ)) -
      ∑ k ∈ Icc 1 n, mean n (N n) fun G => (treeCount k G : ℝ)) / n) atTop (𝓝 0) := by
  have hO := edges_isBigO_of_tendsto hN
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / ε)
  have hA0 : (0 : ℝ) < A := lt_trans (by positivity) hA
  obtain ⟨K, hK, h1⟩ := exists_mean_components_sub_le hO (by exact_mod_cast hA0 : 0 < A)
  have h2 : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h1, h2.eventually_lt_const (half_pos hε), eventually_ge_atTop A,
    eventually_gt_atTop 0] with n h1 h2 hAn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) ≤
      ∑ k ∈ Icc 1 n, mean n (N n) (fun G => (treeCount k G : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hAn) fun k _ _ =>
      mean_nonneg fun G _ => Nat.cast_nonneg _
  have h4 : ∑ k ∈ Icc 1 n, mean n (N n) (fun G => (treeCount k G : ℝ)) ≤
      mean n (N n) (fun G => (components G : ℝ)) := by
    rw [← mean_sum]
    exact mean_mono fun G _ => by exact_mod_cast sum_treeCount_le_components (Icc 1 n) G
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (by linarith) hn'.le)]
  calc _ ≤ (K + n / A) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
    _ = K / n + 1 / A := by field_simp
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add h2 ?_
        rw [div_lt_iff₀ hA0]
        rw [div_lt_iff₀ hε] at hA
        linarith
    _ = ε := by ring

/-- **(6.12)** (`eq:6.12:series`), with the sum of the series in place of its value: when `N ~ cn`
with `c > 0`, `M(ζ_{n,N}) / n` tends to `(1/2c) ∑ k^{k-2} (2c e^{-2c})^k / k!`. -/
theorem tendsto_mean_components_div (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * treeSeries (2 * c))) := by
  have h1 := (tendsto_mean_components_sub hN).add (tendsto_sum_mean_treeCount hc hN
    (eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN)))
  rw [zero_add] at h1
  exact h1.congr fun n => by rw [← add_div, sub_add_cancel]

/-- Two sequences divided by `n` with the same positive limit are asymptotically equal. -/
private theorem isEquivalent_of_tendsto_div {f g : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : Tendsto (fun n => f n / n) atTop (𝓝 L)) (hg : Tendsto (fun n => g n / n) atTop (𝓝 L)) :
    f ~[atTop] g := by
  refine isEquivalent_of_tendsto_one ?_
  have h := hf.div hg hL.ne'
  rw [div_self hL.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  exact div_div_div_cancel_right₀ this _ _

private theorem treeSeries_limit_pos (hc : 0 < c) : 0 < 1 / (2 * c) * treeSeries (2 * c) :=
  mul_pos (by positivity) (treeSeries_pos (by linarith))

/-- **(6.10)** (`eq:6.10`). `M(ζ_{n,N}) ~ ∑ M(τ_k)` when `N ~ cn`. -/
theorem equation6_10 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (components G : ℝ)) ~[atTop] fun n =>
      ∑ k ∈ Icc 1 n, mean n (N n) fun G => (treeCount k G : ℝ) :=
  isEquivalent_of_tendsto_div (treeSeries_limit_pos hc) (tendsto_mean_components_div hc hN)
    (tendsto_sum_mean_treeCount hc hN (eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN)))

/-- **(6.11)** (`eq:6.11`). -/
theorem equation6_11 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (components G : ℝ)) ~[atTop] fun n =>
      (n : ℝ) ^ 2 / (2 * N n) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
        (2 * N n / n * Real.exp (-(2 * N n / n))) ^ (k + 1) := by
  refine isEquivalent_of_tendsto_div (treeSeries_limit_pos hc)
    (tendsto_mean_components_div hc hN) ?_
  have h1 : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop (𝓝 (2 * c)) :=
    (hN.const_mul 2).congr fun n => (mul_div_assoc _ _ _).symm
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).div h1 (by positivity)).mul (tendsto_treeSeries
    (Eventually.of_forall fun n => by positivity) h1)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  have h3 : ∀ S : ℝ, n / (2 * N n) * S = (n : ℝ) ^ 2 / (2 * N n) * S / n := by
    intro S
    rcases eq_or_ne (N n : ℝ) 0 with h | h
    · simp [h]
    · field_simp
  rw [Pi.div_apply, one_div_div, h3, treeSeries]

/-- **Theorem 6** (`thm:6:supercritical`), (6.3). If `N(n) ~ cn` with `c > 1/2`, then
`M(ζ_{n,N(n)}) / n` tends to `(1 / 2c) (x(c) - x(c)² / 2)`. -/
theorem theorem6_supercritical (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) := by
  have hc0 : 0 < c := by linarith
  rw [← treeSeries_two_mul hc0]
  exact tendsto_mean_components_div hc0 hN

/-- **(6.13)** (`eq:6.13`). The function `z(c)`. -/
noncomputable def z (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then 1 - c else 1 / (2 * c) * (x c - x c ^ 2 / 2)

/-- The two formulas of (6.13) agree for `0 < c ≤ 1/2`, where `x(c) = 2c`. -/
theorem z_eq (hc : 0 < c) : z c = 1 / (2 * c) * (x c - x c ^ 2 / 2) := by
  rw [z]
  split_ifs with h
  · rw [x_eq_two_mul hc.le h]
    field_simp
  · rfl

/-- **(6.13)** (`eq:6.13:limit`). `M(ζ_{n,N(n)}) / n` tends to `z(c)` when `N(n) / n` tends to
`c ≥ 0`. -/
theorem equation6_13 (hc : 0 ≤ c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop (𝓝 (z c)) := by
  rcases hc.eq_or_lt with rfl | hc
  · -- `n - N ≤ ζ ≤ n`
    have h1 : z 0 = 1 := by norm_num [z]
    have h2 : Tendsto (fun n => 1 - (N n : ℝ) / n) atTop (𝓝 1) := by simpa using hN.const_sub 1
    rw [h1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN),
        eventually_gt_atTop 0] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
      linarith [(equation6_5_mean h).1]
    · filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN),
        eventually_gt_atTop 0] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_one hn']
      exact (mean_mono fun G _ => by exact_mod_cast components_le_points G).trans
        (mean_const h _).le
  · rw [z_eq hc, ← treeSeries_two_mul hc]
    exact tendsto_mean_components_div hc hN

/-- The function `Ψ(g, c) = g - g log g - c (2g - g²)`, linear in `c`, whose greatest value for
`0 < g ≤ 1` is `z(c)` when `c ≥ 1/2`. -/
private noncomputable def tangent (g c : ℝ) : ℝ :=
  g - g * Real.log g - c * (2 * g - g ^ 2)

/-- The fraction `g = x(c) / 2c` of the points that belong to trees satisfies `log g = -2c (1 - g)`,
and it is `1` only for `c = 1/2`. -/
private theorem treeFraction_spec (hc : 1 / 2 ≤ c) :
    0 < x c / (2 * c) ∧ x c / (2 * c) ≤ 1 ∧ (x c / (2 * c) = 1 → c = 1 / 2) ∧
      Real.log (x c / (2 * c)) = -(2 * c * (1 - x c / (2 * c))) := by
  have hc0 : 0 < c := by linarith
  rcases hc.eq_or_lt with rfl | hc
  · rw [x_eq_two_mul (by norm_num) le_rfl]
    norm_num
  · obtain ⟨⟨h0, h1, h2⟩, -⟩ := x_eq_root hc0 hc.ne'
    have h3 : x c / (2 * c) < 1 := by rw [div_lt_one (by positivity)]; linarith
    refine ⟨by positivity, h3.le, fun h => absurd h h3.ne, ?_⟩
    have h4 := congrArg Real.log h2
    rw [Real.log_mul h0.ne' (Real.exp_ne_zero _), Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp] at h4
    rw [Real.log_div h0.ne' (by positivity)]
    have h5 : 2 * c * (1 - x c / (2 * c)) = 2 * c - x c := by field_simp
    rw [h5]
    linarith

private theorem z_eq_tangent (hc : 1 / 2 ≤ c) : z c = tangent (x c / (2 * c)) c := by
  have hc0 : 0 < c := by linarith
  rw [z_eq hc0, tangent, (treeFraction_spec hc).2.2.2]
  field_simp
  ring

/-- `Ψ(g, c)` has its greatest value at `g = x(c) / 2c` alone: its derivative `-log g - 2c (1 - g)`
is a strictly convex function of `g` that vanishes there and at `1`. -/
private theorem tangent_lt (hc : 1 / 2 ≤ c) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hne : g ≠ x c / (2 * c)) : tangent g c < z c := by
  rw [z_eq_tangent hc]
  obtain ⟨h0, h1, h2, h3⟩ := treeFraction_spec hc
  set g₀ := x c / (2 * c) with hg₀
  have hderiv : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y => tangent y c) (-(Real.log y + 2 * c * (1 - y))) y := by
    intro y hy
    have h4 := ((hasDerivAt_id y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_log hy.ne'))).sub
      ((((hasDerivAt_id y).const_mul 2).sub (hasDerivAt_pow 2 y)).const_mul c)
    refine h4.congr_deriv ?_
    simp only [id]
    field_simp
    push_cast
    ring
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn (fun y => tangent y c) (Set.Icc a b) :=
    fun a b ha y hy => (hderiv y (ha.trans_le hy.1)).continuousAt.continuousWithinAt
  -- the sign of the derivative
  have hconc : ∀ {a b y : ℝ}, 0 < a → a < y → y < b → 0 ≤ Real.log a + 2 * c * (1 - a) →
      0 ≤ Real.log b + 2 * c * (1 - b) → 0 < Real.log y + 2 * c * (1 - y) := by
    intro a b y ha hay hyb hla hlb
    have hab : 0 < b - a := by linarith
    have h4 := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 ha)
      (Set.mem_Ioi.2 (ha.trans (hay.trans hyb))) (hay.trans hyb).ne
      (div_pos (sub_pos.2 hyb) hab) (div_pos (sub_pos.2 hay) hab)
      (by field_simp; ring)
    have h5 : ((b - y) / (b - a)) • a + ((y - a) / (b - a)) • b = y := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [h5] at h4
    simp only [smul_eq_mul] at h4
    have h6 : 2 * c * (1 - y) = (b - y) / (b - a) * (2 * c * (1 - a)) +
        (y - a) / (b - a) * (2 * c * (1 - b)) := by
      field_simp
      ring
    have h7 := mul_nonneg (div_pos (sub_pos.2 hyb) hab).le hla
    have h8 := mul_nonneg (div_pos (sub_pos.2 hay) hab).le hlb
    rw [mul_add] at h7 h8
    linarith
  have hl0 : Real.log g₀ + 2 * c * (1 - g₀) = 0 := by rw [h3]; ring
  have hl1 : Real.log 1 + 2 * c * (1 - 1) = 0 := by rw [Real.log_one]; ring
  rcases lt_or_gt_of_ne hne with h | h
  · -- `Ψ` increases up to `g₀`
    refine strictMonoOn_of_deriv_pos (convex_Icc g g₀) (hcont g g₀ hg0) (fun y hy => ?_)
      (Set.left_mem_Icc.2 h.le) (Set.right_mem_Icc.2 h.le) h
    rw [interior_Icc] at hy
    have hy0 : 0 < y := hg0.trans hy.1
    rw [(hderiv y hy0).deriv, neg_pos]
    rcases h1.eq_or_lt with h4 | h4
    · have h5 := h2 h4
      have h6 := Real.log_lt_sub_one_of_pos hy0 (hy.2.trans_eq h4).ne
      rw [h5]
      linarith
    · by_contra h5
      exact (hconc hy0 hy.2 h4 (not_lt.1 h5) hl1.ge).ne' hl0
  · -- and decreases from `g₀` onward
    refine strictAntiOn_of_deriv_neg (convex_Icc g₀ g) (hcont g₀ g h0) (fun y hy => ?_)
      (Set.left_mem_Icc.2 h.le) (Set.right_mem_Icc.2 h.le) h
    rw [interior_Icc] at hy
    rw [(hderiv y (h0.trans hy.1)).deriv, neg_neg_iff_pos]
    exact hconc h0 hy.1 (hy.2.trans_le hg1) hl0.ge hl1.ge

private theorem treeFraction_injective {c d : ℝ} (hc : 1 / 2 ≤ c) (hd : 1 / 2 ≤ d)
    (h : x c / (2 * c) = x d / (2 * d)) : c = d := by
  obtain ⟨-, h1, h2, h3⟩ := treeFraction_spec hc
  obtain ⟨-, -, h2', h3'⟩ := treeFraction_spec hd
  rw [← h] at h2' h3'
  rcases h1.eq_or_lt with h4 | h4
  · rw [h2 h4, h2' h4]
  · rw [h3] at h3'
    have : 0 < 1 - x c / (2 * c) := by linarith
    have h5 := mul_right_cancel₀ this.ne' (neg_injective h3')
    linarith

/-- **Section 6** (`eq:6.13:slowly`). From `c = 1/2` onward `z(c)` decreases more and more slowly.
-/
theorem z_strictAntiOn_strictConvexOn :
    StrictAntiOn z (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici (1 / 2)) z := by
  have hbelow : ∀ c d : ℝ, c < d → d ≤ 1 / 2 → z d < z c := by
    intro c d hcd hd
    rw [z, z, ite_eq_left hd, ite_eq_left (hcd.le.trans hd)]
    linarith
  have habove : ∀ c d : ℝ, 1 / 2 ≤ c → c < d → z d < z c := by
    intro c d hc hcd
    have hd := hc.trans hcd.le
    obtain ⟨h0, h1, -, -⟩ := treeFraction_spec hd
    refine lt_trans ?_ (tangent_lt hc h0 h1 fun h => hcd.ne' (treeFraction_injective hd hc h))
    rw [z_eq_tangent hd]
    set g := x d / (2 * d)
    have h2 : 0 < 2 * g - g ^ 2 := by nlinarith
    have h3 := mul_lt_mul_of_pos_right hcd h2
    unfold tangent
    linarith
  constructor
  · intro c _ d _ hcd
    rcases le_total d (1 / 2) with hd | hd
    · exact hbelow c d hcd hd
    · rcases le_or_gt (1 / 2) c with hc | hc
      · exact habove c d hc hcd
      · rcases hd.eq_or_lt with rfl | hd
        · exact hbelow c _ hcd le_rfl
        · exact (habove _ d le_rfl hd).trans (hbelow c _ hc le_rfl)
  · refine ⟨convex_Ici _, fun c hc d hd hcd a b ha hb hab => ?_⟩
    rw [Set.mem_Ici] at hc hd
    simp only [smul_eq_mul]
    set e := a * c + b * d with he
    have he2 : 1 / 2 ≤ e := by nlinarith
    have hec : e ≠ c := by
      intro h
      have h1 : b * (d - c) = 0 := by
        have : a = 1 - b := by linarith
        rw [he, this] at h
        linarith
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exact hb.ne' h1
      · exact hcd (by linarith)
    have hed : e ≠ d := by
      intro h
      have h1 : a * (c - d) = 0 := by
        have : b = 1 - a := by linarith
        rw [he, this] at h
        linarith
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exact ha.ne' h1
      · exact hcd (by linarith)
    obtain ⟨h0, h1, -, -⟩ := treeFraction_spec he2
    have h2 := tangent_lt hc h0 h1 fun h => hec (treeFraction_injective he2 hc h)
    have h3 := tangent_lt hd h0 h1 fun h => hed (treeFraction_injective he2 hd h)
    rw [z_eq_tangent he2]
    set g := x e / (2 * e)
    have h4 : tangent g e = a * tangent g c + b * tangent g d := by
      unfold tangent
      have : b = 1 - a := by linarith
      rw [he, this]
      ring
    rw [h4]
    exact add_lt_add (mul_lt_mul_of_pos_left h2 ha) (mul_lt_mul_of_pos_left h3 hb)

/-- **(6.14)** (`eq:6.14`). If `N(n) ~ cn` with `0 < c < 1/2`, then the number of components differs
from `n - N(n)` by less than `ω_n`, with probability tending to `1`, for any `ω_n` tending
arbitrarily slowly to infinity. -/
theorem equation6_14 (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => |(components G : ℝ) - n + N n| < ω n) atTop (𝓝 1) := by
  obtain ⟨b, hcb, hb⟩ := exists_between hc'
  obtain ⟨C, hC⟩ := theorem6 hb
  -- `ζ - (n - N) ≥ 0`, and its mean value is at most `C`
  have h1 : ∀ᶠ n in atTop, 1 - C / ω n ≤
      prob n (N n) fun G => |(components G : ℝ) - n + N n| < ω n := by
    filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN),
      hN.eventually_lt_const hcb, eventually_gt_atTop 0, hω.eventually_gt_atTop 0]
      with n h hNb hn hωn
    have h2 := prob_not h fun G => ω n ≤ (components G : ℝ) - (n - N n)
    have h3 : ∀ G ∈ graphs n (N n), 0 ≤ (components G : ℝ) - (n - N n) := by
      intro G hG
      have : (n : ℝ) ≤ components G + N n := by exact_mod_cast le_components_add hG
      linarith
    have h4 := prob_le_mean_div h3 hωn
    rw [mean_sub, mean_const h] at h4
    have h5 : prob n (N n) (fun G => |(components G : ℝ) - n + N n| < ω n) =
        prob n (N n) fun G => ¬ ω n ≤ (components G : ℝ) - (n - N n) := by
      refine prob_congr fun G hG => ?_
      have h6 : (components G : ℝ) - n + N n = components G - (n - N n) := by ring
      rw [h6, abs_of_nonneg (h3 G hG), not_le]
    rw [h5, h2]
    have h7 := (le_abs_self _).trans (hC n (N n) hn h hNb.le)
    have h8 := div_le_div_of_nonneg_right h7 hωn.le
    linarith
  have h2 : Tendsto (fun n => 1 - C / ω n) atTop (𝓝 1) := by
    simpa using (hω.const_div_atTop C).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds h1
    (Eventually.of_forall fun n => prob_le_one _)

/-- When `N ~ cn` with `c > 0`, the variance of the number of the isolated trees of order at most
`A` is `O(n)`. -/
theorem variance_sum_treeCount_le (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (A : ℕ) :
    ∃ K : ℝ, ∀ᶠ n in atTop,
      variance n (N n) (fun G => ∑ k ∈ Icc 1 A, (treeCount k G : ℝ)) ≤ K * n := by
  obtain ⟨C, hC, hmean⟩ := mean_treeCount_le
  obtain ⟨D, hD, hcov⟩ := abs_pairMean_sub_le (half_pos hc) (2 * c)
  refine ⟨A * C + A * (A * (D * (A * A * C * C))), ?_⟩
  filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN),
    hN.eventually_const_lt (half_lt_self hc), hN.eventually_lt_const (by linarith : c < 2 * c),
    eventually_ge_atTop (A * A), eventually_gt_atTop 0] with n h hNa hNb hnA hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hNa
  rw [div_lt_iff₀ hn'] at hNb
  have hM0 : ∀ k, 0 ≤ mean n (N n) (fun G => (treeCount k G : ℝ)) := fun k =>
    mean_nonneg fun G _ => Nat.cast_nonneg _
  have hM : ∀ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) ≤ C * n := by
    intro k hk
    refine (hmean n (N n) k (mem_Icc.1 hk).1 h).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    refine div_le_self hn'.le (Real.one_le_rpow ?_ (by norm_num))
    exact_mod_cast (mem_Icc.1 hk).1
  have hcast : ∀ k ∈ Icc 1 A, (k : ℝ) ≤ A := fun k hk => by exact_mod_cast (mem_Icc.1 hk).2
  have hcard : (#(Icc 1 A) : ℝ) = A := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have h1 := variance_sum_treeCount h (Icc 1 A) fun _ => 1
  simp only [one_mul, one_pow] at h1
  rw [h1, add_mul]
  refine add_le_add ?_ ?_
  · refine (sum_le_card_nsmul _ _ _ hM).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, hcard, mul_assoc]
  · have h2 : ∀ j ∈ Icc 1 A, ∀ k ∈ Icc 1 A, pairMean n (N n) j k -
        mean n (N n) (fun G => (treeCount j G : ℝ)) * mean n (N n) (fun G => (treeCount k G : ℝ)) ≤
          D * (A * A * C * C) * n := by
      intro j hj k hk
      have hjk : (j : ℝ) * k ≤ A * A :=
        mul_le_mul (hcast j hj) (hcast k hk) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hAn : (A : ℝ) * A ≤ n := by exact_mod_cast hnA
      refine (le_abs_self _).trans ((hcov n (N n) j k (mem_Icc.1 hj).1 (mem_Icc.1 hk).1 h hNa.le
        hNb.le (hjk.trans hAn)).trans ?_)
      calc D * ((j : ℝ) * k / n) * (mean n (N n) (fun G => (treeCount j G : ℝ)) *
            mean n (N n) (fun G => (treeCount k G : ℝ)))
          ≤ D * (A * A / n) * ((C * n) * (C * n)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hjk hn'.le) hD.le)
              (mul_le_mul (hM j hj) (hM k hk) (hM0 k) (by positivity))
              (mul_nonneg (hM0 j) (hM0 k)) (by positivity)
        _ = _ := by field_simp
    refine (sum_le_card_nsmul _ _ _ fun j hj => sum_le_card_nsmul _ _ _ (h2 j hj)).trans
      (le_of_eq ?_)
    rw [nsmul_eq_mul, nsmul_eq_mul, hcard]
    ring

/-- The variance of a sum is at most twice the sum of the variances. -/
private theorem variance_le_two_mul_add {n N : ℕ} (X T : SimpleGraph (Fin n) → ℝ) :
    variance n N X ≤ 2 * variance n N T + 2 * variance n N fun G => X G - T G := by
  simp only [variance, mean_sub]
  rw [← mean_const_mul, ← mean_const_mul, ← mean_add]
  refine mean_mono fun G _ => ?_
  nlinarith [sq_nonneg ((T G - mean n N T) - (X G - T G - (mean n N X - mean n N T)))]

/-- **(6.15)** (`eq:6.15:variance`), the estimate of the variance behind it: `D²(ζ_{n,N}) = o(n²)`
when `N ~ cn` with `c > 0`. The number of components is `T + R`, where `T` is the number of the
isolated trees of order at most `A`, whose variance is `O(n)`, and `R ≤ n` is the number of the
other components, whose variance is at most `M(R²) ≤ n M(R)`. By (6.9), `M(R) ≤ n/A + O(1)`, where
`A` can be chosen arbitrarily large. -/
theorem variance_components_isLittleO (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => variance n (N n) fun G => (components G : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ 2 := by
  have hO := edges_isBigO_of_tendsto hN
  refine isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := exists_nat_gt (4 / ε)
  have hA0 : (0 : ℝ) < A := lt_trans (by positivity) hA
  have hA1 : 2 / (A : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hε] at hA
    rw [div_lt_iff₀ hA0]
    linarith
  obtain ⟨K, -, hsub⟩ := exists_mean_components_sub_le hO (by exact_mod_cast hA0 : 0 < A)
  obtain ⟨K', hvar⟩ := variance_sum_treeCount_le hc hN A
  have hK : Tendsto (fun n : ℕ => 2 * (K' + K) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_edges_le_choose_two hO, hsub, hvar,
    hK.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n h hsub hvar hK hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let T : SimpleGraph (Fin n) → ℝ := fun G => ∑ k ∈ Icc 1 A, (treeCount k G : ℝ)
  have hT0 : ∀ G, 0 ≤ T G := fun G => sum_nonneg fun k _ => Nat.cast_nonneg _
  have hTle : ∀ G : SimpleGraph (Fin n), T G ≤ components G := fun G => by
    have h1 : ∑ k ∈ Icc 1 A, (treeCount k G : ℝ) ≤ components G := by
      exact_mod_cast sum_treeCount_le_components (Icc 1 A) G
    exact h1
  -- the other components
  have hR : variance n (N n) (fun G => (components G : ℝ) - T G) ≤ n * (K + n / A) := by
    rw [variance_eq h]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    have h1 : mean n (N n) (fun G => ((components G : ℝ) - T G) ^ 2) ≤
        n * mean n (N n) (fun G => (components G : ℝ) - T G) := by
      rw [← mean_const_mul]
      refine mean_mono fun G _ => ?_
      have h2 : (components G : ℝ) ≤ n := by exact_mod_cast components_le_points G
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith [hT0 G]) (sub_nonneg.2 (hTle G))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
    rw [mean_sub, mean_sum]
    exact hsub
  rw [Real.norm_of_nonneg (variance_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc variance n (N n) (fun G => (components G : ℝ))
      ≤ 2 * variance n (N n) T + 2 * variance n (N n) (fun G => (components G : ℝ) - T G) :=
        variance_le_two_mul_add _ T
    _ ≤ 2 * (K' * n) + 2 * (n * (K + n / A)) :=
        add_le_add (mul_le_mul_of_nonneg_left hvar zero_le_two)
          (mul_le_mul_of_nonneg_left hR zero_le_two)
    _ = (2 * (K' + K) / n + 2 / A) * (n : ℝ) ^ 2 := by
        field_simp
        ring
    _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **(6.15)** (`eq:6.15`). If `N(n) ~ cn` with `c ≥ 1/2`, then for any `ε > 0` the quotient
`ζ_{n,N(n)} / n` differs from `(1 / 2c) (x(c) - x(c)² / 2)` by less than `ε`, with probability
tending to `1`. It follows from Theorem 6, the estimate of the variance and the inequality of
Chebyshev. -/
theorem equation6_15 (hc : 1 / 2 ≤ c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G =>
      |(components G : ℝ) / n - 1 / (2 * c) * (x c - x c ^ 2 / 2)| < ε) atTop (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  set L : ℝ := 1 / (2 * c) * (x c - x c ^ 2 / 2) with hL
  -- the mean value
  have hmean : Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop (𝓝 L) := by
    rcases hc.eq_or_lt with h | h
    · rw [hL, ← treeSeries_two_mul hc0]
      exact tendsto_mean_components_div hc0 hN
    · exact theorem6_supercritical h hN
  -- the inequality of Chebyshev
  have hvar : Tendsto (fun n => 1 - 4 / ε ^ 2 *
      ((variance n (N n) fun G => (components G : ℝ)) / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using ((variance_components_isLittleO hc0 hN).tendsto_div_nhds_zero.const_mul
      (4 / ε ^ 2)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hvar tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN),
    hmean.eventually (Metric.ball_mem_nhds L (half_pos hε)), eventually_gt_atTop 0]
    with n h hmean hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean' : |(mean n (N n) fun G => (components G : ℝ)) / n - L| < ε / 2 := hmean
  have h1 := prob_abs_sub_mean_le (n := n) (N := N n) (fun G => (components G : ℝ))
    (by positivity : 0 < ε / 2 * n)
  have h2 : (variance n (N n) fun G => (components G : ℝ)) / (ε / 2 * n) ^ 2 =
      4 / ε ^ 2 * ((variance n (N n) fun G => (components G : ℝ)) / (n : ℝ) ^ 2) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 := prob_not h fun G =>
    ε / 2 * n ≤ |(components G : ℝ) - mean n (N n) fun G => (components G : ℝ)|
  refine le_trans (by linarith) (h3.symm.le.trans (prob_mono fun G _ hG => ?_))
  rw [not_le] at hG
  have h4 : (components G : ℝ) / n - L =
      ((components G : ℝ) - mean n (N n) fun G => (components G : ℝ)) / n +
        ((mean n (N n) fun G => (components G : ℝ)) / n - L) := by ring
  have h5 : |((components G : ℝ) - mean n (N n) fun G => (components G : ℝ)) / n| < ε / 2 := by
    rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact hG
  rw [h4]
  refine (abs_add_le _ _).trans_lt ?_
  linarith

end Erdos1960
