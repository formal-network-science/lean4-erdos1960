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
public import Erdos1960.Section6.Window
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Section 6: the number of components

The mean number of components of `Γ_{n,N}`: `n - N + O(1)` for `N ~ cn` with `c < 1/2`,
`n - N + O(log n)` for `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})`, and asymptotically
`(n / 2c) (x(c) - x(c)²/2)` for `c > 1/2`. -/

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
is at most the mean number of all cycles. This number increases with `N`, and for `N ~ b'n`, where
`b < b' < 1/2`, it tends to a limit by Theorem 5a. -/
theorem theorem6 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  obtain ⟨b', hb', hb2⟩ := exists_between (max_lt hb (by norm_num : (0 : ℝ) < 1 / 2))
  have hbb : b < b' := (le_max_left _ _).trans_lt hb'
  have hb0 : 0 < b' := (le_max_right _ _).trans_lt hb'
  have hN' : Tendsto (fun n : ℕ => ((⌊b' * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 b') :=
    (tendsto_nat_floor_mul_div_atTop hb0.le).comp tendsto_natCast_atTop_atTop
  set L : ℝ := 1 / 2 * Real.log (1 / (1 - 2 * b')) - b' - b' ^ 2
  have h5 := (theorem5a hb0 hb2 hN').eventually_le_const (lt_add_one L)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (h5.and (eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN')))
  refine ⟨max (L + 1) n₀, fun n N hn h hNb => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h2, h3⟩ := equation6_5_mean h
  rw [abs_of_nonneg h2]
  rcases le_or_gt n₀ n with h4 | h4
  · obtain ⟨h5, h6⟩ := hn₀ n h4
    refine le_trans (h3.trans ?_) (h5.trans (le_max_left _ _))
    refine mean_mono_edges (Nat.le_floor ?_) h6 fun G H hGH => ?_
    · exact ((div_le_iff₀ hn').1 hNb).trans (mul_le_mul_of_nonneg_right hbb.le hn'.le)
    · exact_mod_cast allCycles_le_of_le hGH
  · -- the finitely many small `n`
    refine le_trans ?_ (le_max_right _ _)
    have h7 : mean n N (fun G => (components G : ℝ)) ≤ n :=
      (mean_mono fun G _ => by exact_mod_cast components_le_points G).trans (mean_const h _).le
    have h8 : (N : ℝ) ≤ n := by
      have := (div_le_iff₀ hn').1 hNb
      nlinarith
    have h9 : (n : ℝ) ≤ n₀ := by exact_mod_cast h4.le
    linarith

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

/-- An explicit bound of the mean number of all cycles, for every `N < n/2`. -/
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

/-- An explicit constant in (6.1), for every `N < n/2`: the mean number of components differs from
`n - N` by at most `1 / (1 - 2N/n)`. This follows from (6.5) and the exact mean numbers (3.8) of the
cycles of every order, without a limit. -/
theorem abs_mean_components_sub_le_one_div {n N : ℕ} (h : N ≤ n.choose 2)
    (h2 : (2 * N / n : ℝ) < 1) :
    |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ 1 / (1 - 2 * N / n) := by
  obtain ⟨h3, h4⟩ := equation6_5_mean h
  rw [abs_of_nonneg h3]
  exact h4.trans (mean_allCycles_le_one_div h h2)

/-- The probability that the edge that follows `Γ_{n,t}` joins two points of one component is at
most `8 M(∑_v |C(v)|) / n²`, if at least `n²/8` pairs are not yet edges. -/
private theorem mean_innerPairs_div_le {n t : ℕ} (hn : 0 < n)
    (h : (n : ℝ) ^ 2 / 8 ≤ (n.choose 2 : ℝ) - t) :
    mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤
      8 / (n : ℝ) ^ 2 * mean n t (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : mean n t (fun G => (#(innerPairs G) : ℝ)) ≤
      mean n t (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) :=
    mean_mono fun G _ => by exact_mod_cast card_innerPairs_le G
  have h2 : 0 ≤ mean n t (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) :=
    mean_nonneg fun G _ => by positivity
  rw [div_mul_eq_mul_div, mul_comm (8 : ℝ), ← div_div_eq_mul_div]
  exact div_le_div₀ h2 h1 (by positivity) h

/-- An explicit bound in (6.2), for every `N ≤ n/2`: the mean number of components is at most
`n - N + 8 (1 + log n)`. The edges are added one after another, as in the proof of (6.5), and in
place of the new cycles the steps in which the new edge joins two points of one component are
counted. For `t` edges the probability of such a step is at most `8 / (n - 2t)`, by counting the
paths of `Γ_{n,t}`. -/
theorem mean_components_sub_le_log {n N : ℕ} (hn : 3 ≤ n) (h2 : 2 * N ≤ n) :
    mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N) ≤ 8 * (1 + Real.log n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2' : 2 * (N : ℝ) ≤ n := by exact_mod_cast h2
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hNM : N ≤ n.choose 2 := by
    have : (N : ℝ) ≤ n.choose 2 := by rw [hM]; nlinarith
    exact_mod_cast this
  have h2t : ∀ t ∈ range N, 2 * t < n := fun t ht => by
    have := mem_range.1 ht
    omega
  have h1 : ∀ t ∈ range N, mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤
      8 * ((n - 2 * t : ℕ) : ℝ)⁻¹ := by
    intro t ht
    have h3 : (2 * t : ℝ) < n := by exact_mod_cast h2t t ht
    refine (mean_innerPairs_div_le (by omega) (by rw [hM]; nlinarith)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mean_sum_componentSize_le_div
      ((mem_range.1 ht).le.trans hNM) (h2t t ht)) (by positivity)).trans (le_of_eq ?_)
    have : (0 : ℝ) < n - 2 * t := by linarith
    rw [Nat.cast_sub (h2t t ht).le]
    push_cast
    field_simp
  have hharm : ∑ t ∈ range N, ((n - 2 * t : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log n := by
    refine le_trans ?_ (harmonic_le_one_add_log n)
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [← sum_image (s := range N) (g := fun t => n - 2 * t) (f := fun j : ℕ => ((j : ℝ))⁻¹)]
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => by positivity
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
      have := h2t t ht
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro t ht t' ht' heq
      have h1 := h2t t ht
      have h2 := h2t t' ht'
      simp only at heq
      omega
  rw [mean_components_eq hNM, add_sub_cancel_left]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hharm (by norm_num)

/-- **Theorem 6** (`thm:6:critical`), (6.2). For `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})` the mean
number of components is `n - N + O(log n)`.

The paper assumes only `N ~ n/2`. Then (6.2) is false (`theorem6_critical_fails`): the limit in
(6.3) is greater than `1 - c` for `c > 1/2`, so that the difference is of the order `n` for
`N ~ cn`, and it is not `O(log n)` if `N / n` tends to `1/2` from above slowly enough. For
`N = n/2 + s` the formula (6.3) gives about `(16/3) s³/n²` when `s/n` is small, and this is
`O(log n)` only for `s = O(n^{2/3} (log n)^{1/3})`.

Departure from the paper: the paper deduces (6.2) from (6.5) and from the mean number of all
cycles, (5.2). For `N ≤ n/2` this is done here too. For greater `N` the mean number of all cycles is
not `O(log n)` for all these `N`, because rare graphs have very many cycles. The edges after the
first `n/2` are therefore added one after another, as in the proof of (6.5), and in place of all the
new cycles only the steps in which the new edge joins two points of one component are counted. Such
a step has probability at most `8 M(∑_v |C(v)|) / n²`, which is `O(n^{-2/3} (log n)^{2/3})`, and
there are `O(n^{2/3} (log n)^{1/3})` steps. -/
theorem theorem6_critical {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ)) :
    (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
      fun n : ℕ => Real.log n := by
  obtain ⟨C, hC, hS⟩ := mean_sum_componentSize_le_log a
  -- (5.2) for `n/2` edges
  have hhalf : ∀ n : ℕ, ((n / 2 : ℕ) : ℝ) ≤ n / 2 ∧ (n : ℝ) / 2 ≤ (n / 2 : ℕ) + 1 / 2 := by
    intro n
    have h1 : 2 * (n / 2) ≤ n := by omega
    have h2 : n ≤ 2 * (n / 2) + 1 := by omega
    have h1' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  have h52 : (fun n : ℕ => mean n (n / 2) fun G => (allCycles G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / 4 * Real.log n := by
    refine theorem5a_critical (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
    obtain ⟨h2, h3⟩ := hhalf n
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := (h52.isBigO.trans (isBigO_const_mul_self (1 / 4 : ℝ) _ _)).bound
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlogn : ∀ᶠ n : ℕ in atTop, (|a| + 1) ^ 3 * Real.log n ≤ n := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (by positivity : 0 < ((|a| + 1) ^ 3)⁻¹)
    filter_upwards [h1, hlog] with n h1 h2
    simp only [Function.comp_apply, id] at h1
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg _),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    linarith
  refine IsBigO.of_bound (K + 8 * C * (|a| + 1)) ?_
  filter_upwards [hN, hS, hK, hlog, hlogn, eventually_ge_atTop 14] with n hN hS hK hlog hlogn hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn14 : (14 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 < Real.log n := by linarith
  set y : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) with hy
  set w : ℝ := Real.log n ^ (1 / 3 : ℝ) with hw
  have hy0 : 0 < y := by positivity
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by norm_num)
  have hw1 : 1 ≤ w := Real.one_le_rpow hlog (by norm_num)
  have hw3 : w ^ 3 = Real.log n := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]; norm_num
  have hy3 : y ^ 3 = (n : ℝ) ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast]
    norm_num
  have hyw : 1 ≤ y * w := one_le_mul_of_one_le_of_one_le hy1 hw1
  have hay : a * y * w ≤ |a| * (y * w) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
  have hpow : (|a| + 1) * (y * w) ≤ n := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hn0.le ?_
    calc ((|a| + 1) * (y * w)) ^ 3 = (n : ℝ) ^ 2 * ((|a| + 1) ^ 3 * Real.log n) := by
          rw [mul_pow, mul_pow, hy3, hw3]; ring
      _ ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_left hlogn (by positivity)
      _ = (n : ℝ) ^ 3 := by ring
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  -- the number of pairs that are not yet edges
  have hMN : (n : ℝ) ^ 2 / 8 ≤ (n.choose 2 : ℝ) - N n := by
    rw [hM]
    nlinarith
  have hNM : N n ≤ n.choose 2 := by
    have : (N n : ℝ) ≤ n.choose 2 := by nlinarith [sq_nonneg (n : ℝ)]
    exact_mod_cast this
  obtain ⟨hh1, hh2⟩ := hhalf n
  have hHM : n / 2 ≤ n.choose 2 := by
    have : ((n / 2 : ℕ) : ℝ) ≤ n.choose 2 := by rw [hM]; nlinarith
    exact_mod_cast this
  -- the steps after the first `n/2` edges
  have hstep : ∀ t ∈ Ico (n / 2) (N n),
      mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤ 8 * C * w ^ 2 / y := by
    intro t ht
    have ht' : (t : ℝ) ≤ N n := by exact_mod_cast (mem_Ico.1 ht).2.le
    refine (mean_innerPairs_div_le (by omega) (by linarith)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hS t (ht'.trans hN)) (by positivity)).trans (le_of_eq ?_)
    rw [← hy3]
    field_simp
  have hcard : (#(Ico (n / 2) (N n)) : ℝ) ≤ (|a| + 1) * (y * w) := by
    rw [Nat.card_Ico]
    rcases le_total (n / 2) (N n) with h3 | h3
    · rw [Nat.cast_sub h3]
      linarith
    · rw [Nat.sub_eq_zero_of_le h3, Nat.cast_zero]
      positivity
  have hsum : ∑ t ∈ Ico (n / 2) (N n),
      mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) ≤
        8 * C * (|a| + 1) * Real.log n := by
    refine (sum_le_card_nsmul _ _ _ hstep).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    rw [← hw3]
    field_simp
  -- the first `n/2` edges, by (6.5) and (5.2)
  have hmain : mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n) ≤
      mean n (n / 2) (fun G => (allCycles G : ℝ)) + ∑ t ∈ Ico (n / 2) (N n),
        mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) := by
    rcases le_total (N n) (n / 2) with h3 | h3
    · rw [Ico_eq_empty_of_le h3, sum_empty, add_zero]
      refine (equation6_5_mean hNM).2.trans (mean_mono_edges h3 hHM fun G H hGH => ?_)
      exact_mod_cast allCycles_le_of_le hGH
    · have h4 := (equation6_5_mean hHM).2
      rw [mean_components_eq hHM] at h4
      rw [mean_components_eq hNM, ← sum_range_add_sum_Ico _ h3]
      linarith
  rw [Real.norm_of_nonneg (mean_nonneg fun G _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg hlog0.le] at hK
  rw [Real.norm_of_nonneg (equation6_5_mean hNM).1, Real.norm_of_nonneg hlog0.le]
  linarith

/-- (6.2) for `N ≤ n/2 + O(n^{2/3})`. -/
theorem theorem6_critical_window {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
      fun n : ℕ => Real.log n := by
  refine theorem6_critical (a := |a|) ?_
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hN, hlog] with n hN hlog
  have h1 : a * (n : ℝ) ^ (2 / 3 : ℝ) ≤ |a| * (n : ℝ) ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
  have h2 : |a| * (n : ℝ) ^ (2 / 3 : ℝ) ≤
      |a| * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog (by norm_num))
  linarith

/-- **(6.7)** (`eq:6.7`). For `0 ≤ y ≤ 1/e` the series `∑ k^{k-1} y^k / k!` converges. Its sum `x`
satisfies `x e^{-x} = y`, and it can be characterized as the only solution of this equation with
`0 < x ≤ 1` (for `y = 0`, where `x = 0`, as the only one with `0 ≤ x ≤ 1`). -/
theorem equation6_7 {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ Real.exp (-1)) :
    ∃ x : ℝ, HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial * y ^ (k + 1)) x ∧
      (0 ≤ x ∧ x ≤ 1 ∧ x * Real.exp (-x) = y) ∧ (0 < y → 0 < x) ∧
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * Real.exp (-u) = y → u = x := by
  obtain ⟨x, hx, h⟩ := Real.bijOn_mul_exp_neg.surjOn (Set.mem_Icc.2 ⟨hy, hy1⟩)
  simp only at h
  refine ⟨x, h ▸ Real.hasSum_treeFunction hx.1 hx.2, ⟨hx.1, hx.2, h⟩, fun hy0 => ?_,
    fun u hu hu1 hu2 => Real.bijOn_mul_exp_neg.injOn ⟨hu, hu1⟩ hx (hu2.trans h.symm)⟩
  refine hx.1.lt_of_ne fun h0 => ?_
  rw [← h, ← h0, zero_mul] at hy0
  exact hy0.false

/-- **(6.8)** (`eq:6.8:trees`), for the trees. For `N / n` below a number less than `1/2`, the mean
number of components that are trees is `n - N + O(1)`: it is the sum of (2.18) over all orders `k`,
and by (6.6) this sum is `(n²/2N) (2N/n - (2N/n)²/2) + O(1)`.

Departure from the paper: the paper's (2.18) is for a fixed order, which does not give an error
`O(1)` for the sum over all orders. It is used here with an error that is uniform for `k² ≤ N`, and
the trees of greater order are bounded by `∑ k M(τ_k) ≤ n`. -/
theorem equation6_8_trees {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n →
    N ≤ n.choose 2 → (N : ℝ) / n ≤ b →
      |∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_sum_mean_treeCount_sub_le hb
  refine ⟨C, fun n N hn h hNb => ?_⟩
  rw [sum_Icc_one_eq]
  exact hC n N hn h hNb

/-- The isolated trees are components, `∑ M(τ_k) ≤ M(ζ_{n,N})`. -/
private theorem sum_mean_treeCount_le_mean_components (n N : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, mean n N (fun G => (treeCount k G : ℝ)) ≤
      mean n N (fun G => (components G : ℝ)) := by
  rw [← mean_sum]
  exact mean_mono fun G _ => by exact_mod_cast sum_treeCount_le_components s G

/-- **(6.8)** (`eq:6.8`). For `N / n` below a number less than `1/2`,
`M(ζ_{n,N}) = (n²/2N) (2N/n - 4N²/2n²) + O(1) = n - N + O(1)`, where the first formula supposes
`N > 0`. By (6.8) for the trees both hold for `∑ M(τ_k)` in place of `M(ζ_{n,N})`. Each of the
other components contains a point that does not belong to an isolated tree, so that their mean
number is at most `n - M(V_{n,N})`, which is `O(1)` by (4.18). -/
theorem equation6_8 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      (0 < N → |mean n N (fun G => (components G : ℝ)) -
        (n : ℝ) ^ 2 / (2 * N) * (2 * N / n - 4 * (N : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2))| ≤ C) ∧
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  obtain ⟨C₁, h1⟩ := equation6_8_trees hb
  obtain ⟨C₂, h2⟩ := equation4_18 hb
  refine ⟨C₁ + C₂, fun n N hn h hNb => ?_⟩
  have key : |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C₁ + C₂ := by
    have h3 := abs_le.1 (h1 n N hn h hNb)
    have h4 := h2 n N hn h hNb
    have h5 := sum_mean_treeCount_le_mean_components n N (Icc 1 n)
    have h6 : mean n N (fun G => (components G : ℝ)) + mean n N (fun G => (treePoints G : ℝ)) ≤
        n + ∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) := by
      rw [← mean_add, ← mean_sum, ← mean_const h (n : ℝ), ← mean_add]
      exact mean_mono fun G _ => by exact_mod_cast components_add_treePoints_le G
    have h7 := mean_treePoints_le n N
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun hN => ?_, key⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : (n : ℝ) ^ 2 / (2 * N) * (2 * N / n - 4 * (N : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2)) = n - N := by
    field_simp
    ring
  rwa [h3]

/-- **Section 6** (`eq:6.8:second-proof`), the second proof of the first part of Theorem 6: (6.8)
gives (6.1). -/
theorem theorem6_second_proof {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n →
    N ≤ n.choose 2 → (N : ℝ) / n ≤ b →
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  obtain ⟨C, hC⟩ := equation6_8 hb
  exact ⟨C, fun n N hn h hNb => (hC n N hn h hNb).2⟩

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

/-- By (6.9), all components but the isolated trees of order at most `A` have a mean number of at
most `n/A + O(1)`: those of order at most `A` are, for each order, bounded in the mean. -/
private theorem exists_mean_components_sub_le
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) {A : ℕ} (hA : 0 < A) :
    ∃ K : ℝ, ∀ᶠ n in atTop, mean n (N n) (fun G => (components G : ℝ)) -
      ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) ≤ K + n / A := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  obtain ⟨b, hb⟩ := hO.bound
  have h1 : ∀ k ∈ Icc 1 A, (fun n => mean n (N n) (fun G => (denseCount k G : ℝ))) =O[atTop]
      fun _ => (1 : ℝ) := by
    intro k hk
    refine (mean_components_edges_ge (mem_Icc.1 hk).1 hO).trans (IsBigO.of_bound (|b| ^ k) ?_)
    filter_upwards [hb, eventually_gt_atTop 0] with n hb hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
    rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn').2
      (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self b) hn'.le))) k
  obtain ⟨K, hK⟩ := (IsBigO.sum h1).bound
  refine ⟨K, ?_⟩
  filter_upwards [hK] with n hK
  rw [norm_one, mul_one, Finset.sum_apply] at hK
  have h2 := (abs_le.1 (equation6_9_mean n (N n) hA')).2
  have h3 : mean n (N n) (fun G =>
      ({C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A}.ncard : ℝ)) ≤
        ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) +
          ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (denseCount k G : ℝ)) := by
    rw [← mean_sum, ← mean_sum, ← mean_add]
    exact mean_mono fun G _ => by exact_mod_cast ncard_order_le_add A G
  have h4 := (le_abs_self _).trans hK
  linarith

/-- The step from (6.9) to (6.10): `M(ζ_{n,N}) - ∑ M(τ_k) = o(n)` when `N ~ cn`, by (6.9) with a
number `A` that can be chosen arbitrarily large. -/
theorem tendsto_mean_components_sub (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) (fun G => (components G : ℝ)) -
      ∑ k ∈ Icc 1 n, mean n (N n) fun G => (treeCount k G : ℝ)) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / ε)
  have hA0 : (0 : ℝ) < A := lt_trans (by positivity) hA
  obtain ⟨K, h1⟩ := exists_mean_components_sub_le (edges_isBigO_of_tendsto hN)
    (by exact_mod_cast hA0 : 0 < A)
  have h2 : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h1, h2.eventually_lt_const (half_pos hε), eventually_ge_atTop A,
    eventually_gt_atTop 0] with n h1 h2 hAn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ)) ≤
      ∑ k ∈ Icc 1 n, mean n (N n) (fun G => (treeCount k G : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hAn) fun k _ _ =>
      mean_nonneg fun G _ => Nat.cast_nonneg _
  have h4 := sum_mean_treeCount_le_mean_components n (N n) (Icc 1 n)
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (by linarith) hn'.le)]
  calc _ ≤ (K + n / A) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
    _ = K / n + 1 / A := by field_simp
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add h2 ?_
        rw [div_lt_iff₀ hA0]
        rw [div_lt_iff₀ hε] at hA
        linarith
    _ = ε := by ring

/-- Two sequences whose difference is `o(n)` are asymptotically equal if one of them is at least of
the order `n`. -/
private theorem isEquivalent_of_tendsto_sub_div {f g : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ᶠ n : ℕ in atTop, δ * (n : ℝ) ≤ g n)
    (h : Tendsto (fun n => (f n - g n) / n) atTop (𝓝 0)) : f ~[atTop] g := by
  have h1 : (fun n => f n - g n) =o[atTop] fun n : ℕ => (n : ℝ) := by
    refine (isLittleO_iff_tendsto' ?_).2 h
    filter_upwards [eventually_gt_atTop 0] with n hn h0
    exact absurd h0 (by positivity)
  refine h1.trans_isBigO (IsBigO.of_bound δ⁻¹ ?_)
  filter_upwards [hg] with n hg
  have h2 : 0 ≤ δ * (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (h2.trans hg),
    inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
  exact hg

/-- **(6.10)** (`eq:6.10`). `M(ζ_{n,N}) ~ ∑ M(τ_k)` when `N ~ cn`. By (6.9) the difference is at
most `n/A + O(1)` for every `A`, hence `o(n)`, and the mean number of the isolated points alone is
of the order `n`. -/
theorem equation6_10 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (components G : ℝ)) ~[atTop] fun n =>
      ∑ k ∈ Icc 1 n, mean n (N n) fun G => (treeCount k G : ℝ) := by
  have h1 := equation4_10 le_rfl hc hN
  set L : ℝ := 1 / (2 * c) * (((1 : ℕ) : ℝ) ^ (1 - 2) / (1 : ℕ).factorial *
    (2 * c * Real.exp (-2 * c)) ^ 1)
  have hL : 0 < L := by positivity
  refine isEquivalent_of_tendsto_sub_div (half_pos hL) ?_ (tendsto_mean_components_sub hN)
  filter_upwards [h1.eventually_const_le (half_lt_self hL), eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hn'] at h1
  exact h1.trans (single_le_sum (f := fun k => mean n (N n) fun G => (treeCount k G : ℝ))
    (fun k _ => mean_nonneg fun G _ => Nat.cast_nonneg _) (mem_Icc.2 ⟨le_rfl, hn⟩))

/-- By (6.9), the mean number of the isolated trees of order greater than `A` is at most `n/A`. -/
private theorem sum_mean_treeCount_sub_le {n N A : ℕ} (h : N ≤ n.choose 2) (hA : 0 < A)
    (hAn : A ≤ n) :
    0 ≤ ∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) -
        ∑ k ∈ Icc 1 A, mean n N (fun G => (treeCount k G : ℝ)) ∧
      ∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) -
        ∑ k ∈ Icc 1 A, mean n N (fun G => (treeCount k G : ℝ)) ≤ n / A := by
  have h1 : ∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) -
      ∑ k ∈ Icc 1 A, mean n N (fun G => (treeCount k G : ℝ)) =
        ∑ k ∈ Ioc A n, mean n N (fun G => (treeCount k G : ℝ)) := by
    have h2 := sum_Ioc_consecutive (fun k => mean n N fun G => (treeCount k G : ℝ))
      (Nat.zero_le A) hAn
    have h3 : ∀ m, Ioc 0 m = Icc 1 m := fun m => rfl
    rw [h3, h3] at h2
    linarith
  rw [h1]
  refine ⟨sum_nonneg fun k _ => mean_nonneg fun G _ => Nat.cast_nonneg _, ?_⟩
  rw [← mean_sum]
  refine (mean_mono fun G _ => ?_).trans (mean_const h _).le
  refine le_trans ?_ (equation6_9 G (by exact_mod_cast hA : (0 : ℝ) < A))
  exact_mod_cast sum_Ioc_treeCount_le A n G

/-- For a fixed order `k` and `N ~ cn`, (2.18) gives `M(τ_k) = M_{n,N} + o(n)`. -/
private theorem tendsto_mean_treeCount_sub {k : ℕ} (hk : 1 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) (fun G => (treeCount k G : ℝ)) - treeMean k n (N n)) / n)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := equation2_18 hk
  have hn1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hpos : ∀ᶠ n in atTop, 0 < N n := by
    filter_upwards [hN.eventually_const_lt hc] with n h
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at h
  -- the relative error of (2.18) tends to `0`
  have herr : Tendsto (fun n => error 1 n (N n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) * ((N n : ℝ) / n)⁻¹ +
        ((N n : ℝ) / n) ^ 2 * (1 / n)) atTop (𝓝 (0 * c⁻¹ + c ^ 2 * 0)) :=
      (hn1.mul (hN.inv₀ hc.ne')).add ((hN.pow 2).mul hn1)
    rw [zero_mul, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hN0
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hN0' : (N n : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [error]; field_simp; push_cast; ring
  have hmain : Tendsto (fun n => m k (2 * N n / n)) atTop (𝓝 (m k (2 * c))) := by
    have h1 : Continuous (m k) := by unfold m; fun_prop
    exact (h1.tendsto _).comp ((hN.const_mul 2).congr fun n => (mul_div_assoc _ _ _).symm)
  have h1 := (herr.const_mul C).mul hmain
  rw [mul_zero, zero_mul] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN), hpos,
    herr.eventually_le_const one_pos, eventually_gt_atTop 0] with n h2 h3 h4 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  refine (hC n (N n) h3 h2 h4).trans (le_of_eq ?_)
  rw [treeMean]
  ring

/-- The step from (6.10) to (6.11): `∑ M(τ_k)` differs by `o(n)` from the right side of (6.11), when
`N ~ cn`. For each fixed order `k` this is (2.18), and the terms with `k > A` have a sum of at most
`n/A` on both sides, where `A` can be chosen arbitrarily large. -/
theorem tendsto_sum_mean_treeCount_sub (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ k ∈ Icc 1 n, mean n (N n) (fun G => (treeCount k G : ℝ)) -
      (n : ℝ) ^ 2 / (2 * N n) * treeSeries (2 * N n / n)) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / ε)
  have hA0 : (0 : ℝ) < A := lt_trans (by positivity) hA
  have hA1 : 0 < A := by exact_mod_cast hA0
  have h1 : Tendsto (fun n => ∑ k ∈ Icc 1 A,
      (mean n (N n) (fun G => (treeCount k G : ℝ)) - treeMean k n (N n)) / n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Icc 1 A) fun k hk =>
      tendsto_mean_treeCount_sub (mem_Icc.1 hk).1 hc hN
  have hpos : ∀ᶠ n in atTop, 0 < N n := by
    filter_upwards [hN.eventually_const_lt hc] with n h
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at h
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε), hpos, eventually_ge_atTop A,
    eventually_gt_atTop 0, eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN)]
    with n h1 hN0 hAn hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [dist_zero_right, ← sum_div, sum_sub_distrib] at h1
  rw [dist_zero_right]
  obtain ⟨h2, h3⟩ := sum_mean_treeCount_sub_le h hA1 hAn
  obtain ⟨h4, h5⟩ := treeSeries_sub_sum_le hn hN0 hA1
  set T := ∑ k ∈ Icc 1 n, mean n (N n) (fun G => (treeCount k G : ℝ))
  set T' := ∑ k ∈ Icc 1 A, mean n (N n) (fun G => (treeCount k G : ℝ))
  set S := (n : ℝ) ^ 2 / (2 * N n) * treeSeries (2 * N n / n)
  set S' := ∑ k ∈ Icc 1 A, treeMean k n (N n)
  have h6 : |(T - T') - (S - S')| ≤ n / A := abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : (T - S) / n = (T' - S') / n + ((T - T') - (S - S')) / n := by ring
  have h8 : |((T - T') - (S - S')) / n| < ε / 2 := by
    rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    refine h6.trans_lt ?_
    rw [div_lt_iff₀ hA0]
    rw [div_lt_iff₀ hε] at hA
    nlinarith
  rw [h7]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at *
  linarith

/-- **(6.11)** (`eq:6.11`). When `N ~ cn`, the mean number of components is asymptotically
`(n²/2N) ∑ k^{k-2} (2N/n e^{-2N/n})^k / k!`, by (6.10) and (2.18). -/
theorem equation6_11 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (components G : ℝ)) ~[atTop] fun n =>
      (n : ℝ) ^ 2 / (2 * N n) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
        (2 * N n / n * Real.exp (-(2 * N n / n))) ^ (k + 1) := by
  refine (equation6_10 hc hN).trans (isEquivalent_of_tendsto_sub_div
    (Real.exp_pos (-(2 * (c + 1)))) ?_ (tendsto_sum_mean_treeCount_sub hc hN))
  -- the first term of the series is of the order `n`
  filter_upwards [hN.eventually_const_lt hc, hN.eventually_le_const (lt_add_one c),
    eventually_gt_atTop 0] with n h0 h1 hn
  have hN0 : 0 < N n := by
    refine Nat.pos_of_ne_zero fun h => ?_
    simp [h] at h0
  have h2 := (treeSeries_sub_sum_le hn hN0 one_pos).1
  rw [Icc_self, sum_singleton] at h2
  have h3 : treeMean 1 n (N n) = n * Real.exp (-(2 * (N n / n))) := by
    simp [treeMean, m, mul_div_assoc]
  have h4 : Real.exp (-(2 * (c + 1))) ≤ Real.exp (-(2 * (N n / n))) :=
    Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-(2 * (c + 1))) * (n : ℝ) ≤ treeMean 1 n (N n) := by
        rw [h3, mul_comm]
        exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) ^ 2 / (2 * N n) * treeSeries (2 * N n / n) := by linarith

/-- When `N ~ cn` with `c > 0`, `M(ζ_{n,N}) / n` tends to `(1/2c) (x(c) - x(c)²/2)`: by (6.6) the
right side of (6.11) is `(n²/2N) (x(N/n) - x(N/n)²/2)`, and `x(c)` is a continuous function. -/
theorem tendsto_mean_components_div (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) := by
  have h1 := (equation6_11 hc hN).div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)))
  refine h1.symm.tendsto_nhds ?_
  have hx : Tendsto (fun n => x (N n / n)) atTop (𝓝 (x c)) :=
    (continuousOn_x.continuousAt (Ici_mem_nhds hc)).tendsto.comp hN
  have h2 : Tendsto (fun n => 1 / (2 * ((N n : ℝ) / n)) * (x (N n / n) - x (N n / n) ^ 2 / 2)) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) :=
    (tendsto_const_nhds.div (hN.const_mul 2) (by positivity)).mul
      (hx.sub ((hx.pow 2).div_const 2))
  refine h2.congr' ?_
  filter_upwards [hN.eventually_const_lt hc, eventually_gt_atTop 0] with n h0 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N n := (div_pos_iff_of_pos_right hn').1 h0
  rw [← treeSeries_two_mul h0, ← mul_div_assoc, treeSeries]
  simp only [Pi.div_apply]
  field_simp

/-- **Theorem 6** (`thm:6:supercritical`), (6.3) and (6.12). If `N(n) ~ cn` with `c > 1/2`, then
`M(ζ_{n,N(n)}) / n` tends to `(1 / 2c) (x(c) - x(c)² / 2)`. This follows from (6.11) and (6.6). -/
theorem theorem6_supercritical (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) :=
  tendsto_mean_components_div (by linarith) hN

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
`c`. For `c < 1/2` this is the first part of Theorem 6 and for `c > 1/2` the third part.

Departure from the paper: for `c = 1/2` the paper refers to the second part, (6.2), which is false
for some `N ~ n/2` (`theorem6_critical_fails`). The limit follows then from (6.11) and (6.6), where
`x(1/2) = 1`. -/
theorem equation6_13 (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop (𝓝 (z c)) := by
  rcases lt_trichotomy c (1 / 2) with h | h | h
  · obtain ⟨b, hcb, hb⟩ := exists_between h
    obtain ⟨C, hC⟩ := theorem6 hb
    have h1 : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n -
        (1 - (N n : ℝ) / n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_edges_le_choose_two (edges_isBigO_of_tendsto hN),
        hN.eventually_le_const hcb, eventually_gt_atTop 0] with n h3 h4 hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h5 : (mean n (N n) fun G => (components G : ℝ)) / n - (1 - (N n : ℝ) / n) =
          ((mean n (N n) fun G => (components G : ℝ)) - ((n : ℝ) - N n)) / n := by
        field_simp
      rw [h5, Real.norm_eq_abs, abs_div, abs_of_pos hn']
      exact div_le_div_of_nonneg_right (hC n (N n) hn h3 h4) hn'.le
    have h3 := h2.add (hN.const_sub 1)
    simp only [sub_add_cancel, zero_add] at h3
    rwa [z, ite_eq_left h.le]
  · rw [z_eq (by linarith)]
    exact tendsto_mean_components_div (by linarith) hN
  · rw [z, ite_eq_right (not_le.2 h)]
    exact theorem6_supercritical h hN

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

/-- `z(c) > 1 - c` for `c > 1/2`: from this point onward more than `n - N` components remain. -/
theorem one_sub_lt_z (hc : 1 / 2 < c) : 1 - c < z c := by
  have h := tangent_lt hc.le one_pos le_rfl fun h => hc.ne' ((treeFraction_spec hc.le).2.2.1 h.symm)
  rw [tangent, Real.log_one] at h
  linarith

/-- If each of the statements `P 0, P 1, …` holds from some `n` on, then there are numbers `J n`
that tend to infinity such that `P (J n)` holds at `n`, from some `n` on. -/
private theorem exists_tendsto_diagonal {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ᶠ n in atTop, P (J n) n := by
  classical
  let J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => ∀ i ≤ j, P i n) n
  refine ⟨J, tendsto_atTop.2 fun j => ?_, ?_⟩
  · have h1 : ∀ᶠ n in atTop, ∀ i ∈ Set.Iic j, P i n :=
      (Set.finite_Iic j).eventually_all.2 fun i _ => h i
    filter_upwards [h1, eventually_ge_atTop j] with n h1 h2
    exact Nat.le_findGreatest h2 h1
  · filter_upwards [h 0] with n h0
    have h1 : ∀ i ≤ 0, P i n := fun i hi => by rwa [Nat.le_zero.1 hi]
    exact Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, P i n) (Nat.zero_le n) h1 _ le_rfl

/-- **Theorem 6** (`thm:6:critical:fails`). (6.2) is not true for every `N(n) ~ n/2`: there are
numbers `N(n)` with `N(n) / n → 1/2` for which `M(ζ_{n,N(n)}) - (n - N(n))` is not `O(log n)`. For
each fixed `c > 1/2` this difference is of the order `n` when `N(n) ~ cn`, by (6.3), because
`z(c) > 1 - c`. The numbers `N(n) ~ c_n n` have this property when `c_n` tends to `1/2` from above
slowly enough. -/
theorem theorem6_critical_fails : ∃ N : ℕ → ℕ,
    Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)) ∧
      ¬ (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
        fun n : ℕ => Real.log n := by
  obtain ⟨κ, hκ, hκ1⟩ : ∃ κ : ℕ → ℝ, (∀ j, 1 / 2 < κ j) ∧ Tendsto κ atTop (𝓝 (1 / 2)) := by
    refine ⟨fun j => 1 / 2 + 1 / ((j : ℝ) + 1), fun j => ?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 / 2)
      rwa [add_zero] at this
  -- for a fixed `c > 1/2` the difference is of the order `n`
  have h1 : ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, (j : ℝ) * Real.log n ≤
      mean n ⌈κ j * n⌉₊ (fun G => (components G : ℝ)) - ((n : ℝ) - ⌈κ j * n⌉₊) := by
    intro j
    have hN : Tendsto (fun n : ℕ => ((⌈κ j * n⌉₊ : ℕ) : ℝ) / n) atTop (𝓝 (κ j)) :=
      (tendsto_nat_ceil_mul_div_atTop (by linarith [hκ j])).comp tendsto_natCast_atTop_atTop
    have h2 := (theorem6_supercritical (hκ j) hN).sub (hN.const_sub 1)
    have h3 : 0 < 1 / (2 * κ j) * (x (κ j) - x (κ j) ^ 2 / 2) - (1 - κ j) := by
      rw [← z_eq (by linarith [hκ j])]
      linarith [one_sub_lt_z (hκ j)]
    have h4 : Tendsto (fun n : ℕ => (j : ℝ) * (Real.log n / n)) atTop (𝓝 0) := by
      have := (Real.isLittleO_log_id_atTop.comp_tendsto
        tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
      simpa using this.const_mul (j : ℝ)
    filter_upwards [h4.eventually_lt h2 h3, eventually_gt_atTop 0] with n h5 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set M := mean n ⌈κ j * n⌉₊ fun G => (components G : ℝ)
    set K : ℝ := ((⌈κ j * n⌉₊ : ℕ) : ℝ)
    have h6 : (j : ℝ) * Real.log n = j * (Real.log n / n) * n := by field_simp
    have h7 : M - (n - K) = (M / n - (1 - K / n)) * n := by field_simp
    rw [h6, h7]
    exact mul_le_mul_of_nonneg_right h5.le hn'.le
  obtain ⟨J, hJ, h2⟩ := exists_tendsto_diagonal h1
  refine ⟨fun n => ⌈κ (J n) * n⌉₊, ?_, fun hO => ?_⟩
  · have h3 : Tendsto (fun n => κ (J n)) atTop (𝓝 (1 / 2)) := hκ1.comp hJ
    have h4 : Tendsto (fun n : ℕ => κ (J n) + 1 / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      simpa using h3.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h4 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      exact Nat.le_ceil _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hκ (J n)]) hn'.le)).le
  · obtain ⟨C, hC⟩ := hO.bound
    have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    obtain ⟨n, h2, hC, hlog, hJC⟩ := (h2.and (hC.and (hlog.and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hJ |>.eventually_gt_atTop C)))).exists
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log n)] at hC
    have h3 := h2.trans ((le_abs_self _).trans hC)
    have h4 := mul_lt_mul_of_pos_right hJC (by linarith : 0 < Real.log n)
    exact (h4.trans_le h3).false

/-- **Section 6** (`eq:6.13:slowly`). The limit `z(c)` of the mean number of components, divided by
`n`, decreases, and from `c = 1/2` onward more and more slowly. The paper says this of the mean
number itself, as a function of `N` with `n` fixed: that is `mean_components_sub_succ_le`. -/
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

/-- **(6.14)** (`eq:6.14`). If `N(n) ~ cn` with `c < 1/2`, then the number of components differs
from `n - N(n)` by less than `ω_n`, with probability tending to `1`, for any `ω_n` tending
arbitrarily slowly to infinity. -/
theorem equation6_14 (hc' : c < 1 / 2)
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
  obtain ⟨K, hsub⟩ := exists_mean_components_sub_le hO (by exact_mod_cast hA0 : 0 < A)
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
tending to `1`. It follows from the limit of the mean value, the estimate of the variance and the
inequality of Chebyshev. The limit of the mean value is the third part of Theorem 6 for `c > 1/2`;
for `c = 1/2` it is taken from (6.11), as in (6.13). -/
theorem equation6_15 (hc : 1 / 2 ≤ c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G =>
      |(components G : ℝ) / n - 1 / (2 * c) * (x c - x c ^ 2 / 2)| < ε) atTop (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  set L : ℝ := 1 / (2 * c) * (x c - x c ^ 2 / 2) with hL
  -- the mean value
  have hmean : Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop (𝓝 L) := by
    rcases hc.eq_or_lt with h | h
    · exact tendsto_mean_components_div hc0 hN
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
