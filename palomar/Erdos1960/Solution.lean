module

public import Erdos1960.Defs
public import Erdos1960.Model.Evolution
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section1.Theorem1
public import Erdos1960.Section10.Theorem10
public import Erdos1960.Section2.Moments
public import Erdos1960.Section2.Theorem2a
public import Erdos1960.Section2.Theorem2b
public import Erdos1960.Section2.Theorem2c
public import Erdos1960.Section3.Theorem3
public import Erdos1960.Section4.Theorem4a
public import Erdos1960.Section4.Theorem4b
public import Erdos1960.Section4.Theorem4d
public import Erdos1960.Section5.Cycles
public import Erdos1960.Section5.Theorem5a
public import Erdos1960.Section5.Theorem5d
public import Erdos1960.Section6.Theorem6
public import Erdos1960.Section7.Theorem7a
public import Erdos1960.Section7.Theorem7c
public import Erdos1960.Section8.Theorem8a
public import Erdos1960.Section8.Theorem8b
public import Erdos1960.Section9.Theorem9a
public import Erdos1960.Section9.Theorem9b
public import Erdos1960.Section9.Theorem9c

/-! # Erdős, Rényi 1960: the proofs of the statements of record

Restates each theorem of `Erdos1960.Challenge` word for word, in the namespace
`Erdos1960Challenge`, and proves it from the library (formalize-math-paper, Phase 6). It is the
entry point of the library. -/

@[expose] public section

namespace Erdos1960Challenge

open Erdos1960 Filter Finset Topology Asymptotics

variable {k l : ℕ} {c : ℝ} {N : ℕ → ℕ}

/-! ### The model -/

/-- **Introduction** (`process`). After `N` steps the graph of the evolution is the random graph
`Γ_{n,N}`. -/
theorem process {n N : ℕ} (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N)) = prob n N A :=
  Erdos1960.process h A

/-! ### Section 1. Thresholds for subgraphs of given type -/

/-- **Theorem 1** (`thm:1`), the limits (1). Let `k ≥ 2`, and let `𝓑_{k,l}` be a nonempty class of
connected balanced graphs with `k` points and `l` edges. The threshold function of the property that
the random graph contains a subgraph isomorphic with some element of `𝓑_{k,l}` is `n^{2 - k/l}`. -/
theorem theorem1 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    HasThreshold (ContainsSome B) fun n => (n : ℝ) ^ (2 - (k : ℝ) / l) :=
  Erdos1960.theorem1 hk hB

/-- **Corollary 1** (`cor:1`). The threshold function for the property that the random graph
contains a tree of order `k ≥ 3` is `n^{(k-2)/(k-1)}`. -/
theorem corollary1 (hk : 3 ≤ k) :
    IsThreshold (fun n G => ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G)
      fun n => (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)) :=
  Erdos1960.corollary1 hk

/-- **Corollary 2** (`cor:2`). The threshold function for the property that the random graph
contains a connected subgraph with `k ≥ 3` points and `k` edges is `n`. -/
theorem corollary2 (hk : 3 ≤ k) :
    IsThreshold (fun n G => ∃ H : SimpleGraph (Fin k), (H.Connected ∧ H.edgeSet.ncard = k) ∧
      H.IsContained G) fun n => (n : ℝ) :=
  Erdos1960.corollary2 hk

/-- **Corollary 3** (`cor:3`). The threshold function for the property that the random graph
contains a cycle of order `k ≥ 3` is `n`. -/
theorem corollary3 (hk : 3 ≤ k) :
    IsThreshold (fun n G => (SimpleGraph.cycleGraph k).IsContained G) fun n => (n : ℝ) :=
  Erdos1960.corollary3 hk

/-- **Corollary 4** (`cor:4`). The threshold function for the property that the random graph
contains a complete subgraph of order `k ≥ 3` is `n^{2(1 - 1/(k-1))}`. -/
theorem corollary4 (hk : 3 ≤ k) :
    IsThreshold (fun n G => (⊤ : SimpleGraph (Fin k)).IsContained G)
      fun n => (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) :=
  Erdos1960.corollary4 hk

/-- **Corollary 5** (`cor:5`). The threshold function for the property that the random graph
contains a saturated even subgraph of type `(a, b)`, `a` and `b` not both `1`, is
`n^{2 - (a+b)/ab}`. For `a = b = 1` the function is constant. -/
theorem corollary5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    IsThreshold (fun n G => (completeBipartiteGraph (Fin a) (Fin b)).IsContained G)
      fun n => (n : ℝ) ^ (2 - (a + b : ℝ) / (a * b)) :=
  Erdos1960.corollary5 ha hb hab

/-! ### Section 2. Trees -/

/-- `τ_k = ∑ ε(S)`: the number of components that are trees of order `k` is the number of the trees
of `T_k^{(n)}` that are isolated subgraphs. -/
theorem treeCount_eq {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) :
    treeCount k G = {S ∈ trees k n | IsIsolated S G}.ncard :=
  Erdos1960.treeCount_eq k G

/-- **Theorem 2a** (`thm:2a`). If `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ > 0`, where `k ≥ 3`, and
`τ_k` denotes the number of isolated trees of order `k` in `Γ_{n,N(n)}`, then the distribution of
`τ_k` tends to the Poisson distribution with mean value `λ = (2ϱ)^{k-1} k^{k-2} / k!`. The paper
does not restrict `k`; for `k = 2` the number of edges is a constant and the limit is not a Poisson
distribution. -/
theorem theorem2a (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 (treeParameter k ϱ ^ j * Real.exp (-treeParameter k ϱ) / j.factorial)) :=
  Erdos1960.theorem2a hk hϱ hN j

/-- **Theorem 2b** (`thm:2b`). If (2.19) and (2.20) hold, then the number `τ_k` of isolated trees of
order `k` in `Γ_{n,N(n)}` is asymptotically normal, with the mean value `M_{n,N}` of (2.22) and the
variance `s_k(2N/n)² M_{n,N}`. The paper normalizes by `√M_{n,N}`, without the factor `s_k`. For
`k = 1` and `k = 2` the condition (2.19) is replaced by `N(n) / √n → ∞`: at `N(n) ~ c√n` the limit
is not normal. -/
theorem theorem2b (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => ((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) < x) atTop (𝓝 (Phi x)) :=
  Erdos1960.theorem2b hk h19 h20 x

/-- **Theorem 2b** (`thm:2b:sparse`), with the normalization of the paper, when `N(n) / n` tends to
`0` and `k ≥ 3`. -/
theorem theorem2b_sparse (hk : 3 ≤ k) {N : ℕ → ℕ} (h19 : Condition2_19 k N)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) :=
  Erdos1960.theorem2b_sparse hk h19 h0 x

/-- **Theorem 2b** (`thm:2b:dense`), with the normalization of the paper, when `N(n) / n` tends to
infinity. -/
theorem theorem2b_dense (hk : 1 ≤ k) {N : ℕ → ℕ} (h20 : Condition2_20 k N)
    (hinf : Tendsto (fun n => (N n : ℝ) / n) atTop atTop) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) :=
  Erdos1960.theorem2b_dense hk h20 hinf x

/-- **Theorem 2c** (`thm:2c`). Under the condition (2.31), the distribution of the number `τ_k` of
isolated trees of order `k` in `Γ_{n,N(n)}` tends to the Poisson distribution with mean value
`λ = e^{-2ky} / (k · k!)`. -/
theorem theorem2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 ((Real.exp (-2 * k * y) / (k * k.factorial)) ^ j *
        Real.exp (-(Real.exp (-2 * k * y) / (k * k.factorial))) / j.factorial)) :=
  Erdos1960.theorem2c hk hN j

/-- **(6)** (`eq:6`), the theorem of [7]. If `N(n) = (1/2) n log n + yn + o(n)`, the probability
that the random graph is connected tends to `e^{-e^{-2y}}`. -/
theorem equation6 {y : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y)) :
    Tendsto (fun n => prob n (N n) SimpleGraph.Connected) atTop
      (𝓝 (Real.exp (-Real.exp (-2 * y)))) :=
  Erdos1960.equation6 hN

/-! ### Section 3. Cycles -/

/-- **Theorem 3a** (`thm:3a`). If `N(n) ~ cn` with `c > 0`, and `γ_k` denotes the number of cycles
of order `k` contained in `Γ_{n,N}`, then the distribution of `γ_k` tends to the Poisson
distribution with mean value `λ = (2c)^k / 2k`. -/
theorem theorem3a (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => cycleCount k G = j) atTop
      (𝓝 (((2 * c) ^ k / (2 * k)) ^ j * Real.exp (-((2 * c) ^ k / (2 * k))) / j.factorial)) :=
  Erdos1960.theorem3a hk hc hN j

/-- **Theorem 3b** (`thm:3b`). If `N(n) ~ cn` with `c > 0`, and `γ*_k` denotes the number of
isolated cycles of order `k` contained in `Γ_{n,N}`, then the distribution of `γ*_k` tends to the
Poisson distribution with mean value `μ = (2c e^{-2c})^k / 2k`. -/
theorem theorem3b (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => isolatedCycleCount k G = j) atTop
      (𝓝 (((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k)) ^ j *
        Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))) / j.factorial)) :=
  Erdos1960.theorem3b hk hc hN j

/-- **Theorem 3c** (`thm:3c`). If `N(n) ~ cn` with `c > 0`, and `δ_k` denotes the number of
components of `Γ_{n,N}` that consist of `k ≥ 3` points and `k` edges, then the distribution of `δ_k`
tends to the Poisson distribution with mean value
`ω = ((2c e^{-2c})^k / 2k) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem3c (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => componentCount k k G = j) atTop
      (𝓝 (unicyclicParameter k c ^ j * Real.exp (-unicyclicParameter k c) / j.factorial)) :=
  Erdos1960.theorem3c hk hc hN j

/-! ### Section 4. The total number of points belonging to trees -/

/-- **Theorem 4a** (`thm:4a`). If `N = o(n)`, the graph `Γ_{n,N}` is, with probability tending to
`1`, the union of disjoint trees. -/
theorem theorem4a {N : ℕ → ℕ}
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 1) :=
  Erdos1960.theorem4a h

/-- **(4.4)** (`eq:4.4`). For `c ≠ 1/2`, `x(c)` is the only root satisfying `0 < x < 1` of the
equation `x e^{-x} = 2c e^{-2c}`. -/
theorem x_eq_root (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    (0 < x c ∧ x c < 1 ∧ x c * Real.exp (-x c) = 2 * c * Real.exp (-2 * c)) ∧
      ∀ y : ℝ, 0 < y → y < 1 → y * Real.exp (-y) = 2 * c * Real.exp (-2 * c) → y = x c :=
  Erdos1960.x_eq_root hc hc'

/-- **Theorem 4b** (`thm:4b`). Let `V_{n,N}` denote the number of those points of `Γ_{n,N}` which
belong to an isolated tree. If `N(n) / n` tends to `c > 0`, then `M(V_{n,N(n)}) / n` tends to `1`
for `c ≤ 1/2`, and to `x(c) / 2c` for `c > 1/2`. -/
theorem theorem4b (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop
      (𝓝 (if c ≤ 1 / 2 then 1 else x c / (2 * c))) :=
  Erdos1960.theorem4b hc hN

/-- **Theorem 4c** (`thm:4c`). If `N(n) / n` tends to `c`, `0 < c < 1/2`, and `ω_n` tends
arbitrarily slowly to infinity, then `V_{n,N(n)} ≥ n - ω_n` with probability tending to `1`. -/
theorem theorem4c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) - ω n ≤ treePoints G) atTop (𝓝 1) :=
  Erdos1960.theorem4c hc hc' hN hω

/-- **Theorem 4d** (`thm:4d`). If `N(n) / n` tends to `c > 1/2`, and `ω_n` tends arbitrarily slowly
to infinity, then the probability of `|V_{n,N(n)} - (n² / 2N(n)) x(N(n)/n)| > √n ω_n` tends to `0`.
-/
theorem theorem4d (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      √n * ω n < |(treePoints G : ℝ) - (n : ℝ) ^ 2 / (2 * N n) * x (N n / n)|) atTop (𝓝 0) :=
  Erdos1960.theorem4d hc hN hω

/-- **Theorem 4e** (`thm:4e:points`), (4.23). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`V_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-1} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_points (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treePointsFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 1) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) :=
  Erdos1960.theorem4e_points hN hr hδ

/-- **Theorem 4e** (`thm:4e:trees`), (4.24). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`τ_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-2} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_trees (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCountFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 2) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) :=
  Erdos1960.theorem4e_trees hN hr hδ

/-! ### Section 5. The total number of points belonging to cycles -/

/-- **Theorem 5a** (`thm:5a`), (5.1). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of all
cycles contained in `Γ_{n,N}` tends to `(1/2) log (1 / (1 - 2c)) - c - c²`. -/
theorem theorem5a (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (allCycles G : ℝ)) atTop
      (𝓝 (1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2)) :=
  Erdos1960.theorem5a hc hc' hN

/-- **Theorem 5a** (`thm:5a:critical`), (5.2). For `N = n/2 + O(√n)` the mean number of all cycles
is asymptotically `(log n) / 4`. The paper assumes only `N ~ n/2`. -/
theorem theorem5a_critical (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => √n) :
    (fun n => mean n (N n) fun G => (allCycles G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / 4 * Real.log n :=
  Erdos1960.theorem5a_critical hN

/-- **(5.5)** (`eq:5.5`). For `N = n/2 + O(n^{2/3})` the number of all cycles, divided by `log n`,
tends to `1/6` in probability. The paper prints `1/4`, the constant of the mean value, and assumes
only `N ~ n/2`. -/
theorem equation5_5
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => |(allCycles G : ℝ) / Real.log n - 1 / 6| < ε) atTop
      (𝓝 1) :=
  Erdos1960.equation5_5 hN hε

/-- **Theorem 5b** (`thm:5b`). Let `K` denote the property that a graph contains at least one cycle.
If `N(n) ~ cn` with `0 < c ≤ 1/2`, then the probability of `K` tends to `1 - √(1-2c) e^{c+c²}`. -/
theorem theorem5b (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop
      (𝓝 (1 - √(1 - 2 * c) * Real.exp (c + c ^ 2))) :=
  Erdos1960.theorem5b hc hc' hN

/-- **Theorem 5c** (`thm:5c`). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of points
which belong to some cycle tends to `4c³ / (1 - 2c)`. -/
theorem theorem5c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (cyclePoints G : ℝ)) atTop
      (𝓝 (4 * c ^ 3 / (1 - 2 * c))) :=
  Erdos1960.theorem5c hc hc' hN

/-- **Theorem 5d** (`thm:5d`), (5.9). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the mean number
of those points which belong to components containing exactly one cycle tends to
`(1/2) ∑_{k ≥ 3} (2c e^{-2c})^k (1 + k/1! + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem5d (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) atTop
      (𝓝 (unicyclicSeries c)) :=
  Erdos1960.theorem5d hc hc' hN

/-- **Theorem 5d** (`thm:5d:critical`), (5.10). For `N = n/2 + o(n^{2/3})` the mean number of those
points which belong to components containing exactly one cycle is asymptotically
`(6^{1/3} Γ(1/3) / 12) n^{2/3}`. The paper prints `Γ(1/3) / 12`, without the factor `6^{1/3}`, and
assumes only `N ~ n/2`. -/
theorem theorem5d_critical
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) ~[atTop] fun n : ℕ =>
      (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 * (n : ℝ) ^ (2 / 3 : ℝ) :=
  Erdos1960.theorem5d_critical hN

/-- **Theorem 5e** (`thm:5e`). For `N(n) ~ cn` with `0 < c < 1/2` all components of `Γ_{n,N(n)}`
are, with probability tending to `1`, either trees or components containing exactly one cycle. -/
theorem theorem5e (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∀ C : G.ConnectedComponent,
      (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) atTop (𝓝 1) :=
  Erdos1960.theorem5e hc hc' hN

/-! ### Section 6. The number of components -/

/-- **Theorem 6** (`thm:6`), (6.1). For `N / n` below a number less than `1/2`, the mean number of
components is `n - N + O(1)`, with a bound that depends only on this number. -/
theorem theorem6 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C :=
  Erdos1960.theorem6 hb

/-- **Theorem 6** (`thm:6:critical`), (6.2). For `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})` the mean
number of components is `n - N + O(log n)`.

The paper assumes only `N ~ n/2`. Then (6.2) is false (the library proves this as
`Erdos1960.theorem6_critical_fails`): the limit in (6.3) is greater than `1 - c` for `c > 1/2`, so
that the difference is of the order `n` for `N ~ cn`, and it is not `O(log n)` if `N / n` tends to
`1/2` from above slowly enough. For `N = n/2 + s` the formula (6.3) gives about `(16/3) s³/n²` when
`s/n` is small, and this is `O(log n)` only for `s = O(n^{2/3} (log n)^{1/3})`. -/
theorem theorem6_critical {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ)) :
    (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
      fun n : ℕ => Real.log n :=
  Erdos1960.theorem6_critical hN

/-- **Theorem 6** (`thm:6:supercritical`), (6.3). If `N(n) ~ cn` with `c > 1/2`, then
`M(ζ_{n,N(n)}) / n` tends to `(1 / 2c) (x(c) - x(c)² / 2)`. -/
theorem theorem6_supercritical (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) :=
  Erdos1960.theorem6_supercritical hc hN

/-! ### Section 7. The size of the greatest tree -/

/-- **Theorem 7a** (`thm:7a:upper`), (7.1). Suppose `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, and let
`α_n = α(N(n)/n)`. If `ω_n` tends arbitrarily slowly to infinity, then the probability that the
greatest tree which is a component of `Γ_{n,N(n)}` has at least
`(1/α_n) (log n - (5/2) log log n) + ω_n` points tends to `0`. The paper has `α(c)` in the place of
`α_n`. -/
theorem theorem7a_upper (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n + ω n ≤ greatestTree G) atTop (𝓝 0) :=
  Erdos1960.theorem7a_upper hc hc' hN hω

/-- **Theorem 7a** (`thm:7a:lower`), (7.2). With the same assumptions, the probability that the
greatest tree has at least `(1/α_n) (log n - (5/2) log log n) - ω_n` points tends to `1`. The paper
has `α(c)` in the place of `α_n`. -/
theorem theorem7a_lower (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) atTop (𝓝 1) :=
  Erdos1960.theorem7a_lower hc hc' hN hω

/-- **Theorem 7b** (`thm:7b`). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the number of isolated
trees of order `h = (1/α_n) (log n - (5/2) log log n) + l_n`, where `l_n` is bounded, has for large
`n` approximately a Poisson distribution with mean value `λ = α^{5/2} e^{-α l_n} / (2c √(2π))`. The
paper has `α(c)` in the place of `α_n = α(N(n)/n)` in `h`. -/
theorem theorem7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCount (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) / (2 * c * √(2 * Real.pi))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) :=
  Erdos1960.theorem7b hc hc' hN hh hl j

/-- **Theorem 7b** (`thm:7b:from`). The number of isolated trees of order at least `h` has for large
`n` approximately a Poisson distribution with mean value
`μ = α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α}))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`. -/
theorem theorem7b_from (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCountFrom (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) :=
  Erdos1960.theorem7b_from hc hc' hN hh hl j

/-- **Corollary** of Theorem 7b (`cor:7b`). The probability that `Γ_{n,N(n)}` does not contain an
isolated tree of order at least `h` is for large `n` approximately
`exp(-α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α})))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`, and does not repeat the condition of Theorem 7b that `h` is an integer,
which is needed: for a fixed number `l` in the place of `l_n` the probability oscillates. -/
theorem corollary7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) :
    Tendsto (fun n => (prob n (N n) fun G => ¬ h n ≤ greatestTree G) -
      Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))))) atTop (𝓝 0) :=
  Erdos1960.corollary7b hc hc' hN hh hl

/-- **Theorem 7c** (`thm:7c:upper`), (7.11). If `N ~ n/2`, and `Δ_{n,N}` denotes the number of
points of the greatest isolated tree, then for any sequence `ω_n` tending to infinity the
probability of `Δ_{n,N} ≥ n^{2/3} ω_n` tends to `0`. -/
theorem theorem7c_upper (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ greatestTree G) atTop
      (𝓝 0) :=
  Erdos1960.theorem7c_upper hN hω

/-- **Theorem 7c** (`thm:7c:lower`), (7.12). If `N = n/2 + O(n^{2/3})`, then for any sequence `ω_n`
tending to infinity the probability of `Δ_{n,N} ≥ n^{2/3} / ω_n` tends to `1`. The paper assumes
only `N ~ n/2`. -/
theorem theorem7c_lower
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestTree G) atTop
      (𝓝 1) :=
  Erdos1960.theorem7c_lower hN hω

/-- **Theorem 7d** (`thm:7d`). Let `τ(μ)` denote the number of isolated trees of order at least
`μ n^{2/3}` contained in `Γ_{n,N(n)}`, where `μ > 0` and `N(n) = n/2 + o(n^{2/3})`. The distribution
of `τ(μ)` tends to the law with the binomial moments
`(1/r!) ∫ ∏ (x_i^{-5/2} / √(2π)) exp(-(x_1 + … + x_r)³ / 6)`. The paper assumes only `N ~ n/2`, and
asserts a Poisson distribution, which this law is not. -/
theorem theorem7d {μ : ℝ} (hμ : 0 < μ)
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G = j) atTop
      (𝓝 (criticalLaw μ j)) :=
  Erdos1960.theorem7d hμ hN j

/-- **(7.16)** (`eq:7.16`). The limit of the mean value of the number of isolated trees of order at
least `μ n^{2/3}` is `(1 / 3√(12π)) ∫ e^{-x} x^{-3/2} dx`, over `x ≥ μ³/6`. The paper prints it
without the factor `1/3`. -/
theorem criticalMoment_one {μ : ℝ} (hμ : 0 < μ) :
    criticalMoment 1 μ = 1 / (3 * √(12 * Real.pi)) *
      ∫ y in Set.Ici (μ ^ 3 / 6), Real.exp (-y) / y ^ (3 / 2 : ℝ) :=
  Erdos1960.criticalMoment_one hμ

/-- **Theorem 7d** (`thm:7d:not-poisson`). The limit distribution of `τ(μ)` is not a Poisson
distribution. -/
theorem criticalLaw_not_poisson {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ a : ℝ, ∀ j : ℕ, criticalLaw μ j = a ^ j * Real.exp (-a) / j.factorial :=
  Erdos1960.criticalLaw_not_poisson hμ

/-! ### Section 8. When is `Γ_{n,N}` a planar graph? -/

/-- The saturated even graph of type `(3, 3)` is not planar: it is a cycle of order `6` with its
three longest diagonals. -/
theorem not_isPlanar_completeBipartiteGraph :
    ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  Erdos1960.not_isPlanar_completeBipartiteGraph

/-- **Theorem 8a** (`thm:8a:mean`), (8.5). If `N(n) = (n + λ√n)/2 + o(√n)`, then the mean number of
cycles with exactly `d ≥ 1` diagonals tends to `ϱ`. The constants of `ϱ` differ from those that the
paper prints (`diagonalMean`). -/
theorem theorem8a_mean {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) atTop
      (𝓝 (diagonalMean d l)) :=
  Erdos1960.theorem8a_mean hd hN

/-- **Theorem 8a** (`thm:8a`), and the second half of the remark that follows it
(`s8:remark:below`). If `N ≤ n/2 + O(n^{2/3})`, then with probability tending to `1` no cycle
contained in `Γ_{n,N(n)}` has a diagonal. The paper asserts, for `N(n) = (n + λ√n)/2 + o(√n)`, that
the number of cycles with exactly `d` diagonals has in the limit the Poisson distribution with mean
value `ϱ`, which is false: the mean value comes from rare events. -/
theorem theorem8a {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ d, 1 ≤ d ∧ 0 < diagonalCycles d G) atTop (𝓝 0) :=
  Erdos1960.theorem8a hN

/-- **Theorem 8a** (`thm:8a:not-poisson`). For `N(n) = (n + λ√n)/2 + o(√n)` the number of cycles
with exactly `d ≥ 1` diagonals does not have in the limit a Poisson distribution with a positive
mean value. -/
theorem theorem8a_not_poisson {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ¬ ∀ j : ℕ, Tendsto (fun n => prob n (N n) fun G => diagonalCycles d G = j) atTop
      (𝓝 (ϱ ^ j * Real.exp (-ϱ) / j.factorial)) :=
  Erdos1960.theorem8a_not_poisson hd hN hϱ

/-- **Theorem 8b** (`thm:8b:planar`), first part. If `N(n) ~ cn` with `0 < c < 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `1`. -/
theorem theorem8b_planar (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 1) :=
  Erdos1960.theorem8b_planar hc hc' hN

/-- **Theorem 8b** (`thm:8b:nonplanar`), second part. If `N(n) ~ cn` with `c > 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `0`. -/
theorem theorem8b_nonplanar (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) :=
  Erdos1960.theorem8b_nonplanar hc hN

/-- **Section 8** (`s8:planar:above`). If `(N(n) - n/2) / n^{2/3}` tends to infinity, the
probability that `Γ_{n,N(n)}` is planar tends to `0`. The paper asserts it for `N(n) = n/2 + ω_n √n`
with `ω_n → ∞`, which is false: for `N = n/2 + O(n^{2/3})` the random graph is a union of trees and
of components with one cycle with a probability that does not tend to `0`. -/
theorem tendsto_prob_isPlanar_zero (hN : Admissible N)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) :=
  Erdos1960.tendsto_prob_isPlanar_zero hN h

/-! ### Section 9. On the growth of the greatest component -/

/-- **Theorem 9a** (`thm:9a`). Let `N₁(n) ~ (c - ε) n` and `N₂(n) ~ cn`, where `ε > 0` and
`c - ε ≥ 1/2`. For any `δ` with `0 < δ < 1`, provided that `A ≥ 50 / (ε² δ²)`, with probability
tending to `1` more than `(1 - δ) H_{n,N₁(n)}(A)` of the points of `𝓗_{n,N₁(n)}(A)` are contained in
the same component of `Γ_{n,N₂(n)}`. -/
theorem theorem9a {c ε δ A : ℝ} (hε : 0 < ε) (hc : 1 / 2 ≤ c - ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (hA : 50 / (ε ^ 2 * δ ^ 2) ≤ A) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 (c - ε)))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => probOrder n fun σ => ∃ C : (σ.graph (N₂ n)).ConnectedComponent,
      (1 - δ) * (largePoints A (σ.graph (N₁ n))).ncard <
        (largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard) atTop (𝓝 1) :=
  Erdos1960.theorem9a hε hc hδ hδ' hA h₁ h₂

/-- **Theorem 9b** (`thm:9b`). Let `ϱ_{n,N}` denote the size of the greatest component of `Γ_{n,N}`.
If `N(n) ~ cn` with `c > 1/2`, then for any `η > 0` the quotient `ϱ_{n,N(n)} / n` differs from
`G(c) = 1 - x(c) / 2c` by less than `η`, with probability tending to `1`. -/
theorem theorem9b (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(greatestComponent G : ℝ) / n - giant c| < η) atTop
      (𝓝 1) :=
  Erdos1960.theorem9b hc hN hη

/-- **Theorem 9c** (`thm:9c`). If `N₁(n) ~ cn` with `c > 0` and `N₂(n) ~ (c + t) n` with `t > 0`,
the probability that an isolated tree of order `k` which is present in `Γ_{n,N₁(n)}` still remains
an isolated tree in `Γ_{n,N₂(n)}` tends to `e^{-2kt}`. Thus the life-time of the tree, divided by
`n`, has in the limit the exponential distribution with mean value `1/2k`. The limit does not depend
on `c`. The probability depends neither on the age of the tree nor on the rest of the graph (the
library proves this as `Erdos1960.probNew_isIsolated`). -/
theorem theorem9c (hk : 1 ≤ k) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 (c + t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S ∈ trees k n,
      |probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n)) ∧ IsIsolated S (σ.graph (N₂ n))) /
        probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n))) - Real.exp (-2 * k * t)| < ε :=
  Erdos1960.theorem9c hk hc ht h₁ h₂ hε

/-! ### Section 10. Remarks and some unsolved problems -/

/-- **Theorem 10** (`thm:10`), (10.2). If `N(n) / (n log n)` tends to infinity, then for any `ε > 0`
the least degree of the points of `Γ_{n,N(n)}` is positive, and its quotient with the greatest one
differs from `1` by less than `ε`, with probability tending to `1`. -/
theorem theorem10 (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => 0 < minDeg G ∧
      |(maxDeg G : ℝ) / minDeg G - 1| < ε) atTop (𝓝 1) :=
  Erdos1960.theorem10 hN h hε

/-- **Theorem 10** (`thm:10:poisson`), (10.3). For `N(n) ~ cn` with `c > 0`, the degree of any given
point has in the limit the Poisson distribution with mean value `2c`. -/
theorem theorem10_poisson (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Fin n, |prob n (N n) (fun G => deg G v = j) -
      (2 * c) ^ j * Real.exp (-(2 * c)) / j.factorial| < ε :=
  Erdos1960.theorem10_poisson hc hN j hε

end Erdos1960Challenge
