module

public import Erdos1960.External.Renyi1959Connected.Unicyclic
public import Erdos1960.Section3.Copies
public import Erdos1960.Section3.Exponent
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Section 3: the mean numbers of cycles and of components with one cycle

The formulas (3.8), (3.9) and (3.11) for the mean number of cycles, of isolated cycles and of
components with as many edges as points, and the asymptotic formulas (3.13) and (3.14). -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open External.Renyi1959Connected (theta)
open Real (logFalling)

variable {k n N : ℕ}

/-- The probability that `k` given points are the points of a component with `k` given edges. -/
noncomputable def isolatedProb (n N k : ℕ) : ℝ :=
  if k ≤ N then (((n - k).choose 2).choose (N - k) : ℝ) / (n.choose 2).choose N else 0

/-- **Section 3** (`s3:cycles`). From `k` given points one can form `(k-1)! / 2` cycles of order
`k`. -/
theorem card_cycles (hk : 3 ≤ k) :
    {H : SimpleGraph (Fin k) | Nonempty (SimpleGraph.cycleGraph k ≃g H)}.ncard =
      (k - 1).factorial / 2 := by
  have h := ncard_iso_mul_card_aut (SimpleGraph.cycleGraph k)
  rw [card_aut_cycleGraph hk, ← Nat.mul_factorial_pred (by omega : k ≠ 0)] at h
  have : {H : SimpleGraph (Fin k) | Nonempty (SimpleGraph.cycleGraph k ≃g H)}.ncard * 2 =
      (k - 1).factorial := by
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) ?_
    rw [← h]; ring
  omega

/-- The number of the cycles on `k` labelled points, as a real number. -/
theorem cast_card_cycles (hk : 3 ≤ k) :
    ({H : SimpleGraph (Fin k) | Nonempty (SimpleGraph.cycleGraph k ≃g H)}.ncard : ℝ) =
      1 / 2 * (k - 1).factorial := by
  have h : 2 ∣ (k - 1).factorial := Nat.dvd_factorial two_pos (by omega)
  rw [card_cycles hk, Nat.cast_div h two_ne_zero]
  push_cast; ring

/-- `γ_k` counts the cycles of order `k` of the complete graph whose edges are edges of `G`. -/
theorem cycleCount_eq (k : ℕ) (G : SimpleGraph (Fin n)) :
    cycleCount k G = {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)) ∧
        S.edgeSet ⊆ G.edgeSet}.ncard := by
  rw [← ncard_inComplete fun S => S.verts.ncard = k ∧
    Nonempty (SimpleGraph.cycleGraph k ≃g S.coe), cycleCount]
  congr 1
  ext H
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨φ⟩ := h
  have := Nat.card_congr φ.toEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at this
  exact this.symm

/-- `γ*_k` counts the cycles of order `k` that are isolated subgraphs of `G`. -/
theorem isolatedCycleCount_eq (hk : 3 ≤ k) (G : SimpleGraph (Fin n)) :
    isolatedCycleCount k G = {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)) ∧
        IsIsolated S G}.ncard := by
  have h1 : {C : G.ConnectedComponent | C.supp.ncard = k ∧
      Nonempty (SimpleGraph.cycleGraph k ≃g G.induce C.supp)} =
      {C : G.ConnectedComponent | (compSubgraph C).verts.ncard = k ∧
        Nonempty (SimpleGraph.cycleGraph k ≃g (compSubgraph C).coe)} := by
    ext C
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, compSubgraph_coe]
    rfl
  rw [isolatedCycleCount, h1, ncard_components fun S => S.verts.ncard = k ∧
    Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)]
  congr 1
  ext S
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
  obtain ⟨φ⟩ := h.1.2
  exact φ.connected_iff.1 (connected_cycleGraph hk)

/-- The number of components with `k` points and `l` edges is the number of the connected graphs
with `k` points and `l` edges that are isolated subgraphs. -/
theorem componentCount_eq (k l : ℕ) (G : SimpleGraph (Fin n)) :
    componentCount k l G = {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ S.coe.Connected ∧ S.coe.edgeSet.ncard = l) ∧
        IsIsolated S G}.ncard := by
  have h1 : {C : G.ConnectedComponent | C.supp.ncard = k ∧ edgesOf C = l} =
      {C : G.ConnectedComponent | (compSubgraph C).verts.ncard = k ∧
        (compSubgraph C).coe.edgeSet.ncard = l} := by
    ext C
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, compSubgraph_coe]
    rfl
  rw [componentCount, h1, ncard_components fun S => S.verts.ncard = k ∧
    S.coe.edgeSet.ncard = l]
  congr 1
  ext S
  exact ⟨fun h => ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, h.2⟩, fun h => ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, h.2⟩⟩

/-- The factorial moments of the number of isolated cycles of order `k`. -/
theorem mean_descFactorial_isolatedCycleCount (hk : 3 ≤ k) (r : ℕ) :
    mean n N (fun G => ((isolatedCycleCount k G).descFactorial r : ℝ)) =
      (1 / (2 * k) : ℝ) ^ r * n.descFactorial (r * k) * isoProb n N (r * k) (r * k) := by
  have h := mean_descFactorial_type (n := n) (N := N) (k := k) (l := k)
    (fun G => Nonempty (SimpleGraph.cycleGraph k ≃g G)) (fun φ ⟨ψ⟩ => ⟨ψ.trans φ⟩)
    (fun ⟨φ⟩ => φ.connected_iff.1 (connected_cycleGraph hk))
    (fun ⟨φ⟩ => by rw [← ncard_edgeSet_eq_of_iso φ, ncard_edgeSet_cycleGraph hk]) r
  simp_rw [← isolatedCycleCount_eq hk] at h
  rw [h, cast_card_cycles hk, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
  congr 3
  have h1 : (k : ℝ) ≠ 0 := by positivity
  have h2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The factorial moments of the number of components with `k` points and `l` edges. -/
theorem mean_descFactorial_componentCount (k l r : ℕ) :
    mean n N (fun G => ((componentCount k l G).descFactorial r : ℝ)) =
      ({H : SimpleGraph (Fin k) | H.Connected ∧ H.edgeSet.ncard = l}.ncard / k.factorial : ℝ) ^ r *
        n.descFactorial (r * k) * isoProb n N (r * k) (r * l) := by
  have h := mean_descFactorial_type (n := n) (N := N) (k := k) (l := l)
    (fun G => G.Connected ∧ G.edgeSet.ncard = l)
    (fun φ h => ⟨φ.connected_iff.1 h.1, by rw [← ncard_edgeSet_eq_of_iso φ, h.2]⟩)
    (fun h => h.1) (fun h => h.2) r
  simp_rw [← componentCount_eq k l] at h
  exact h

/-- **(3.8)** (`eq:3.8:exact`), the exact value. -/
theorem mean_cycleCount (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) =
      1 / 2 * n.choose k * (k - 1).factorial * edgeProb n N k := by
  have h1 := mean_ncard_type (n := n) (N := N) (k := k) (l := k)
    (fun G => Nonempty (SimpleGraph.cycleGraph k ≃g G)) (fun φ ⟨ψ⟩ => ⟨ψ.trans φ⟩)
    (fun ⟨φ⟩ => by rw [← ncard_edgeSet_eq_of_iso φ, ncard_edgeSet_cycleGraph hk])
  simp_rw [← cycleCount_eq] at h1
  rw [h1, cast_card_cycles hk]; ring

/-- `binom(n, k) (k-1)! / 2 = n (n-1) ⋯ (n-k+1) / 2k`. -/
theorem half_choose_mul_factorial (hk : k ≠ 0) (n : ℕ) :
    1 / 2 * (n.choose k : ℝ) * (k - 1).factorial = n.descFactorial k / (2 * k) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_factorial_pred hk]
  have h1 : (k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **(3.8)** (`eq:3.8`), the asymptotic value, for a fixed `k`, when `N` tends to infinity and
`N = O(n)`. -/
theorem equation3_8 (hk : 3 ≤ k) {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G => (cycleCount k G : ℝ)) ~[atTop] fun n =>
      (2 * N n / n : ℝ) ^ k / (2 * k) := by
  have h1 := ((descFactorial_isEquivalent k).mul (edgeProb_isEquivalent hN hinf k)).div
    (IsEquivalent.refl (u := fun _ : ℕ => (2 * k : ℝ)))
  refine ((EventuallyEq.isEquivalent ?_).trans h1).trans (EventuallyEq.isEquivalent ?_)
  · filter_upwards [hN] with n hn
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [mean_cycleCount hk hn, half_choose_mul_factorial (by omega)]
    ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [← mul_pow]
    congr 2
    field_simp

/-- **(3.9)** (`eq:3.9:exact`), the exact value. -/
theorem mean_isolatedCycleCount (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (isolatedCycleCount k G : ℝ)) =
      1 / 2 * n.choose k * (k - 1).factorial * isolatedProb n N k := by
  have h1 := mean_descFactorial_isolatedCycleCount (n := n) (N := N) hk 1
  simp only [Nat.descFactorial_one, pow_one, one_mul] at h1
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
  have h1 : (k : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show isolatedProb n N k = isoProb n N k k from rfl]
  field_simp

/-- The mean number of the sets of `k` points that are the points of a component with given edges,
for a fixed `k`. -/
theorem choose_mul_isolatedProb_isEquivalent {N : ℕ → ℕ} (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => (n.choose k : ℝ) * isolatedProb n (N n) k) ~[atTop] fun n =>
      (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k / k.factorial := by
  have h1 := ((descFactorial_isEquivalent k).mul (isoProb_isEquivalent hinf hO k k)).div
    (IsEquivalent.refl (u := fun _ : ℕ => (k.factorial : ℝ)))
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  refine ((EventuallyEq.isEquivalent ?_).trans h1).trans (EventuallyEq.isEquivalent ?_)
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show isolatedProb n (N n) k = isoProb n (N n) k k from rfl,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [← mul_assoc, ← mul_pow, mul_pow (2 * (N n : ℝ) / n), ← Real.exp_natCast_mul]
    congr 3
    · field_simp
    · ring

/-- **(3.9)** (`eq:3.9`), the asymptotic value, for a fixed `k`, when `N` tends to infinity and
`N = O(n)`. -/
theorem equation3_9 (hk : 3 ≤ k) {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G => (isolatedCycleCount k G : ℝ)) ~[atTop] fun n =>
      (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k / (2 * k) := by
  have h1 := (choose_mul_isolatedProb_isEquivalent (k := k) hinf hO).mul
    (IsEquivalent.refl (u := fun _ : ℕ => (1 / 2 * (k - 1).factorial : ℝ)))
  refine ((EventuallyEq.isEquivalent ?_).trans h1).trans (EventuallyEq.isEquivalent ?_)
  · filter_upwards [hN] with n hn
    simp only [Pi.mul_apply]
    rw [mean_isolatedCycleCount hk hn]
    ring
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.mul_apply]
    rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]
    have h1 : (k : ℝ) ≠ 0 := by positivity
    have h2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- The sum `1 + k + … + k^{k-3} / (k-3)!` by the number `Θ_k`, from (3.10). -/
theorem sum_div_eq_theta (hk : 3 ≤ k) :
    (∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial) / (2 * k) = theta k / k.factorial := by
  rw [External.Renyi1959Connected.theta_eq hk, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
  have h1 : (k : ℝ) ≠ 0 := by positivity
  have h2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **(3.11)** (`eq:3.11:exact`), the exact value of the mean number of components with `k` points
and `k` edges. -/
theorem mean_componentCount (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (componentCount k k G : ℝ)) =
      n.choose k * theta k * isolatedProb n N k := by
  have h1 := mean_descFactorial_componentCount (n := n) (N := N) k k 1
  simp only [Nat.descFactorial_one, pow_one, one_mul] at h1
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show isolatedProb n N k = isoProb n N k k from rfl, theta]
  field_simp

/-- **(3.11)** (`eq:3.11`), the asymptotic value, for a fixed `k`, when `N` tends to infinity and
`N = O(n)`. -/
theorem equation3_11 (hk : 3 ≤ k) {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G => (componentCount k k G : ℝ)) ~[atTop] fun n =>
      (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k / (2 * k) *
        ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial := by
  have h1 := (choose_mul_isolatedProb_isEquivalent (k := k) hinf hO).mul
    (IsEquivalent.refl (u := fun _ : ℕ => (theta k : ℝ)))
  refine ((EventuallyEq.isEquivalent ?_).trans h1).trans (EventuallyEq.isEquivalent ?_)
  · filter_upwards [hN] with n hn
    simp only [Pi.mul_apply]
    rw [mean_componentCount hk hn]
    ring
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.mul_apply]
    rw [div_mul_eq_mul_div, mul_div_assoc, ← sum_div_eq_theta hk]
    ring

/-- For `N ~ cn` the mean number of components with `k` points and `k` edges tends to the number
in (3.7). -/
theorem tendsto_mean_componentCount {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (hk : 3 ≤ k) :
    Tendsto (fun n => mean n (N n) fun G => (componentCount k k G : ℝ)) atTop
      (𝓝 (unicyclicParameter k c)) := by
  refine (equation3_11 hk (admissible_of_tendsto_div hN) (tendsto_atTop_of_tendsto_div hc hN)
    (isBigO_of_tendsto_div hN)).symm.tendsto_nhds ?_
  have h3 := tendsto_two_mul_div hN
  rw [unicyclicParameter]
  exact (((h3.mul ((Real.continuous_exp.tendsto _).comp h3.neg)).pow k).div_const _).mul_const _

/-- `Θ_k e^{-k} / k! ~ 1 / 4k`, by (3.12) and Stirling's formula. -/
theorem theta_div_factorial_isEquivalent :
    (fun k : ℕ => (theta k : ℝ) / k.factorial * Real.exp (-k)) ~[atTop] fun k : ℕ =>
      1 / (4 * k : ℝ) := by
  have h1 := (External.Renyi1959Connected.theta_isEquivalent.div
    Stirling.factorial_isEquivalent_stirling).mul
      (IsEquivalent.refl (u := fun k : ℕ => Real.exp (-k)))
  refine IsEquivalent.trans h1 (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [Real.rpow_sub hk, Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_pow, Real.exp_neg,
    ← Real.exp_natCast_mul, mul_one]
  have h2 : √(Real.pi / 8) = √(2 * k * Real.pi) * (1 / (4 * √k)) := by
    rw [show 2 * (k : ℝ) * Real.pi = (Real.pi / 8) * (4 * √k) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hk.le]; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    field_simp
  have h3 : √(2 * k * Real.pi) ≠ 0 := by positivity
  have h4 : √(k : ℝ) ≠ 0 := by positivity
  have h5 : (k : ℝ) ^ k ≠ 0 := by positivity
  rw [h2]
  field_simp
  rw [Real.sq_sqrt hk.le]

/-- **(3.13)** (`eq:3.13`). For large values of `k` the mean number of components with `k` points and
`k` edges is asymptotically `((2N/n) e^{1 - 2N/n})^k / 4k`, when `N` tends to infinity and
`N = O(n)`: for every `ε > 0`, and every `k` from some `k₀` on, the quotient of the two numbers
differs from `1` by at most `ε` for all large `n`. As in (3.11), `k` is fixed while `n` tends to
infinity. -/
theorem equation3_13 {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ᶠ n in atTop,
      |(mean n (N n) fun G => (componentCount k k G : ℝ)) /
        ((2 * N n / n * Real.exp (1 - 2 * N n / n)) ^ k / (4 * k)) - 1| ≤ ε := by
  -- the quotient of the sum in (3.11) and `e^k / 2`, by (3.12)
  set R : ℕ → ℝ := fun k => theta k / k.factorial * Real.exp (-k) / (1 / (4 * k)) with hR
  have hR1 : Tendsto R atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity)).1 theta_div_factorial_isEquivalent
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hR1 ε hε).and (eventually_ge_atTop 3))
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨h1, hk3⟩ := hk₀ k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : ∀ᶠ n in atTop, 0 < 2 * (N n : ℝ) / n := by
    filter_upwards [hinf.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h3 h4
    have h3 : (0 : ℝ) < N n := by exact_mod_cast h3
    have h4 : (0 : ℝ) < n := by exact_mod_cast h4
    positivity
  -- the limit of the quotient for a fixed `k`, by (3.11)
  have h3 : Tendsto (fun n => (mean n (N n) fun G => (componentCount k k G : ℝ)) /
      ((2 * N n / n * Real.exp (1 - 2 * N n / n)) ^ k / (4 * k))) atTop (𝓝 (R k)) := by
    have hsum : (0 : ℝ) < ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial :=
      sum_pos (fun j _ => by positivity) ⟨0, mem_range.2 (by omega)⟩
    have h4 := (isEquivalent_iff_tendsto_one (by
      filter_upwards [h2] with n hn
      positivity)).1 (equation3_11 hk3 hN hinf hO)
    have h5 := h4.mul_const (R k)
    rw [one_mul] at h5
    refine h5.congr' ?_
    filter_upwards [h2] with n hn
    have h6 : R k = (∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial) / (2 * k) *
        Real.exp (-k) * (4 * k) := by
      rw [sum_div_eq_theta hk3]
      simp only [hR, div_div_eq_mul_div, div_one]
    have h7 : (2 * N n / n * Real.exp (1 - 2 * N n / n) : ℝ) ^ k =
        (2 * N n / n * Real.exp (-(2 * N n / n))) ^ k * Real.exp k := by
      rw [sub_eq_add_neg, Real.exp_add, mul_left_comm, mul_pow (Real.exp 1),
        ← Real.exp_natCast_mul, mul_one, mul_comm]
    simp only [Pi.div_apply]
    have h8 := (Real.exp_pos k).ne'
    have h9 : (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k ≠ 0 := by positivity
    rw [h6, h7, Real.exp_neg (k : ℝ)]
    generalize (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k = Y at h9 ⊢
    field_simp
  rw [Real.dist_eq] at h1
  filter_upwards [Metric.tendsto_nhds.1 h3 _ (sub_pos.2 h1)] with n hn
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ (R k) _).trans (by linarith)

/-- **(3.13)** (`eq:3.13:limit`), for `N ~ cn`. The mean number of components with `k` points and `k`
edges has a limit for each `k`, and for large values of `k` this limit is asymptotically
`(2c e^{1 - 2c})^k / 4k`. -/
theorem equation3_13_limit {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (∀ k, 3 ≤ k → Tendsto (fun n => mean n (N n) fun G => (componentCount k k G : ℝ)) atTop
      (𝓝 (unicyclicParameter k c))) ∧
    (fun k => unicyclicParameter k c) ~[atTop] fun k : ℕ =>
      (2 * c * Real.exp (1 - 2 * c)) ^ k / (4 * k) := by
  refine ⟨fun k hk => tendsto_mean_componentCount hc hN hk, ?_⟩
  have h1 := (IsEquivalent.refl (u := fun k : ℕ => (2 * c * Real.exp (1 - 2 * c)) ^ k)
    (l := atTop)).mul theta_div_factorial_isEquivalent
  refine ((EventuallyEq.isEquivalent ?_).trans h1).trans (EventuallyEq.isEquivalent ?_)
  · filter_upwards [eventually_ge_atTop 3] with k hk
    simp only [Pi.mul_apply]
    rw [unicyclicParameter, div_mul_eq_mul_div, mul_div_assoc, sum_div_eq_theta hk,
      sub_eq_add_neg, Real.exp_add, mul_left_comm (2 * c), mul_pow (Real.exp 1),
      ← Real.exp_natCast_mul, mul_one, Real.exp_neg k]
    have := (Real.exp_pos k).ne'
    field_simp
  · refine Eventually.of_forall fun k => ?_
    simp only [Pi.mul_apply]
    ring

/-- The mean number of components with `k` points and `k` edges, as an exponential, by (3.11) and by
the formula (7) for `binom(n, k)`. -/
theorem exists_mean_componentCount_eq (hk : 3 ≤ k) (hkn : 2 * k ≤ n) (hkN : k ≤ N)
    (hN : 32 * N ≤ n ^ 2) (h : N ≤ n.choose 2) : ∃ θ : ℝ,
    |θ| ≤ 2 * k / n + 3 * N * k / (n : ℝ) ^ 2 + 8 * k * N / (n : ℝ) ^ 2 +
      128 * (N : ℝ) ^ 2 * k / (n : ℝ) ^ 3 ∧
    mean n N (fun G => (componentCount k k G : ℝ)) =
      theta k / k.factorial * Real.exp (-k) * Real.exp (k + k * Real.log (2 * N / n) +
        logFalling n k + logFalling N k + 2 * (N - k) * Real.log (1 - k / n) + θ) := by
  obtain ⟨θ, hθ, h1⟩ := isoProb_eq hkn hkN hN
  refine ⟨θ, hθ, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : (n.choose k : ℝ) = (n : ℝ) ^ k * Real.exp (logFalling n k) / k.factorial := by
    rw [← Real.cast_descFactorial_eq_exp (by omega), Nat.descFactorial_eq_factorial_mul_choose]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have h3 : (n : ℝ) ^ k * (2 * N / (n : ℝ) ^ 2) ^ k = Real.exp (k * Real.log (2 * N / n)) := by
    rw [← mul_pow, Real.exp_natCast_mul, Real.exp_log (by positivity)]
    congr 1
    field_simp
  rw [mean_componentCount hk h, show isolatedProb n N k = isoProb n N k k from rfl, h1, h2]
  calc (n : ℝ) ^ k * Real.exp (logFalling n k) / k.factorial * theta k *
        ((2 * N / (n : ℝ) ^ 2) ^ k *
          Real.exp (logFalling N k + 2 * (N - k) * Real.log (1 - k / n) + θ))
      = theta k / k.factorial * (Real.exp (-k) * Real.exp k) *
          ((n : ℝ) ^ k * (2 * N / (n : ℝ) ^ 2) ^ k * Real.exp (logFalling n k) *
          Real.exp (logFalling N k + 2 * (N - k) * Real.log (1 - k / n) + θ)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    _ = _ := by
        rw [h3, mul_assoc (_ / _), mul_assoc (_ / _), mul_assoc (Real.exp (-k)), ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- **(3.14)** (`eq:3.14`). For `N ~ n/2` and large values of `k`, `k = o(n^{3/4})`,
`M(δ_k) ~ e^{-k³/6n²} / 4k`. With `ε = 2N/n - 1`, it is assumed that `ε (ε - k/n) k` tends to `0`,
which the formula needs; the paper prints `e^{-k³/n²}` and assumes only `N ~ n/2`. -/
theorem equation3_14 {N k : ℕ → ℕ} (hinf : Tendsto k atTop atTop)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ))
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)))
    (h : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * (2 * N n / n - 1 - k n / n) * k n) atTop (𝓝 0)) :
    (fun n => mean n (N n) fun G => (componentCount (k n) (k n) G : ℝ)) ~[atTop] fun n =>
      Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) / (4 * k n) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := hn.eventually_gt_atTop 0
  set ε : ℕ → ℝ := fun n => 2 * N n / n - 1 with hεdef
  set b : ℕ → ℝ := fun n => k n / n with hbdef
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (hN.const_mul 2).sub_const 1
    norm_num at this
    refine this.congr fun n => ?_
    simp only [hεdef]; ring
  -- `k / n` and `k⁴ / n³` tend to `0`
  have hq : Tendsto (fun n => (k n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_iff_tendsto' (hn0.mono fun n h h' => absurd h' (Real.rpow_pos_of_pos h _).ne')).1 hk
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp hn
    have h2 := hq.mul h1
    rw [zero_mul] at h2
    refine h2.congr' (hn0.mono fun n h => ?_)
    simp only [hbdef]
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub h,
      show (-(1 / 4) : ℝ) - 3 / 4 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hkb : Tendsto (fun n => (k n : ℝ) * b n ^ 3) atTop (𝓝 0) := by
    have h2 := hq.pow 4
    rw [zero_pow four_ne_zero] at h2
    refine h2.congr' (hn0.mono fun n h => ?_)
    simp only [hbdef]
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul h.le]
    norm_num
    field_simp
  -- `k |ε|³` tends to `0`
  have hkε : Tendsto (fun n => (k n : ℝ) * |ε n| ^ 3) atTop (𝓝 0) := by
    have h2 := (hkb.const_mul 8).add (h.norm.const_mul 2)
    rw [norm_zero, mul_zero, mul_zero, add_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
    filter_upwards [hn0, hε.abs.eventually_le_const (u := 1) (by simp)] with n h3 h4
    have hb0 : 0 ≤ b n := by simp only [hbdef]; positivity
    have hk0 : (0 : ℝ) ≤ k n := Nat.cast_nonneg _
    have h5 : |ε n| ^ 3 ≤ 8 * b n ^ 3 + 2 * |ε n * (ε n - b n)| := by
      rcases le_total |ε n| (2 * b n) with h6 | h6
      · have := pow_le_pow_left₀ (abs_nonneg _) h6 3
        have h7 := abs_nonneg (ε n * (ε n - b n))
        nlinarith
      · rw [abs_mul]
        have h7 : |ε n| / 2 ≤ |ε n - b n| := by
          have := abs_sub_abs_le_abs_sub (ε n) (b n)
          rw [abs_of_nonneg hb0] at this
          linarith
        have h8 := mul_le_mul_of_nonneg_left h7 (abs_nonneg (ε n))
        have h9 : |ε n| ^ 3 ≤ |ε n| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) h4 (by norm_num)
        nlinarith [pow_nonneg hb0 3]
    have h6 := mul_le_mul_of_nonneg_left h5 hk0
    rw [Real.norm_eq_abs, abs_mul _ (k n : ℝ), abs_of_nonneg hk0]
    calc _ ≤ _ := h6
      _ = _ := by ring
  -- the exponent
  have hN' : ∀ᶠ n in atTop, (N n : ℝ) ≤ n ∧ (n : ℝ) / 4 ≤ N n := by
    filter_upwards [hN.eventually_le_const (show (1 / 2 : ℝ) < 1 by norm_num),
      hN.eventually_const_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num), hn0] with n h1 h2 h3
    rw [div_le_one h3] at h1
    rw [le_div_iff₀ h3] at h2
    exact ⟨h1, by linarith⟩
  have hex : ∀ᶠ n in atTop, ∃ E : ℝ,
      |E| ≤ 100 * (k n * |ε n| ^ 3 + k n * b n ^ 3 + b n) + |ε n * (ε n - b n) * k n| +
        200 * b n ∧
      mean n (N n) (fun G => (componentCount (k n) (k n) G : ℝ)) =
        theta (k n) / (k n).factorial * Real.exp (-(k n : ℕ)) *
          Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) * Real.exp E := by
    filter_upwards [hN', hn0, hinf.eventually_ge_atTop 3, eventually_ge_atTop 32,
      hb.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
      hε.abs.eventually_le_const (show |(0 : ℝ)| < 1 / 2 by norm_num)] with n h1 h2 h3 h4 h5 h6
    have h7 : (k n : ℝ) ≤ n / 8 := by
      rw [div_le_iff₀ h2] at h5; linarith
    have h8 : 2 * k n ≤ n := by
      have : (2 * k n : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have h9 : k n ≤ N n := by
      have : (k n : ℝ) ≤ N n := by linarith [h1.2]
      exact_mod_cast this
    have h10 : N n ≤ n := by exact_mod_cast h1.1
    have h11 : 32 * N n ≤ n ^ 2 := by nlinarith
    have h12 : N n ≤ n.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
      exact Nat.mul_le_mul h10 (by omega)
    obtain ⟨θ, hθ, h13⟩ := exists_mean_componentCount_eq h3 h8 h9 h11 h12
    have h14 := abs_exponent_le (n := n) (N := N n) (k := k n) (by omega) (ε := ε n) (b := b n)
      (by simp only [hεdef]; field_simp; ring) (by simp only [hbdef]; field_simp) h6 h5
    have hb0 : 0 ≤ b n := by simp only [hbdef]; positivity
    have h15 : |θ| ≤ 200 * b n := by
      refine hθ.trans ?_
      have hk0 : (0 : ℝ) ≤ k n := Nat.cast_nonneg _
      have hN0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
      calc _ ≤ 2 * (k n : ℝ) / n + 3 * n * k n / (n : ℝ) ^ 2 + 8 * k n * n / (n : ℝ) ^ 2 +
            128 * (n : ℝ) ^ 2 * k n / (n : ℝ) ^ 3 := by
            have := h1.1
            gcongr
        _ = 141 * b n := by simp only [hbdef]; field_simp; ring
        _ ≤ _ := by linarith
    refine ⟨k n + k n * Real.log (2 * N n / n) + logFalling n (k n) + logFalling (N n) (k n) +
      2 * (N n - k n) * Real.log (1 - k n / n) + θ - -(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2), ?_, ?_⟩
    rotate_left
    · rw [h13, mul_assoc (_ / _ * _), ← Real.exp_add]
      congr 2
      ring
    · have h16 : k n + k n * Real.log (2 * N n / n) + logFalling n (k n) +
          logFalling (N n) (k n) + 2 * (N n - k n) * Real.log (1 - k n / n) + θ -
            -(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) =
          (k n + k n * Real.log (2 * N n / n) + logFalling n (k n) + logFalling (N n) (k n) +
            2 * (N n - k n) * Real.log (1 - k n / n) + (k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) +
              ε n * (ε n - b n) * k n / 2) - ε n * (ε n - b n) * k n / 2 + θ := by ring
      rw [h16]
      have h17 : |ε n * (ε n - b n) * k n / 2| ≤ |ε n * (ε n - b n) * k n| := by
        rw [abs_div, abs_two]
        linarith [abs_nonneg (ε n * (ε n - b n) * k n)]
      exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h14 h17)) h15)
  obtain ⟨E, hE⟩ := hex.choice
  have hE0 : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero_norm' (hE.mono fun n h => h.1) ?_
    have h1 := ((((hkε.add hkb).add hb).const_mul 100).add h.abs).add (hb.const_mul 200)
    simpa using h1
  have h1 := (theta_div_factorial_isEquivalent.comp_tendsto hinf).mul
    (IsEquivalent.refl (u := fun n : ℕ => Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2))))
  refine (EventuallyEq.isEquivalent (hE.mono fun n h => h.2)).trans
    ((isEquivalent_mul_of_tendsto_one _ (tendsto_exp_one hE0)).trans (h1.trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun n => ?_))))
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

end Erdos1960
