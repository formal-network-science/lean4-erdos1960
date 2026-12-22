module

public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section4.Theorem4d
public import Erdos1960.Section5.Theorem5d

/-! # Section 7: the greatest tree when `N ~ cn`, `c ≠ 1/2`

The order of the greatest isolated tree is `(log n - (5/2) log log n) / α_n + O(1)` in probability,
where `α_n = α(N(n)/n)` and `α(c) = 2c - 1 - log 2c`. The number `α(c)` itself can replace `α_n`
when `(N(n)/n - c) log n` is bounded. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **(7.3)** (`eq:7.3:pos`). `e^{-α} = 2c e^{1-2c}`, and `α > 0` for `c ≠ 1/2`. -/
theorem equation7_3 (hc : 0 < c) :
    Real.exp (-alpha c) = 2 * c * Real.exp (1 - 2 * c) ∧ (c ≠ 1 / 2 → 0 < alpha c) := by
  sorry

/-- **(7.4)** (`eq:7.4:equality`), the equality: the greatest tree has at least `z` points when
there is at least one isolated tree of order at least `z`. -/
theorem equation7_4_eq {n N : ℕ} (z : ℝ) (hz : 0 < z) :
    prob n N (fun G => z ≤ greatestTree G) =
      prob n N fun G => 1 ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => z ≤ k), treeCount k G := by
  sorry

/-- **(7.4)** (`eq:7.4`), the inequality. -/
theorem equation7_4 {n N : ℕ} (z : ℝ) (hz : 0 < z) :
    prob n N (fun G => z ≤ greatestTree G) ≤
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => z ≤ k),
        mean n N fun G => (treeCount k G : ℝ) := by
  sorry

/-- **(7.5)** (`eq:7.5`). `P(Δ_{n,N} ≥ z) = O(n e^{-αz} / z^{5/2})` for `z ≥ 1`, with `α = α(N/n)`,
for `N / n` in an interval that does not contain `1/2`. For `1/2 < N/n < 1` it is assumed that
`z ≤ √n`: there the formula is false for `z` of larger order, an assumption that the paper does not
make. -/
theorem equation7_5 {a b : ℝ} (ha : 0 < a) (hab : b < 1 / 2 ∨ 1 / 2 < a) : ∃ C : ℝ, ∀ n N : ℕ,
    0 < n → N ≤ n.choose 2 → a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b → ∀ z : ℝ, 1 ≤ z →
      (b < 1 / 2 ∨ 1 ≤ a ∨ z ≤ √n) →
      prob n N (fun G => z ≤ greatestTree G) ≤
        C * (n * Real.exp (-(alpha (N / n) * z)) / z ^ (5 / 2 : ℝ)) := by
  sorry

/-- **(7.6)** (`eq:7.6`). -/
theorem equation7_6 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (hω' : ω =O[atTop] fun n : ℕ => √n) :
    (fun n => prob n (N n) fun G => treeSize (alpha (N n / n)) n + ω n ≤ greatestTree G) =O[atTop]
      fun n => Real.exp (-(alpha (N n / n) * ω n)) := by
  sorry

/-- **(7.7)** (`eq:7.7`). The mean number of isolated trees of order
`h = (1/α_n) (log n - (5/2) log log n) + l_n`, for `l_n = o(log n)`, is asymptotically
`(α^{5/2} / (2c √(2π))) e^{-α_n l_n}`. -/
theorem equation7_7 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => mean n (N n) fun G => (treeCount (h n) G : ℝ)) ~[atTop] fun n =>
      alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) *
        Real.exp (-(alpha (N n / n) * l n)) := by
  sorry

/-- **(7.8)** (`eq:7.8`). The variance of the number of these trees is of the order of the mean. -/
theorem equation7_8 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => variance n (N n) fun G => (treeCount (h n) G : ℝ)) =O[atTop] fun n =>
      mean n (N n) fun G => (treeCount (h n) G : ℝ) := by
  sorry

/-- **(7.9)** (`eq:7.9`), by the inequality of Chebyshev. The probability that there is no isolated
tree of order `h = (1/α_n) (log n - (5/2) log log n) + l_n` is `O(e^{α_n l_n})`. -/
theorem equation7_9 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => prob n (N n) fun G => treeCount (h n) G = 0) =O[atTop] fun n =>
      Real.exp (alpha (N n / n) * l n) := by
  sorry

/-- **(7.10)** (`eq:7.10`). -/
theorem equation7_10 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (hω' : ω =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => prob n (N n) fun G => ¬ treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) =O[atTop]
      fun n => Real.exp (-(alpha (N n / n) * ω n)) := by
  sorry

/-- **Theorem 7a** (`thm:7a:upper`), (7.1). Suppose `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, and let
`α_n = α(N(n)/n)`. If `ω_n` tends arbitrarily slowly to infinity, then the probability that the
greatest tree which is a component of `Γ_{n,N(n)}` has at least
`(1/α_n) (log n - (5/2) log log n) + ω_n` points tends to `0`. The paper has `α(c)` in the place of
`α_n`. -/
theorem theorem7a_upper (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n + ω n ≤ greatestTree G) atTop (𝓝 0) := by
  sorry

/-- **Theorem 7a** (`thm:7a:lower`), (7.2). With the same assumptions, the probability that the
greatest tree has at least `(1/α_n) (log n - (5/2) log log n) - ω_n` points tends to `1`. The paper
has `α(c)` in the place of `α_n`. -/
theorem theorem7a_lower (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) atTop (𝓝 1) := by
  sorry

/-- **Theorem 7a** (`thm:7a:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` is bounded. -/
theorem theorem7a_of_isBigO (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hO : (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) =O[atTop] fun _ => (1 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => treeSize (alpha c) n + ω n ≤ greatestTree G) atTop
        (𝓝 0) ∧
      Tendsto (fun n => prob n (N n) fun G => treeSize (alpha c) n - ω n ≤ greatestTree G) atTop
        (𝓝 1) := by
  sorry

/-- **Section 7** (`s7:remark`). If `c < 1/2`, the greatest tree which is a component is at the same
time the greatest component, with probability tending to `1`. -/
theorem greatestTree_eq_greatestComponent (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => greatestTree G = greatestComponent G) atTop (𝓝 1) := by
  sorry

/-- **Section 7** (`s7:infinite`). The factor `1/α` of `log n` becomes infinitely large when `c`
tends to `1/2`. -/
theorem tendsto_one_div_alpha : Tendsto (fun c => 1 / alpha c) (𝓝[≠] (1 / 2)) atTop := by
  sorry

/-- **Section 7** (`s7:conform`). For `c = (log n) / 2k` the number `(log n) / α` tends to `k`. -/
theorem tendsto_log_div_alpha {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => Real.log n / alpha (Real.log n / (2 * k))) atTop (𝓝 k) := by
  sorry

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
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) := by
  sorry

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
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) := by
  sorry

/-- **Corollary** of Theorem 7b (`cor:7b`). The probability that `Γ_{n,N(n)}` does not contain an
isolated tree of order at least `h` is for large `n` approximately
`exp(-α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α})))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`. -/
theorem corollary7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) :
    Tendsto (fun n => (prob n (N n) fun G => ¬ h n ≤ greatestTree G) -
      Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))))) atTop (𝓝 0) := by
  sorry

/-- **Theorem 7b** (`thm:7b:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` tends to `0`. -/
theorem theorem7b_of_tendsto (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCount (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) / (2 * c * √(2 * Real.pi))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) := by
  sorry

/-- **Theorem 7b** (`thm:7b:from:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` tends to `0`. -/
theorem theorem7b_from_of_tendsto (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCountFrom (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) := by
  sorry

/-- **Corollary** of Theorem 7b (`cor:7b:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` tends to `0`. -/
theorem corollary7b_of_tendsto (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) :
    Tendsto (fun n => (prob n (N n) fun G => ¬ h n ≤ greatestTree G) -
      Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))))) atTop (𝓝 0) := by
  sorry

end Erdos1960
