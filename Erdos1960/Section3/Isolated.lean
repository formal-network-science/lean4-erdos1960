module

public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section3.Moments
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Section 3: the number of isolated subgraphs with as many edges as points

The application of Lemma 1 to the number of the isolated subgraphs of one type with `k` points and
`k` edges, when `N ~ cn`. The binomial moment of order `r` is at most `C^r / r!`, with a constant
that depends only on `k` and on `c`, so that it converges uniformly in `r`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {n k : ℕ}

/-- A sequence of functions of `r` that is dominated by `C^r / r!` and that tends to a limit for
each `r` converges uniformly in `r`. -/
theorem tendstoUniformlyOn_of_le_pow_div_factorial {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ r, Tendsto (fun n => f n r) atTop (𝓝 (g r)))
    (hC : ∀ᶠ n in atTop, ∀ r, |f n r| ≤ C ^ r / r.factorial) (s : Set ℕ) :
    TendstoUniformlyOn f g atTop s := by
  have hg : ∀ r, |g r| ≤ C ^ r / r.factorial := fun r =>
    le_of_tendsto (hf r).abs (hC.mono fun n h => h r)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : Tendsto (fun r : ℕ => C ^ r / (r.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop C
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hε))
  have h2 : ∀ᶠ n in atTop, ∀ r ∈ range R, dist (g r) (f n r) < ε := by
    rw [eventually_all_finset]
    intro r _
    filter_upwards [Metric.tendsto_nhds.1 (hf r) ε hε] with n hn
    rwa [dist_comm]
  filter_upwards [hC, h2] with n h3 h4 r _
  rcases lt_or_ge r R with h | h
  · exact h4 r (mem_range.2 h)
  · rw [Real.dist_eq]
    calc |g r - f n r| ≤ |g r| + |f n r| := abs_sub _ _
      _ < ε := by linarith [hg r, h3 r, hR r h]

/-- The probability that given subgraphs with `v ≥ 3` points and `v` edges are isolated is at most
the bound `(N / binom(n, 2))^v` of the probability that `Γ_{n,N}` contains them. -/
theorem isoProb_self_le {n N v : ℕ} (h : N ≤ n.choose 2) (hv : 3 ≤ v) (hvn : v ≤ n) :
    isoProb n N v v ≤ ((N : ℝ) / n.choose 2) ^ v := by
  refine le_trans ?_ (edgeProb_le h v)
  unfold isoProb edgeProb
  split_ifs with hN
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 : (n - v).choose 2 + v ≤ n.choose 2 := by
      have h2 : ((n - v).choose 2 : ℝ) + v ≤ n.choose 2 := by
        rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hvn]
        have h3 : (3 : ℝ) ≤ v := by exact_mod_cast hv
        have h4 : (v : ℝ) ≤ n := by exact_mod_cast hvn
        nlinarith
      exact_mod_cast h2
    exact_mod_cast Nat.choose_le_choose _ (by omega)
  · exact le_rfl

/-- The number of the isolated subgraphs of one type with `k` points and `k` edges, of which there
are `T k!` on `k` labelled points, has a Poisson distribution in the limit when `N ~ cn`. Its mean
value is `T (2c e^{-2c})^k`. -/
theorem tendsto_prob_poisson_of_isolated (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (X : ∀ n, SimpleGraph (Fin n) → ℕ) {T : ℝ}
    (hT : 0 ≤ T) (hX : ∀ n r, mean n (N n) (fun G => ((X n G).descFactorial r : ℝ)) =
      T ^ r * n.descFactorial (r * k) * isoProb n (N n) (r * k) (r * k)) (j : ℕ) {a : ℝ}
    (ha : a = T * (2 * c * Real.exp (-(2 * c))) ^ k) :
    Tendsto (fun n => prob n (N n) fun G => X n G = j) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  have hAd := admissible_of_tendsto_div hN
  have hinf := tendsto_atTop_of_tendsto_div hc hN
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- the binomial moments
  have hchoose : ∀ n r, mean n (N n) (fun G => ((X n G).choose r : ℝ)) =
      T ^ r * n.descFactorial (r * k) * isoProb n (N n) (r * k) (r * k) / r.factorial := by
    intro n r
    rw [← hX, div_eq_inv_mul, ← mean_const_mul]
    refine mean_congr fun G _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have : (r.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- their limits
  have hlim : ∀ r, Tendsto (fun n => mean n (N n) fun G => ((X n G).choose r : ℝ)) atTop
      (𝓝 (a ^ r / r.factorial)) := by
    intro r
    simp only [hchoose]
    refine Tendsto.div_const ?_ _
    have h1 := (isEquivalent_descFactorial (r * k)).mul
      (isoProb_isEquivalent hinf (isBigO_of_tendsto_div hN) (r * k) (r * k))
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (r * k) * ((2 * N n / (n : ℝ) ^ 2) ^ (r * k) *
        Real.exp (-(2 * N n / n * (r * k : ℕ))))) atTop
        (𝓝 ((2 * c * Real.exp (-(2 * c))) ^ (r * k))) := by
      have h3 := tendsto_two_mul_div hN
      have h4 := (h3.mul ((Real.continuous_exp.tendsto _).comp h3.neg)).pow (r * k)
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn : (n : ℝ) ≠ 0 := by positivity
      simp only [Function.comp_apply]
      rw [mul_pow, ← Real.exp_natCast_mul, ← mul_assoc, ← mul_pow]
      congr 2
      · field_simp
      · ring
    have h5 := (h1.symm.tendsto_nhds h2).const_mul (T ^ r)
    rw [ha, mul_pow, ← pow_mul, mul_comm k r]
    refine h5.congr fun n => ?_
    simp only [Pi.mul_apply]
    ring
  -- their bounds
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ᶠ n in atTop, (N n : ℝ) / n ≤ b :=
    ⟨c + 1, hN.eventually_le_const (lt_add_one c)⟩
  have hbound : ∀ᶠ n in atTop, ∀ r, |mean n (N n) fun G => ((X n G).choose r : ℝ)| ≤
      (T * (4 * b) ^ k) ^ r / r.factorial := by
    filter_upwards [hb, hAd, eventually_ge_atTop 2] with n h1 h2 h3 r
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h3
    have hn0 : (0 : ℝ) < n := by linarith
    have hb0 : 0 ≤ b := le_trans (by positivity) h1
    rw [abs_of_nonneg (mean_nonneg fun _ _ => Nat.cast_nonneg _), hchoose]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h4 : (0 : ℝ) < (n.choose 2).choose (N n) := by exact_mod_cast Nat.choose_pos h2
      simp [isoProb, h4.ne']
    rcases lt_or_ge n (r * k) with h4 | h4
    · rw [Nat.descFactorial_of_lt h4]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      positivity
    have h5 : (n : ℝ) * ((N n : ℝ) / n.choose 2) ≤ 4 * b := by
      rw [Nat.cast_choose_two, ← mul_div_assoc, div_le_iff₀ (by nlinarith)]
      rw [div_le_iff₀ hn0] at h1
      nlinarith [mul_nonneg hb0 hn0.le, mul_nonneg (mul_nonneg hb0 hn0.le) hn0.le]
    have h6 : isoProb n (N n) (r * k) (r * k) ≤ ((N n : ℝ) / n.choose 2) ^ (r * k) :=
      isoProb_self_le h2 (by nlinarith) h4
    have h7 : (n.descFactorial (r * k) : ℝ) ≤ (n : ℝ) ^ (r * k) := by
      exact_mod_cast Nat.descFactorial_le_pow n (r * k)
    have h8 := isoProb_nonneg n (N n) (r * k) (r * k)
    calc T ^ r * n.descFactorial (r * k) * isoProb n (N n) (r * k) (r * k)
        ≤ T ^ r * (n : ℝ) ^ (r * k) * ((N n : ℝ) / n.choose 2) ^ (r * k) := by gcongr
      _ = T ^ r * (n * ((N n : ℝ) / n.choose 2)) ^ (r * k) := by rw [mul_pow]; ring
      _ ≤ T ^ r * (4 * b) ^ (r * k) := by gcongr
      _ = _ := by rw [mul_pow T, ← pow_mul, mul_comm k r]
  exact tendsto_prob_poisson_of_uniform hAd X ha0
    (tendstoUniformlyOn_of_le_pow_div_factorial hlim hbound _) j

end Erdos1960
