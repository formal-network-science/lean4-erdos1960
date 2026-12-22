module

public import Erdos1960.Model.Asymptotic
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 10: Theorem 10

The degrees of the points of `Γ_{n,N}`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-! ### The edges of a given set of pairs -/

section Star

open Finset

open Classical in
/-- The degree of the point `v` is the number of edges among the pairs that contain `v`. -/
private theorem deg_eq_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = #{e ∈ touching {v} | e ∈ G.edgeSet} := by
  have h : G.incidenceSet v = ({e ∈ touching {v} | e ∈ G.edgeSet} : Finset (Sym2 (Fin n))) := by
    ext e
    simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, coe_filter, touching, mem_filter,
      mem_singleton, exists_eq_left]
    exact ⟨fun h => ⟨⟨edgeSet_subset_pairs G h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [deg, ← Nat.card_coe_set_eq, ← Nat.card_congr (G.incidenceSetEquivNeighborSet v),
    Nat.card_coe_set_eq, h, Set.ncard_coe_finset]

private theorem card_touching_singleton {n : ℕ} (v : Fin n) : #(touching {v}) = n - 1 := by
  have h1 := card_touching {v}
  have h2 := Nat.succ_pred_eq_of_pos (Fin.pos v)
  have h3 : n.choose 2 = (n - 1) + (n - 1).choose 2 := by
    conv_lhs => rw [← h2]
    rw [Nat.succ_eq_add_one, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    rfl
  rw [card_singleton] at h1
  omega

private theorem touching_subset_pairs {n : ℕ} (A : Finset (Fin n)) : touching A ⊆ pairs n := by
  classical
  exact filter_subset _ _

open Classical in
/-- The probability that the edges among the pairs of `Q` are one of given sets of `s` pairs. -/
theorem prob_filter_mem {n N s : ℕ} {Q : Finset (Sym2 (Fin n))} (hQ : Q ⊆ pairs n) (hs : s ≤ N)
    (F : Finset (Finset (Sym2 (Fin n)))) (hF : ∀ S ∈ F, S ⊆ Q ∧ #S = s) :
    prob n N (fun G => {e ∈ Q | e ∈ G.edgeSet} ∈ F) =
      #F * ((n.choose 2 - #Q).choose (N - s) / (n.choose 2).choose N) := by
  have key : ∀ G : SimpleGraph (Fin n), ∀ S ∈ F, {e ∈ Q | e ∈ G.edgeSet} = S ↔
      (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
        Disjoint ((Q \ S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) G.edgeSet := by
    intro G S hS
    constructor
    · rintro rfl
      refine ⟨fun e he => (mem_filter.1 he).2, Set.disjoint_left.2 fun e he he' => ?_⟩
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_coe.1 he)
      exact h2 (mem_filter.2 ⟨h1, he'⟩)
    · rintro ⟨h1, h2⟩
      ext e
      refine ⟨fun he => ?_, fun he => mem_filter.2 ⟨(hF S hS).1 he, h1 he⟩⟩
      by_contra h3
      exact Set.disjoint_left.1 h2 (mem_coe.2 (mem_sdiff.2 ⟨(mem_filter.1 he).1, h3⟩))
        (mem_filter.1 he).2
  have h1 : prob n N (fun G => {e ∈ Q | e ∈ G.edgeSet} ∈ F) =
      ∑ S ∈ F, prob n N (fun G => {e ∈ Q | e ∈ G.edgeSet} = S) := by
    simp only [prob_eq_mean]
    rw [← mean_sum]
    exact mean_congr fun G _ => by convert (sum_ite_eq F _ fun _ => (1 : ℝ)).symm
  rw [h1, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  have hc := card_le_card (hF S hS).1
  rw [prob_congr fun G _ => key G S hS, prob_edges ((hF S hS).1.trans hQ)
    (sdiff_subset.trans hQ) disjoint_sdiff ((hF S hS).2.trans_le hs),
    card_sdiff_of_subset (hF S hS).1, (hF S hS).2]
  rw [(hF S hS).2] at hc
  congr 3
  omega

end Star

/-- **Section 10** (`thm:10:exact`). The probability that a given point is connected with exactly
`r` others. -/
theorem prob_deg_eq {n N r : ℕ} (h : N ≤ n.choose 2) (hr : r ≤ N) (v : Fin n) :
    prob n N (fun G => deg G v = r) =
      (n - 1).choose r * (((n - 1).choose 2).choose (N - r) : ℝ) / (n.choose 2).choose N := by
  classical
  have h1 := prob_filter_mem (touching_subset_pairs {v}) hr ((touching {v}).powersetCard r)
    fun S hS => Finset.mem_powersetCard.1 hS
  have h2 := card_touching ({v} : Finset (Fin n))
  rw [Finset.card_singleton] at h2
  rw [Finset.card_powersetCard, card_touching_singleton, ← mul_div_assoc,
    show n.choose 2 - (n - 1) = (n - 1).choose 2 by
      rw [card_touching_singleton] at h2; omega] at h1
  rw [← h1]
  refine prob_congr fun G _ => ?_
  rw [Finset.mem_powersetCard, deg_eq_card]
  exact ⟨fun h => ⟨Finset.filter_subset _ _, h⟩, fun h => h.2⟩

/-- The probability that a given point has the degree `r`, as the probability that a given star of
order `r + 1` is a star of `Γ_{n,N}` and its centre has no other edge, for the
`binom(n - 1, r)` stars. -/
theorem prob_deg_eq_isoProb {n N r : ℕ} (h : N ≤ n.choose 2) (hr : r ≤ N) (v : Fin n) :
    prob n N (fun G => deg G v = r) = (n - 1).choose r * isoProb n N 1 r := by
  rw [prob_deg_eq h hr, isoProb, ite_eq_left hr, mul_div_assoc]

/-! ### The approximation by the Poisson law -/

/-- The order of `isoProb` for fixed numbers `v` and `e` of points and of edges, if `N(n)` tends to
infinity and `N(n) = o(n^{3/2})`. -/
private theorem isoProb_isEquivalent_of_fixed (hN : Tendsto N atTop atTop)
    (hN' : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) (v e : ℕ) :
    (fun n => isoProb n (N n) v e) ~[atTop] fun n =>
      (2 * N n / (n : ℝ) ^ 2) ^ e * Real.exp (-(2 * v * N n / n)) := by
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  have a0 : Tendsto (fun n => (N n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 0) :=
    hN'.tendsto_div_nhds_zero
  have a1 : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp hN
  have a3 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have a2 : Tendsto (fun n => (N n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h4 := a0.mul h3
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hn0] with n hn
    rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hn]
    norm_num
  have a4 : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h6 := a0.pow 2
    rw [zero_pow (by norm_num)] at h6
    refine h6.congr' ?_
    filter_upwards [hn0] with n hn
    rw [div_pow, ← Real.rpow_mul_natCast hn.le]
    norm_num
  -- the error of the exponent
  let B : ℕ → ℝ := fun n => (e ^ 2 / 2 + e) * (1 / N n) + e ^ 3 * (1 / N n) ^ 2 +
    (2 * v ^ 2 + 3 * v + 8 * e) * (N n / (n : ℝ) ^ 2) + (4 * e * v + 2 * e) * (1 / n) +
    128 * v * ((N n : ℝ) ^ 2 / (n : ℝ) ^ 3)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((((a1.const_mul ((e : ℝ) ^ 2 / 2 + e)).add
      ((a1.pow 2).const_mul ((e : ℝ) ^ 3))).add
      (a2.const_mul (2 * (v : ℝ) ^ 2 + 3 * v + 8 * e))).add
      (a3.const_mul (4 * (e : ℝ) * v + 2 * e))).add (a4.const_mul (128 * (v : ℝ)))
  have key : ∀ᶠ n in atTop, ∃ d : ℝ, |d| ≤ B n ∧ isoProb n (N n) v e =
      (2 * N n / (n : ℝ) ^ 2) ^ e * Real.exp (-(2 * v * N n / n)) * Real.exp d := by
    filter_upwards [hn0, eventually_ge_atTop (2 * v), hN.eventually_ge_atTop (2 * e + 1),
      a2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32)] with n hn hvn heN hNn
    have hNn' : 32 * N n ≤ n ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hNn
      have : 32 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    obtain ⟨θ, hθ, h⟩ := isoProb_eq hvn (by omega : e ≤ N n) hNn'
    have hN0 : (0 : ℝ) < N n := by exact_mod_cast (by omega : 0 < N n)
    have heN' : (e : ℝ) ≤ N n / 2 := by
      have : (2 * e + 1 : ℝ) ≤ N n := by exact_mod_cast heN
      linarith
    have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
    set x : ℝ := v / n with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 2 := by
      rw [hx, div_le_iff₀ hn]
      have : (2 * v : ℝ) ≤ n := by exact_mod_cast hvn
      linarith
    have b1 := abs_le.1 (Real.abs_logFalling_add_le hN0 heN')
    have b2 := abs_le.1 (Real.abs_log_one_sub_le hx0 hx1)
    have b3 : |Real.log (1 - x) + x| ≤ x ^ 2 := by
      have h1 := Real.le_log_one_sub hx0 hx1
      have h2 := Real.log_one_sub_le hx0 (by linarith)
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx1)]
    have b3' := abs_le.1 b3
    have b4 := abs_le.1 hθ
    refine ⟨Real.logFalling (N n) e + (2 * N n * (Real.log (1 - x) + x) -
      2 * e * Real.log (1 - x)) + θ, ?_, ?_⟩
    · have c1 : |Real.logFalling (N n) e| ≤
          (e : ℝ) ^ 2 / (2 * N n) + (e / N n + (e : ℝ) ^ 3 / (N n : ℝ) ^ 2) := by
        have : 0 ≤ (e : ℝ) ^ 2 / (2 * N n) := by positivity
        rw [abs_le]; constructor <;> linarith
      have c2 : |2 * N n * (Real.log (1 - x) + x) - 2 * e * Real.log (1 - x)| ≤
          2 * N n * x ^ 2 + 2 * e * (2 * x) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N n)]; gcongr
        · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * e)]
          gcongr; exact Real.abs_log_one_sub_le hx0 hx1
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add c1 c2))
        hθ).trans (le_of_eq ?_))
      simp only [B, hx]
      field_simp
      ring
    · rw [h, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      congr 2
      rw [hx]
      field_simp
      ring
  obtain ⟨d, hd⟩ := Filter.skolem.1 key
  have hd0 : Tendsto d atTop (𝓝 0) :=
    squeeze_zero_norm' (hd.mono fun n h => h.1) hB
  have h1 := (Real.continuous_exp.tendsto 0).comp hd0
  rw [Real.exp_zero] at h1
  refine isEquivalent_of_tendsto_one (h1.congr' ?_)
  filter_upwards [hd, hn0, hN.eventually_gt_atTop 0] with n hn hn0 hN0
  have hN0 : (0 : ℝ) < N n := by exact_mod_cast hN0
  rw [Pi.div_apply, hn.2, mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- `binom(n - 1, r) ~ n^r / r!` for a fixed `r`. -/
private theorem choose_pred_isEquivalent (r : ℕ) :
    (fun n : ℕ => ((n - 1).choose r : ℝ)) ~[atTop] fun n => (n : ℝ) ^ r / r.factorial := by
  have h1 : (fun n : ℕ => ((n - 1).choose r : ℝ)) ~[atTop]
      fun n => ((n - 1 : ℕ) : ℝ) ^ r / r.factorial :=
    (isEquivalent_choose r).comp_tendsto (tendsto_sub_atTop_nat 1)
  refine h1.trans (IsEquivalent.div ?_ IsEquivalent.refl)
  refine IsEquivalent.pow ?_ r
  refine isEquivalent_of_tendsto_one ?_
  have h2 : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat 1).const_sub (1 : ℝ)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Pi.div_apply, Nat.cast_sub hn]
  field_simp
  simp

/-- The asymptotic value of the quotient of binomial coefficients in the proof of Theorem 10. -/
private theorem deg_isEquivalent (hN : Tendsto N atTop atTop)
    (hN' : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) (r : ℕ) :
    (fun n => (n - 1).choose r * (((n - 1).choose 2).choose (N n - r) : ℝ) /
      (n.choose 2).choose (N n)) ~[atTop] fun n =>
        (2 * N n / n) ^ r * Real.exp (-(2 * N n / n)) / r.factorial := by
  refine (((choose_pred_isEquivalent r).mul (isoProb_isEquivalent_of_fixed hN hN' 1 r)).congr_left
    ?_).congr_right ?_
  · filter_upwards [hN.eventually_ge_atTop r] with n hn
    rw [Pi.mul_apply, isoProb, ite_eq_left hn, mul_div_assoc]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 2 * (N n : ℝ) / n = n * (2 * N n / (n : ℝ) ^ 2) := by field_simp
    rw [Pi.mul_apply, Nat.cast_one, mul_one, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow, ← h1]

/-- `N(n) ~ cn` with `c > 0` tends to infinity. -/
private theorem tendsto_atTop_of_linear (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) : Tendsto N atTop atTop := by
  have h := hN.pos_mul_atTop hc tendsto_natCast_atTop_atTop
  refine tendsto_natCast_atTop_iff.1 (h.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- `N(n) ~ cn` is of smaller order than `n^{3/2}`. -/
private theorem isLittleO_of_linear (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h4 := hN.mul h3
  rw [mul_zero] at h4
  refine (isLittleO_iff_tendsto' ?_).2 (h4.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn h
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h (Real.rpow_pos_of_pos hn _).ne'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_div]
    congr 1
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn]
    norm_num

/-- For `N(n) ~ cn` the number of edges is at most the number of pairs from some point on. -/
private theorem admissible_of_linear (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Admissible N := by
  filter_upwards [hN.eventually_le_const (lt_add_one c), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (c + 1) + 1)] with n h1 hn h2
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn] at h1
  have : (N n : ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast this

/-- `N(n) = o(n^{3/2})` is at most the number of pairs from some point on. -/
private theorem admissible_of_isLittleO
    (hN' : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :
    Admissible N := by
  filter_upwards [hN'.bound (by norm_num : (0 : ℝ) < 1 / 4), eventually_ge_atTop 2] with n h1 h2
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have h3 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_two] at h3
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at h1
  have : (N n : ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast this

/-- **Section 10** (`thm:10:asymptotic`), the asymptotic value in the proof of Theorem 10. The
probability that a given point is connected with exactly `r` others is asymptotically equal to
`(2N/n)^r e^{-2N/n} / r!`, if `N(n)` tends to infinity and `N(n) = o(n^{3/2})`. The paper states no
condition for `N(n)`, but both are needed. -/
theorem prob_deg_asymptotic (hN : Tendsto N atTop atTop)
    (hN' : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) (r : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Fin n, |prob n (N n) (fun G => deg G v = r) /
      ((2 * N n / n) ^ r * Real.exp (-(2 * N n / n)) / r.factorial) - 1| < ε := by
  have h0 : ∀ᶠ n in atTop,
      (2 * (N n : ℝ) / n) ^ r * Real.exp (-(2 * N n / n)) / r.factorial ≠ 0 := by
    filter_upwards [hN.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 h2
    have h1 : (0 : ℝ) < N n := by exact_mod_cast h1
    have h2 : (0 : ℝ) < n := by exact_mod_cast h2
    positivity
  filter_upwards [(Metric.tendsto_nhds.1
    ((isEquivalent_iff_tendsto_one h0).1 (deg_isEquivalent hN hN' r))) ε hε,
    admissible_of_isLittleO hN', hN.eventually_ge_atTop r] with n h1 h2 h3 v
  rw [prob_deg_eq h2 h3]
  exact h1

/-- **Theorem 10** (`thm:10:poisson`), (10.3). For `N(n) ~ cn` with `c > 0`, the degree of any given
point has in the limit the Poisson distribution with mean value `2c`. -/
theorem theorem10_poisson (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Fin n, |prob n (N n) (fun G => deg G v = j) -
      (2 * c) ^ j * Real.exp (-(2 * c)) / j.factorial| < ε := by
  -- the value in the asymptotic formula tends to the Poisson probability
  have h1 : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop (𝓝 (2 * c)) :=
    (hN.const_mul 2).congr fun n => by rw [mul_div_assoc]
  have h2 : Tendsto (fun n => (2 * (N n : ℝ) / n) ^ j * Real.exp (-(2 * N n / n)) / j.factorial)
      atTop (𝓝 ((2 * c) ^ j * Real.exp (-(2 * c)) / j.factorial)) :=
    ((h1.pow j).mul ((Real.continuous_exp.tendsto _).comp h1.neg)).div_const _
  set π : ℝ := (2 * c) ^ j * Real.exp (-(2 * c)) / j.factorial with hπ
  have hπ0 : 0 < π := by positivity
  have hN0 := tendsto_atTop_of_linear hc hN
  filter_upwards [prob_deg_asymptotic hN0 (isLittleO_of_linear hN) j
      (div_pos hε (by positivity : (0 : ℝ) < 2 * (π + 1))),
    (Metric.tendsto_nhds.1 h2) (min 1 (ε / 2)) (by positivity), h2.eventually_const_lt hπ0]
    with n h3 h4 h5 v
  have h3 := h3 v
  set a : ℝ := (2 * (N n : ℝ) / n) ^ j * Real.exp (-(2 * N n / n)) / j.factorial with ha
  rw [Real.dist_eq] at h4
  have h6 : a ≤ π + 1 := by linarith [(abs_lt.1 (h4.trans_le (min_le_left _ _))).2]
  have h7 : |prob n (N n) (fun G => deg G v = j) - a| < ε / 2 := by
    have e1 : prob n (N n) (fun G => deg G v = j) - a =
        a * (prob n (N n) (fun G => deg G v = j) / a - 1) := by
      field_simp
    rw [e1, abs_mul, abs_of_pos h5]
    calc _ < a * (ε / (2 * (π + 1))) := mul_lt_mul_of_pos_left h3 h5
      _ ≤ (π + 1) * (ε / (2 * (π + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc _ ≤ |prob n (N n) (fun G => deg G v = j) - a| + |a - π| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h7 (h4.trans_le (min_le_right _ _))
    _ = ε := add_halves ε

/-! ### The number of points of a given degree -/

section Pairs

open Finset

/-- The probability that two given points both have the degree `r`: either they are joined, or their
edges are two sets of `r` edges without a common edge. -/
theorem prob_deg_deg_le {n N r : ℕ} (h : N ≤ n.choose 2) (hr : 2 * r ≤ N) {u v : Fin n}
    (huv : u ≠ v) : prob n N (fun G => deg G u = r ∧ deg G v = r) ≤
      N / n.choose 2 + ((n - 1).choose r : ℝ) ^ 2 * isoProb n N 2 (2 * r) := by
  classical
  have mem_touching : ∀ (A : Finset (Fin n)) (e : Sym2 (Fin n)),
      e ∈ touching A ↔ e ∈ pairs n ∧ ∃ v ∈ A, v ∈ e := fun A e => by simp [touching]
  set Q := touching {u, v} with hQ
  set U := touching {u} \ touching {v} with hU
  set V := touching {v} \ touching {u} with hV
  set F := (U.powersetCard r ×ˢ V.powersetCard r).image fun p => p.1 ∪ p.2 with hF
  have hUV : Disjoint U V := disjoint_left.2 fun e he he' =>
    (mem_sdiff.1 he').2 (mem_sdiff.1 he).1
  have hFQ : ∀ S ∈ F, S ⊆ Q ∧ #S = 2 * r := by
    intro S hS
    obtain ⟨⟨S₁, S₂⟩, hp, rfl⟩ := mem_image.1 hS
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨h1, h1'⟩ := mem_powersetCard.1 h1
    obtain ⟨h2, h2'⟩ := mem_powersetCard.1 h2
    refine ⟨union_subset (fun e he => ?_) fun e he => ?_, ?_⟩
    · obtain ⟨h3, w, hw, hwe⟩ := (mem_touching _ _).1 (mem_sdiff.1 (h1 he)).1
      rw [mem_singleton] at hw
      exact (mem_touching _ _).2 ⟨h3, w, by simp [hw], hwe⟩
    · obtain ⟨h3, w, hw, hwe⟩ := (mem_touching _ _).1 (mem_sdiff.1 (h2 he)).1
      rw [mem_singleton] at hw
      exact (mem_touching _ _).2 ⟨h3, w, by simp [hw], hwe⟩
    · rw [card_union_of_disjoint (hUV.mono h1 h2), h1', h2', two_mul]
  have hFc : (#F : ℝ) ≤ ((n - 1).choose r : ℝ) ^ 2 := by
    have h1 : ∀ w x : Fin n, #((touching {w} \ touching {x}).powersetCard r) ≤
        (n - 1).choose r := fun w x => by
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ ((card_le_card sdiff_subset).trans_eq
        (card_touching_singleton w))
    have h2 : #F ≤ (n - 1).choose r ^ 2 := by
      refine card_image_le.trans ?_
      rw [card_product, sq]
      exact Nat.mul_le_mul (h1 u v) (h1 v u)
    exact_mod_cast h2
  have hcard : n.choose 2 - #Q = (n - 2).choose 2 := by
    have := card_touching ({u, v} : Finset (Fin n))
    rw [← hQ, card_pair huv] at this
    omega
  have h1 := prob_filter_mem (touching_subset_pairs {u, v}) hr F hFQ
  rw [← hQ, hcard] at h1
  have h2 : isoProb n N 2 (2 * r) =
      ((n - 2).choose 2).choose (N - 2 * r) / (n.choose 2).choose N := by
    rw [isoProb, ite_eq_left hr]
  rw [← h2] at h1
  have hp : ({s(u, v)} : Finset (Sym2 (Fin n))) ⊆ pairs n := by
    rw [singleton_subset_iff, mem_pairs, Sym2.mk_isDiag_iff]; exact huv
  have h3 := prob_subset_le hp h
  rw [card_singleton, pow_one] at h3
  calc prob n N (fun G => deg G u = r ∧ deg G v = r)
      ≤ prob n N (fun G => (({s(u, v)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∨
          {e ∈ Q | e ∈ G.edgeSet} ∈ F) := prob_mono fun G _ hG => by
        by_cases huvG : s(u, v) ∈ G.edgeSet
        · exact Or.inl (by simpa using huvG)
        refine Or.inr (mem_image.2 ⟨({e ∈ touching {u} | e ∈ G.edgeSet},
          {e ∈ touching {v} | e ∈ G.edgeSet}), mem_product.2 ⟨?_, ?_⟩, ?_⟩)
        · refine mem_powersetCard.2 ⟨fun e he => ?_, by rw [← hG.1, deg_eq_card]⟩
          obtain ⟨h4, h5⟩ := mem_filter.1 he
          refine mem_sdiff.2 ⟨h4, fun h6 => huvG ?_⟩
          have h4 : u ∈ e := by simpa using ((mem_touching _ _).1 h4).2
          have h6 : v ∈ e := by simpa using ((mem_touching _ _).1 h6).2
          rwa [← (Sym2.mem_and_mem_iff huv).1 ⟨h4, h6⟩]
        · refine mem_powersetCard.2 ⟨fun e he => ?_, by rw [← hG.2, deg_eq_card]⟩
          obtain ⟨h4, h5⟩ := mem_filter.1 he
          refine mem_sdiff.2 ⟨h4, fun h6 => huvG ?_⟩
          have h4 : v ∈ e := by simpa using ((mem_touching _ _).1 h4).2
          have h6 : u ∈ e := by simpa using ((mem_touching _ _).1 h6).2
          rwa [← (Sym2.mem_and_mem_iff huv).1 ⟨h6, h4⟩]
        · ext e
          simp only [mem_union, mem_filter, mem_touching, hQ, mem_insert, mem_singleton,
            exists_eq_or_imp, exists_eq_left]
          tauto
    _ ≤ _ := (prob_or_le _ _).trans (add_le_add h3 (by
        rw [h1]; exact mul_le_mul_of_nonneg_right hFc (isoProb_nonneg _ _ _ _)))

/-- The variance of the number of points of the degree `r`. -/
theorem variance_deg_count_le {n N r : ℕ} (h : N ≤ n.choose 2) (hr : 2 * r ≤ N) :
    variance n N (fun G => ({v | deg G v = r}.ncard : ℝ)) ≤
      n + n ^ 2 * (N / n.choose 2 + ((n - 1).choose r : ℝ) ^ 2 * isoProb n N 2 (2 * r)) -
        (n * ((n - 1).choose r * isoProb n N 1 r)) ^ 2 ∧
    mean n N (fun G => ({v | deg G v = r}.ncard : ℝ)) =
      n * ((n - 1).choose r * isoProb n N 1 r) := by
  classical
  have hX : ∀ G : SimpleGraph (Fin n), ({v | deg G v = r}.ncard : ℝ) =
      ∑ v, if deg G v = r then (1 : ℝ) else 0 := fun G => by
    rw [sum_boole, ← Set.ncard_coe_finset, coe_filter]
    simp
  have hmean : mean n N (fun G => ({v | deg G v = r}.ncard : ℝ)) =
      n * ((n - 1).choose r * isoProb n N 1 r) := by
    have h1 : ∀ v : Fin n, (mean n N fun G => if deg G v = r then (1 : ℝ) else 0) =
        (n - 1).choose r * isoProb n N 1 r := fun v => by
      rw [← prob_deg_eq_isoProb h (by omega) v, prob_eq_mean]
      congr!
    simp only [hX]
    rw [mean_sum, sum_congr rfl fun v _ => h1 v, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  refine ⟨?_, hmean⟩
  rw [variance_eq h, hmean]
  refine sub_le_sub_right ?_ _
  set c := (N : ℝ) / n.choose 2 + ((n - 1).choose r : ℝ) ^ 2 * isoProb n N 2 (2 * r) with hc
  have hc0 : 0 ≤ c := add_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (isoProb_nonneg _ _ _ _))
  have h1 : mean n N (fun G => ({v | deg G v = r}.ncard : ℝ) ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, prob n N (fun G => deg G u = r ∧ deg G v = r) := by
    simp only [hX, sq, sum_mul_sum]
    rw [mean_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mean_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [prob_eq_mean]
    exact mean_congr fun G _ => by
      by_cases h1 : deg G u = r <;> by_cases h2 : deg G v = r <;> simp [h1, h2]
  rw [h1]
  calc ∑ u : Fin n, ∑ v : Fin n, prob n N (fun G => deg G u = r ∧ deg G v = r)
      ≤ ∑ u : Fin n, ∑ v : Fin n, ((if u = v then 1 else 0) + c) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => by
          split_ifs with huv
          · exact (prob_le_one _).trans (le_add_of_nonneg_right hc0)
          · rw [zero_add]; exact prob_deg_deg_le h hr huv
    _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring

end Pairs

/-- **Section 10** (`s10:degree-count`). For `N(n) ~ cn` the number of points having the degree `r`
is approximately `n (2c)^r e^{-2c} / r!`. -/
theorem degree_count_law_of_large_numbers (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (r : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |({v | deg G v = r}.ncard : ℝ) / n -
      (2 * c) ^ r * Real.exp (-(2 * c)) / r.factorial| < η) atTop (𝓝 1) := by
  set π : ℝ := (2 * c) ^ r * Real.exp (-(2 * c)) / r.factorial with hπ
  have hN0 := tendsto_atTop_of_linear hc hN
  have hN1 := isLittleO_of_linear hN
  -- the probabilities for one and for two points
  let p : ℕ → ℝ := fun n => (n - 1).choose r * isoProb n (N n) 1 r
  let q : ℕ → ℝ := fun n => ((n - 1).choose r : ℝ) ^ 2 * isoProb n (N n) 2 (2 * r)
  have hp : Tendsto p atTop (𝓝 π) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [theorem10_poisson hc hN r hε, admissible_of_linear hN,
      hN0.eventually_ge_atTop r, eventually_gt_atTop 0] with n h1 h2 h3 h4
    rw [Real.dist_eq]
    simpa only [p, prob_deg_eq_isoProb h2 h3] using h1 ⟨0, h4⟩
  have h2c : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop (𝓝 (2 * c)) :=
    (hN.const_mul 2).congr fun n => by rw [mul_div_assoc]
  have hq : Tendsto q atTop (𝓝 (π ^ 2)) := by
    refine (((choose_pred_isEquivalent r).pow 2).mul
      (isoProb_isEquivalent_of_fixed hN0 hN1 2 (2 * r))).symm.tendsto_nhds ?_
    have h1 := (((h2c.pow r).pow 2).mul ((Real.continuous_exp.tendsto _).comp
      (h2c.const_mul 2).neg)).div_const ((r.factorial : ℝ) ^ 2)
    have h2 : ((2 * c) ^ r) ^ 2 * Real.exp (-(2 * (2 * c))) / (r.factorial : ℝ) ^ 2 = π ^ 2 := by
      rw [hπ, div_pow, mul_pow _ (Real.exp _), ← Real.exp_natCast_mul]
      congr 3
      push_cast; ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : 2 * (N n : ℝ) / n = n * (2 * N n / (n : ℝ) ^ 2) := by field_simp
    have h4 : 2 * ((2 : ℕ) : ℝ) * (N n : ℝ) / n = 2 * (2 * N n / n) := by push_cast; ring
    simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
    rw [h4, h3, mul_pow (n : ℝ), mul_pow, pow_mul', div_pow]
    ring
  -- Chebyshev's inequality
  let V : ℕ → ℝ := fun n => (1 / n + 4 * (N n / n * (1 / n)) + q n - p n ^ 2) * (4 / η ^ 2)
  have hV : Tendsto V atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have h2 := ((((h1.add ((hN.mul h1).const_mul 4)).add hq).sub (hp.pow 2)).mul_const (4 / η ^ 2))
    simpa [V] using h2
  have hlow : Tendsto (fun n => 1 - V n) atTop (𝓝 1) := by simpa using hV.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [admissible_of_linear hN, hN0.eventually_ge_atTop (2 * r),
    eventually_ge_atTop 2, (Metric.tendsto_nhds.1 hp) (η / 2) (by positivity)]
    with n h1 h2 h3 h4
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0 : ℝ) < n := by linarith
  rw [Real.dist_eq] at h4
  obtain ⟨h5, h6⟩ := variance_deg_count_le h1 h2
  have h7 := prob_abs_sub_mean_le (n := n) (N := N n)
    (fun G => ({v | deg G v = r}.ncard : ℝ)) (a := n * (η / 2)) (by positivity)
  have h8 : prob n (N n) (fun G => ¬ |({v | deg G v = r}.ncard : ℝ) / n - π| < η) ≤ V n := by
    refine (prob_mono fun G _ hG => ?_).trans (h7.trans ?_)
    · rw [h6]
      rw [not_lt] at hG
      have h9 : ({v | deg G v = r}.ncard : ℝ) - n * ((n - 1).choose r * isoProb n (N n) 1 r) =
          n * (({v | deg G v = r}.ncard : ℝ) / n - p n) := by
        simp only [p]; field_simp
      rw [h9, abs_mul, abs_of_pos hn]
      refine mul_le_mul_of_nonneg_left ?_ hn.le
      have := abs_sub_le (({v | deg G v = r}.ncard : ℝ) / n) (p n) π
      linarith
    · have h9 : (N n : ℝ) / n.choose 2 ≤ 4 * (N n / n * (1 / n)) := by
        have hM : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by rw [Nat.cast_choose_two]; nlinarith
        calc (N n : ℝ) / n.choose 2 ≤ N n / ((n : ℝ) ^ 2 / 4) := by gcongr
          _ = _ := by field_simp
      have h10 : (n : ℝ) + n ^ 2 * (N n / n.choose 2 + q n) - (n * p n) ^ 2 ≤
          n ^ 2 * (1 / n + 4 * (N n / n * (1 / n)) + q n - p n ^ 2) := by
        have e1 : (n : ℝ) = n ^ 2 * (1 / n) := by field_simp
        have e2 := mul_le_mul_of_nonneg_left h9 (sq_nonneg (n : ℝ))
        nlinarith
      calc _ ≤ (n ^ 2 * (1 / n + 4 * (N n / n * (1 / n)) + q n - p n ^ 2)) /
            (n * (η / 2)) ^ 2 := by gcongr; exact h5.trans h10
        _ = V n := by simp only [V]; field_simp; ring
  rw [prob_not h1] at h8
  linarith

/-! ### The tail of the law of a degree -/

section Tail

open Finset

open Classical in
/-- The generating function of the number of the events `B e` that happen, if `m` given ones happen
together with probability at most `ϱ^m`. -/
private theorem mean_one_add_pow_card_le {ι : Type*} {n N : ℕ} (Q : Finset ι)
    (B : ι → SimpleGraph (Fin n) → Prop) {ϱ s : ℝ} (hs : 0 ≤ s)
    (hB : ∀ T ⊆ Q, prob n N (fun G => ∀ e ∈ T, B e G) ≤ ϱ ^ #T) :
    (mean n N fun G => (1 + s) ^ #{e ∈ Q | B e G}) ≤ (1 + s * ϱ) ^ #Q := by
  have h1 : ∀ G : SimpleGraph (Fin n), (1 + s) ^ #{e ∈ Q | B e G} =
      ∑ T ∈ Q.powerset, s ^ #T * if ∀ e ∈ T, B e G then (1 : ℝ) else 0 := fun G => by
    rw [← prod_const, prod_filter]
    have : ∀ e ∈ Q, (if B e G then 1 + s else 1) = 1 + if B e G then s else 0 := fun e _ => by
      split_ifs <;> simp
    rw [prod_congr rfl this, prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ∀ e ∈ T, B e G
    · rw [ite_eq_left hT, mul_one, ← prod_const]
      exact prod_congr rfl fun e he => ite_eq_left (hT e he)
    · rw [ite_eq_right hT, mul_zero]
      push Not at hT
      obtain ⟨e, he, hBe⟩ := hT
      exact prod_eq_zero he (ite_eq_right hBe)
  simp only [h1]
  rw [mean_sum, ← prod_const, prod_one_add]
  refine sum_le_sum fun T hT => ?_
  rw [mean_const_mul, prod_const, mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hB T (mem_powerset.1 hT)))
    (pow_nonneg hs _)
  rw [prob_eq_mean]
  congr!

/-- The probability that `Γ_{n,N}` contains none of the pairs of `T`. -/
private theorem prob_disjoint_le {n N : ℕ} (h : N ≤ n.choose 2) {T : Finset (Sym2 (Fin n))}
    (hT : T ⊆ pairs n) : prob n N (fun G => ∀ e ∈ T, e ∉ G.edgeSet) ≤
      (((n.choose 2 - N : ℕ) : ℝ) / n.choose 2) ^ #T := by
  have h1 := prob_edges (N := N) (empty_subset _) hT (disjoint_empty_left _) (Nat.zero_le _)
  simp only [card_empty, Nat.sub_zero] at h1
  have h2 : prob n N (fun G => ∀ e ∈ T, e ∉ G.edgeSet) =
      ((n.choose 2 - #T).choose N : ℝ) / (n.choose 2).choose N := by
    rw [← h1]
    refine prob_congr fun G _ => ⟨fun h => ⟨by simp, Set.disjoint_left.2 fun e he => h e he⟩,
      fun h e he => Set.disjoint_left.1 h.2 he⟩
  rw [h2]
  rcases Nat.lt_or_ge (n.choose 2 - N) #T with h3 | h3
  · rcases Nat.eq_zero_or_pos N with rfl | hN0
    · have := card_le_card hT
      rw [card_pairs] at this
      omega
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · rw [← Nat.choose_symm h, ← Nat.choose_symm (by omega : N ≤ n.choose 2 - #T),
      Nat.sub_right_comm]
    exact choose_sub_div_choose_le (Nat.sub_le _ _) h3

/-- The generating function of the degree of a point is at most that of the Poisson law with the
same mean value `2N / n`. -/
theorem mean_pow_deg_le {n N : ℕ} (h : N ≤ n.choose 2) (v : Fin n) {t : ℝ} (ht : 0 < t) :
    (mean n N fun G => t ^ deg G v) ≤ Real.exp ((t - 1) * (2 * N / n)) := by
  classical
  have hn : 0 < n := Fin.pos v
  set M : ℝ := (n.choose 2 : ℝ) with hM
  have hNM : (N : ℝ) ≤ M := Nat.cast_le.2 h
  have hρ0 : 0 ≤ (N : ℝ) / M := by positivity
  have hρ1 : (N : ℝ) / M ≤ 1 := div_le_one_of_le₀ hNM (Nat.cast_nonneg _)
  -- the generating function of the binomial law
  have h1 : (mean n N fun G => t ^ deg G v) ≤ (1 + (t - 1) * (N / M)) ^ (n - 1) := by
    simp only [deg_eq_card]
    rcases le_total 1 t with h1 | h1
    · have := mean_one_add_pow_card_le (n := n) (N := N) (touching {v})
        (fun e G => e ∈ G.edgeSet) (ϱ := N / M) (sub_nonneg.2 h1) fun T hT =>
          prob_subset_le (hT.trans (touching_subset_pairs {v})) h
      rw [card_touching_singleton] at this
      refine (mean_mono fun G _ => le_of_eq ?_).trans this
      rw [add_sub_cancel]
      congr!
    · have h2 := mean_one_add_pow_card_le (n := n) (N := N) (touching {v})
        (fun e G => e ∉ G.edgeSet) (ϱ := ((n.choose 2 - N : ℕ) : ℝ) / M) (s := 1 / t - 1)
        (sub_nonneg.2 ((one_le_div ht).2 h1)) fun T hT =>
          prob_disjoint_le h (hT.trans (touching_subset_pairs {v}))
      rw [card_touching_singleton] at h2
      have h3 : ∀ G : SimpleGraph (Fin n), t ^ #{e ∈ touching {v} | e ∈ G.edgeSet} =
          t ^ (n - 1) * (1 + (1 / t - 1)) ^ #{e ∈ touching {v} | e ∉ G.edgeSet} := fun G => by
        have h4 := card_filter_add_card_filter_not (s := touching {v}) fun e => e ∈ G.edgeSet
        rw [card_touching_singleton] at h4
        rw [← h4, pow_add, mul_assoc, ← mul_pow]
        have : t * (1 + (1 / t - 1)) = 1 := by field_simp; ring
        rw [this, one_pow, mul_one]
      have h5 : (mean n N fun G => (1 + (1 / t - 1)) ^ #{e ∈ touching {v} | e ∉ G.edgeSet}) ≤
          (1 + (1 / t - 1) * (((n.choose 2 - N : ℕ) : ℝ) / M)) ^ (n - 1) :=
        (le_of_eq (mean_congr fun G _ => by congr!)).trans h2
      refine (mean_mono fun G _ => le_of_eq (h3 G)).trans ?_
      rw [mean_const_mul]
      refine (mul_le_mul_of_nonneg_left h5 (pow_nonneg ht.le _)).trans (le_of_eq ?_)
      rw [← mul_pow]
      rcases Nat.eq_zero_or_pos (n.choose 2) with h0 | h0
      · have hn1 : n - 1 = 0 := by
          have := Nat.choose_eq_zero_iff.1 h0
          omega
        rw [hn1, pow_zero, pow_zero]
      · have hM0 : 0 < M := Nat.cast_pos.2 h0
        congr 1
        rw [Nat.cast_sub h, ← hM]
        field_simp
        ring
  have h2 : (0 : ℝ) ≤ 1 + (t - 1) * (N / M) := by nlinarith
  have h3 : 1 + (t - 1) * (N / M) ≤ Real.exp ((t - 1) * (N / M)) := by
    have := Real.add_one_le_exp ((t - 1) * (N / M))
    linarith
  refine h1.trans ((pow_le_pow_left₀ h2 h3 _).trans (le_of_eq ?_))
  rw [← Real.exp_natCast_mul]
  congr 1
  have h4 : ((n - 1 : ℕ) : ℝ) * (N / M) = 2 * N / n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases Nat.eq_or_lt_of_le hn with h0 | h0
    · have hn1 : n = 1 := h0.symm
      have hN : N = 0 := by rw [hn1] at h; simpa using h
      simp [hN]
    · have h5 : (1 : ℝ) < n := by exact_mod_cast h0
      have h6 : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [hM, Nat.cast_choose_two, Nat.cast_sub hn, Nat.cast_one]
      field_simp
  rw [← h4]; ring

end Tail

/-- `ε²/3 ≤ (1 + ε) log (1 + ε) - ε` for `0 ≤ ε ≤ 1`. -/
private theorem upper_exponent {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ε ^ 2 / 3 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
  have h1 := mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hε)
    (by linarith : 0 ≤ 1 + ε)
  have h2 : (1 + ε) * (2 * ε / (ε + 2)) - ε = ε ^ 2 / (ε + 2) := by field_simp; ring
  have h3 : ε ^ 2 / 3 ≤ ε ^ 2 / (ε + 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  linarith

/-- `ε²/2 ≤ (1 - ε) log (1 - ε) + ε` for `0 ≤ ε < 1`. -/
private theorem lower_exponent {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) :
    ε ^ 2 / 2 ≤ (1 - ε) * Real.log (1 - ε) + ε := by
  have h0 : 0 < 1 - ε := by linarith
  have h1 : 0 ≤ Real.log (1 - ε)⁻¹ := Real.log_nonneg ((one_le_inv₀ h0).2 (by linarith))
  have h2 := Real.self_le_sinh_iff.2 h1
  rw [Real.sinh_log (inv_pos.2 h0), Real.log_inv, inv_inv] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 h0.le
  have h4 : (1 - ε) * (((1 - ε)⁻¹ - (1 - ε)) / 2) = ε - ε ^ 2 / 2 := by field_simp; ring
  linarith

/-- **Section 10** (`thm:10:tail:rate`). The probability that the degree of a point is outside the
interval between `(2N/n)(1 - ε)` and `(2N/n)(1 + ε)` is at most `2 e^{-2ε²N/3n}`, for `0 < ε ≤ 1`.
With `N = ω n log n` this is `2 n^{-2ε²ω/3}`; the paper has `O(n^{-ε²ω})`, which is false.

Departure from the paper: the paper replaces the probabilities of the degrees by those of the
Poisson law with the mean value `2N/n`, and sums them outside the interval. This is not an
approximation of the tail for `N` of order `n^{3/2}` or more. Here the generating function of the
degree is compared with the one of the same Poisson law, which bounds the tail of the degree by the
bound for the tail of the Poisson law, for every `N`. -/
theorem prob_deg_outside_le {n N : ℕ} (hn : 0 < n) (h : N ≤ n.choose 2) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1) (v : Fin n) :
    prob n N (fun G =>
      ¬ (2 * N / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N / n * (1 + ε))) ≤
        2 * Real.exp (-(2 * ε ^ 2 * N / (3 * n))) := by
  set μ : ℝ := 2 * N / n with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hexp : -(2 * ε ^ 2 * N / (3 * n)) = -(μ * (ε ^ 2 / 3)) := by rw [hμ]; ring
  -- the bound for a power `t ^ D` of a number `t > 0`
  have key : ∀ t : ℝ, 0 < t → ∀ b : ℝ,
      prob n N (fun G => b * Real.log t ≤ deg G v * Real.log t) ≤
        Real.exp ((t - 1) * μ - b * Real.log t) := fun t ht b => by
    have h1 := prob_le_mean_div (n := n) (N := N) (X := fun G => t ^ deg G v)
      (fun G _ => (pow_pos ht _).le) (Real.exp_pos (b * Real.log t))
    rw [Real.exp_sub]
    refine le_trans (prob_mono fun G _ hG => ?_) (h1.trans
      (div_le_div_of_nonneg_right (mean_pow_deg_le h v ht) (Real.exp_nonneg _)))
    rw [← Real.exp_log (pow_pos ht (deg G v)), Real.log_pow]
    exact Real.exp_le_exp.2 hG
  have hup : prob n N (fun G => μ * (1 + ε) < deg G v) ≤ Real.exp (-(μ * (ε ^ 2 / 3))) := by
    refine (prob_mono fun G _ hG => mul_le_mul_of_nonneg_right hG.le
      (Real.log_nonneg (by linarith : 1 ≤ 1 + ε))).trans
      ((key (1 + ε) (by linarith) (μ * (1 + ε))).trans (Real.exp_le_exp.2 ?_))
    have := mul_le_mul_of_nonneg_left (upper_exponent hε.le hε') hμ0
    linarith
  have hlow : prob n N (fun G => (deg G v : ℝ) < μ * (1 - ε)) ≤
      Real.exp (-(μ * (ε ^ 2 / 3))) := by
    rcases hε'.eq_or_lt with rfl | hε1
    · refine (prob_mono (B := fun _ => False) fun G _ hG => ?_).trans
        (prob_false.trans_le (Real.exp_nonneg _))
      rw [sub_self, mul_zero] at hG
      exact absurd hG (Nat.cast_nonneg _).not_gt
    · have h0 : 0 < 1 - ε := by linarith
      refine (prob_mono fun G _ hG => mul_le_mul_of_nonpos_right hG.le
        (Real.log_nonpos h0.le (by linarith))).trans
        ((key (1 - ε) h0 (μ * (1 - ε))).trans (Real.exp_le_exp.2 ?_))
      have h1 := mul_le_mul_of_nonneg_left (lower_exponent hε.le hε1) hμ0
      have h2 : 0 ≤ μ * ε ^ 2 := by positivity
      linarith
  rw [hexp, two_mul]
  refine (prob_mono fun G _ hG => ?_).trans ((prob_or_le _ _).trans (add_le_add hlow hup))
  rw [not_and_or, not_le, not_le] at hG
  exact hG

/-- **Section 10** (`thm:10:tail`). If `N(n) / (n log n)` tends to infinity, the probability that
the degree of a point is outside the interval between `(2N(n)/n)(1 - ε)` and `(2N(n)/n)(1 + ε)` is
`o(1/n)`, for any `ε > 0`. -/
theorem prob_deg_outside (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ v : Fin n, prob n (N n) (fun G =>
      ¬ (2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε))) ≤
        η / n := by
  set δ : ℝ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  filter_upwards [hN, h.eventually_ge_atTop (3 / δ ^ 2), eventually_ge_atTop 3,
    (tendsto_const_div_atTop_nhds_zero_nat 2).eventually_le_const hη] with n h1 h2 h3 h4 v
  have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hn : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hμ : 0 ≤ 2 * (N n : ℝ) / n := by positivity
  have hlow : 2 * (N n : ℝ) / n * (1 - ε) ≤ 2 * N n / n * (1 - δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ
  have hup : 2 * (N n : ℝ) / n * (1 + δ) ≤ 2 * N n / n * (1 + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ
  refine (prob_mono fun G _ hG hG' => hG ⟨hlow.trans hG'.1, hG'.2.trans hup⟩).trans
    ((prob_deg_outside_le (by omega) h1 hδ0 hδ1 v).trans ?_)
  have h5 : 2 * Real.log n ≤ 2 * δ ^ 2 * N n / (3 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h6 : Real.exp (-(2 * δ ^ 2 * N n / (3 * n))) ≤ 1 / (n : ℝ) ^ 2 := by
    refine (Real.exp_le_exp.2 (neg_le_neg h5)).trans (le_of_eq ?_)
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn, one_div, sq]
  calc 2 * Real.exp (-(2 * δ ^ 2 * N n / (3 * n))) ≤ 2 * (1 / (n : ℝ) ^ 2) := by gcongr
    _ = 2 / n / n := by field_simp
    _ ≤ η / n := by gcongr

/-- **Theorem 10** (`thm:10:all`), a step of its proof. The probability that the degrees of all `n`
points are between `(2N(n)/n)(1 - ε)` and `(2N(n)/n)(1 + ε)` tends to `1`. -/
theorem tendsto_prob_deg_all (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => ∀ v : Fin n,
      2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε)) atTop
      (𝓝 1) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one _).trans_lt ha⟩
  have hη : 0 < (1 - a) / 2 := by linarith
  filter_upwards [hN, prob_deg_outside hN h hε hη, eventually_gt_atTop 0] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have h4 := prob_not h1 (fun G => ∀ v : Fin n,
    2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε))
  have h5 := prob_exists_le (n := n) (N := N n) Finset.univ fun (v : Fin n) G =>
    ¬ (2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε))
  have h6 := Finset.sum_le_sum fun (v : Fin n) (_ : v ∈ Finset.univ) => h2 v
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne'] at h6
  have h7 := prob_mono (n := n) (N := N n) (A := fun G => ¬ ∀ v : Fin n,
    2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε))
    (B := fun G => ∃ v ∈ Finset.univ, ¬ (2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧
      (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε))) fun G _ hG => by
        push Not at hG
        obtain ⟨v, hv⟩ := hG
        exact ⟨v, Finset.mem_univ _, fun h => absurd h.2 (hv h.1).not_ge⟩
  linarith

/-- **Theorem 10** (`thm:10`), (10.2). If `N(n) / (n log n)` tends to infinity, then for any `ε > 0`
the least degree of the points of `Γ_{n,N(n)}` is positive, and its quotient with the greatest one
differs from `1` by less than `ε`, with probability tending to `1`. -/
theorem theorem10 (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => 0 < minDeg G ∧
      |(maxDeg G : ℝ) / minDeg G - 1| < ε) atTop (𝓝 1) := by
  -- `(1 + δ) / (1 - δ) < 1 + ε`
  set δ : ℝ := ε / (3 + ε) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ * (3 + ε) = ε := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_prob_deg_all hN h hδ0)
    tendsto_const_nhds ?_ (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [h.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N n := by
    rcases Nat.eq_zero_or_pos (N n) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div] at h1; exact absurd h1 (lt_irrefl _)
    · exact_mod_cast h0
  have hμ : 0 < 2 * (N n : ℝ) / n := by positivity
  refine prob_mono fun G _ hG => ?_
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu⟩ := exists_eq_ciInf_of_finite (f := fun v => deg G v)
  obtain ⟨w, hw⟩ := exists_eq_ciSup_of_finite (f := fun v => deg G v)
  have hmin : (minDeg G : ℝ) = deg G u := by rw [minDeg, ← hu]
  have hmax : (maxDeg G : ℝ) = deg G w := by rw [maxDeg, ← hw]
  have hle : (deg G u : ℝ) ≤ deg G w := by
    have : deg G u ≤ ⨆ v, deg G v := le_ciSup (Set.finite_range fun v => deg G v).bddAbove u
    rw [← hw] at this
    exact_mod_cast this
  have h2 : 0 < (deg G u : ℝ) := lt_of_lt_of_le (mul_pos hμ (by linarith)) (hG u).1
  refine ⟨by rw [← hmin] at h2; exact_mod_cast h2, ?_⟩
  rw [hmin, hmax, abs_of_nonneg (sub_nonneg.2 ((one_le_div h2).2 hle)), sub_lt_iff_lt_add,
    div_lt_iff₀ h2]
  calc (deg G w : ℝ) ≤ 2 * N n / n * (1 + δ) := (hG w).2
    _ < 2 * N n / n * ((ε + 1) * (1 - δ)) := by
        refine mul_lt_mul_of_pos_left ?_ hμ
        linarith
    _ = (ε + 1) * (2 * N n / n * (1 - δ)) := by ring
    _ ≤ (ε + 1) * deg G u := by gcongr; exact (hG u).1

end Erdos1960
