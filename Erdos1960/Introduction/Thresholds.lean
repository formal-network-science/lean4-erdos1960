module

public import Erdos1960.Model.Prob
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Threshold functions

The definitions of the introduction: threshold functions, regular threshold functions with their
distribution function, sharp thresholds, and the relations between them. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

/-- `(A₁(n), A₂(n))` is a pair of sharp threshold functions of the property `P`: both tend
monotonically to `+∞`, `A₂(n) / A₁(n)` tends to `0`, and (3) holds. -/
structure IsSharpThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A₁ A₂ : ℕ → ℝ) : Prop where
  /-- `A₁(n)` is monotone. -/
  monotone₁ : Monotone A₁
  /-- `A₂(n)` is monotone. -/
  monotone₂ : Monotone A₂
  /-- `A₁(n)` tends to `+∞`. -/
  tendsto₁ : Tendsto A₁ atTop atTop
  /-- `A₂(n)` tends to `+∞`. -/
  tendsto₂ : Tendsto A₂ atTop atTop
  /-- `A₂(n)` is of smaller order than `A₁(n)`. -/
  ratio : Tendsto (fun n => A₂ n / A₁ n) atTop (𝓝 0)
  /-- Far below `A₁(n)`, on the scale `A₂(n)`, the probability tends to `0`. -/
  zero : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop atBot →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 0)
  /-- Far above `A₁(n)`, on the scale `A₂(n)`, the probability tends to `1`. -/
  one : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop atTop →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 1)

/-- (2): `A(n)` is a regular threshold function of `P`, with the threshold distribution function
`F`, a probability distribution function on the positive numbers. -/
structure IsRegularThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A : ℕ → ℝ) (F : ℝ → ℝ) : Prop
    extends IsThreshold P A where
  /-- `F(x)` is not negative. -/
  nonneg : ∀ x, 0 < x → 0 ≤ F x
  /-- `F` is monotone. -/
  monotoneOn : MonotoneOn F (Set.Ioi 0)
  /-- `F(x)` tends to `1` when `x` tends to infinity. -/
  tendsto_one : Tendsto F atTop (𝓝 1)
  /-- The threshold distribution function gives the limit of the probability. -/
  limit : ∀ x, 0 < x → ContinuousAt F x → ∀ N : ℕ → ℕ, Admissible N →
    Tendsto (fun n => N n / A n) atTop (𝓝 x) → Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 (F x))

/-- (5): the pair `(A₁(n), A₂(n))` is a regular sharp threshold of `P`, with the sharp-threshold
distribution function `F`. -/
structure IsRegularSharpThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A₁ A₂ : ℕ → ℝ)
    (F : ℝ → ℝ) : Prop extends IsSharpThreshold P A₁ A₂ where
  /-- `F` is monotone. -/
  monotone : Monotone F
  /-- `F(y)` tends to `0` when `y` tends to `-∞`. -/
  tendsto_zero : Tendsto F atBot (𝓝 0)
  /-- `F(y)` tends to `1` when `y` tends to `+∞`. -/
  tendsto_one : Tendsto F atTop (𝓝 1)
  /-- The sharp-threshold distribution function gives the limit of the probability. -/
  limit : ∀ y, ContinuousAt F y → ∀ N : ℕ → ℕ, Admissible N →
    Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop (𝓝 y) →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 (F y))

variable {P : ∀ n, SimpleGraph (Fin n) → Prop} {A₁ A₂ : ℕ → ℝ}

/-- `A₁(n) / A₂(n)` tends to `+∞`. -/
theorem IsSharpThreshold.tendsto_div (h : IsSharpThreshold P A₁ A₂) :
    Tendsto (fun n => A₁ n / A₂ n) atTop atTop := by
  have h0 : Tendsto (fun n => A₂ n / A₁ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.ratio, by
      filter_upwards [h.tendsto₁.eventually_gt_atTop 0, h.tendsto₂.eventually_gt_atTop 0]
        with n h1 h2 using div_pos h2 h1⟩
  exact h0.inv_tendsto_nhdsGT_zero.congr fun n => by simp

/-- **(4)** (`eq:4`), first half: below a sharp threshold, by a factor less than `1`, the
probability tends to `0`. -/
theorem equation4_zero (h : IsSharpThreshold P A₁ A₂) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : limsup (fun n => ((N n / A₁ n : ℝ) : EReal)) atTop < 1) :
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hq1⟩ := EReal.lt_iff_exists_real_btwn.1 hlim
  have hq1 : q < 1 := by exact_mod_cast hq1
  refine h.zero N hN (tendsto_atBot_mono' _ ?_
    (h.tendsto_div.const_mul_atTop_of_neg (sub_neg.2 hq1)))
  filter_upwards [eventually_lt_of_limsup_lt hq, h.tendsto₁.eventually_gt_atTop 0,
    h.tendsto₂.eventually_gt_atTop 0] with n hn h1 h2
  have hn : (N n : ℝ) / A₁ n < q := by exact_mod_cast hn
  rw [div_lt_iff₀ h1] at hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h2.le

/-- **(4)** (`eq:4`), second half: above a sharp threshold, by a factor greater than `1`, the
probability tends to `1`. -/
theorem equation4_one (h : IsSharpThreshold P A₁ A₂) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : 1 < liminf (fun n => ((N n / A₁ n : ℝ) : EReal)) atTop) :
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 1) := by
  obtain ⟨q, hq1, hq⟩ := EReal.lt_iff_exists_real_btwn.1 hlim
  have hq1 : 1 < q := by exact_mod_cast hq1
  refine h.one N hN (tendsto_atTop_mono' _ ?_ (h.tendsto_div.const_mul_atTop (sub_pos.2 hq1)))
  filter_upwards [eventually_lt_of_lt_liminf hq, h.tendsto₁.eventually_gt_atTop 0,
    h.tendsto₂.eventually_gt_atTop 0] with n hn h1 h2
  have hn : q < (N n : ℝ) / A₁ n := by exact_mod_cast hn
  rw [lt_div_iff₀ h1] at hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h2.le

/-- **Introduction** (`eq:4:ordinary`). The first function of a pair of sharp threshold functions is
an ordinary threshold function. -/
theorem isThreshold_of_isSharpThreshold (h : IsSharpThreshold P A₁ A₂) : IsThreshold P A₁ where
  zero N hN hlim := equation4_zero h hN
    (((continuous_coe_real_ereal.tendsto 0).comp hlim).limsup_eq.trans_lt
      (by exact_mod_cast zero_lt_one))
  one N hN hlim := equation4_one h hN
    ((EReal.coe_lt_top 1).trans_eq (EReal.tendsto_coe_atTop.comp hlim).liminf_eq.symm)
  monotone := h.monotone₁
  tendsto_atTop := h.tendsto₁

/-- **Introduction** (`eq:4:convergence`). The convergence to the degenerate distribution function
takes place for every `x ≠ 1`. -/
theorem tendsto_of_isSharpThreshold (h : IsSharpThreshold P A₁ A₂) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≠ 1) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / A₁ n) atTop (𝓝 x)) :
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 (if x ≤ 1 then 0 else 1)) := by
  have hE := (continuous_coe_real_ereal.tendsto x).comp hlim
  rcases lt_or_gt_of_ne hx1 with h1 | h1
  · rw [ite_eq_left h1.le]
    exact equation4_zero h hN (hE.limsup_eq.trans_lt (by exact_mod_cast h1))
  · rw [ite_eq_right h1.not_ge]
    exact equation4_one h hN (lt_of_lt_of_eq (by exact_mod_cast h1) hE.liminf_eq.symm)

/-- **Introduction** (`eq:4:degenerate`). The threshold distribution function of the first function
of a pair of sharp threshold functions is the degenerate one, `0` for `x ≤ 1` and `1` for `x > 1`,
and the convergence takes place for every `x ≠ 1`. -/
theorem isRegularThreshold_of_isSharpThreshold (h : IsSharpThreshold P A₁ A₂) :
    IsRegularThreshold P A₁ (fun x => if x ≤ 1 then 0 else 1) where
  toIsThreshold := isThreshold_of_isSharpThreshold h
  nonneg x _ := by split_ifs <;> norm_num
  monotoneOn x _ y _ hxy := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le_one
    · exact absurd (hxy.trans h2) h1
    · exact le_rfl
  tendsto_one := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 1] with x hx using (ite_eq_right hx.not_ge).symm)
  limit x hx hc N hN hlim := by
    refine tendsto_of_isSharpThreshold h hx (fun h1 => ?_) hN hlim
    subst h1
    -- at `1` the limits from the two sides differ
    have h2 : Tendsto (fun x : ℝ => if x ≤ 1 then (0 : ℝ) else 1) (𝓝[>] 1) (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
          using (ite_eq_right (not_le.2 hx)).symm)
    have := tendsto_nhds_unique h2 (hc.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num at this

end Erdos1960
