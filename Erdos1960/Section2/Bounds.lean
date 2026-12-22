module

public import Erdos1960.Section2.IsolatedBound
public import Erdos1960.Section2.TreeExponent
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Section 2: bounds for the mean numbers of isolated trees of every order

The formulas (2.13) to (2.18) are for trees of a fixed order. The sections on the points that belong
to trees, on the number of components and on the greatest tree add the mean values for all orders
`k` up to `n`: they need bounds that are uniform in `k`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The mean number of isolated trees of order `k`, exactly. -/
theorem mean_treeCount {k : ℕ} (hk : 1 ≤ k) :
    mean n N (fun G => (treeCount k G : ℝ)) =
      n.choose k * (k : ℝ) ^ (k - 2) * isoProb n N k (k - 1) := by
  rw [mean_treeCount_eq_descFactorial hk, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem rpow_five_halves_eq (k : ℕ) : (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ 2 * √k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by exact_mod_cast hk),
      Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- The bound of the mean number of isolated trees of order `k` for every number of edges, with the
quotient of the numbers of pairs of `n` and of `n - k` points. -/
theorem mean_treeCount_le_quotient {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) :
    mean n N (fun G => (treeCount k G : ℝ)) ≤
      Real.exp 6 * ((n.choose 2 + 1) / ((n - k).choose 2 + 1)) * (n / (k : ℝ) ^ (5 / 2 : ℝ)) *
        Real.exp (-((k : ℝ) ^ 3 / (24 * (n : ℝ) ^ 2))) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM' : (((n - k).choose 2 : ℕ) : ℝ) = (n - k) * (n - k - 1) / 2 := by
    rw [Nat.cast_choose_two ℝ, Nat.cast_sub hkn]
  have hQ1 : (1 : ℝ) ≤ (n.choose 2 + 1) / ((n - k).choose 2 + 1) := by
    rw [one_le_div (by positivity)]
    have := Nat.choose_le_choose 2 (Nat.sub_le n k)
    exact_mod_cast Nat.succ_le_succ this
  set Q : ℝ := (n.choose 2 + 1) / ((n - k).choose 2 + 1) with hQ
  rw [rpow_five_halves_eq]
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by linarith)
  rcases le_or_gt k 2 with hk2 | hk2
  · -- the trees of order at most `2`
    have h1 := mul_mean_treeCount_le n N k
    have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    have h2 : (k : ℝ) ^ 3 / (24 * (n : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [pow_le_pow_left₀ (by linarith) hkn' 2, sq_nonneg (k : ℝ)]
    have h3 : √(k : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h4 : (k : ℝ) * √k ≤ Real.exp 5 := by
      have : (4 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
      nlinarith
    have h5 : mean n N (fun G => (treeCount k G : ℝ)) ≤ n / k := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc mean n N (fun G => (treeCount k G : ℝ)) ≤ n / k := h5
      _ = (k * √k) * 1 * (n / ((k : ℝ) ^ 2 * √k)) := by field_simp
      _ ≤ (Real.exp 5 * Q) * (n / ((k : ℝ) ^ 2 * √k)) := by gcongr
      _ = Real.exp 6 * Q * (n / ((k : ℝ) ^ 2 * √k)) * Real.exp (-1) := by
          rw [show (6 : ℝ) = 5 + 1 by norm_num, Real.exp_add, Real.exp_neg]
          field_simp
      _ ≤ _ := by gcongr
  · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk2
    obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
    push_cast at *
    have hd0 : (4 : ℝ) * ((n.choose 2 : ℕ) - ((n - (e + 1)).choose 2 : ℕ) - e) ≥ (e : ℝ) ^ 2 := by
      rw [hM, hM']; nlinarith
    have hle : (n - (e + 1)).choose 2 + e ≤ n.choose 2 := by
      have : (((n - (e + 1)).choose 2 + e : ℕ) : ℝ) ≤ (n.choose 2 : ℕ) := by
        push_cast; nlinarith [sq_nonneg (e : ℝ)]
      exact_mod_cast this
    obtain ⟨d, hd⟩ : ∃ d, d = n.choose 2 - (n - (e + 1)).choose 2 - e := ⟨_, rfl⟩
    have hd' : (d : ℝ) = (n.choose 2 : ℕ) - ((n - (e + 1)).choose 2 : ℕ) - e := by
      rw [hd, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [← hd'] at hd0
    have hd1 : (0 : ℝ) < d := by nlinarith
    have hd2 : 0 < d := by exact_mod_cast hd1
    have h1 := isoProb_le_of_forall_le (N := N) (v := e + 1) (e := e) hle
      (H := ((e : ℝ) / d) ^ e * Real.exp (-e)) fun p h0 h1 => by
        rw [← hd]; exact pow_mul_one_sub_pow_le h0 h1 e hd2
    rw [← hQ] at h1
    have h2 := prod_sub_le (n := n) (m := e) hkn
    have h3 : ((n.choose (e + 1) : ℕ) : ℝ) * ((e + 1).factorial : ℕ) =
        n * ∏ i ∈ range e, ((n : ℝ) - (i + 1)) := by
      have := Nat.descFactorial_eq_factorial_mul_choose n (e + 1)
      rw [Nat.descFactorial_eq_prod_range] at this
      have h4 : ((∏ i ∈ range (e + 1), (n - i) : ℕ) : ℝ) = ∏ i ∈ range (e + 1), ((n : ℝ) - i) := by
        rw [Nat.cast_prod]
        refine prod_congr rfl fun i hi => ?_
        rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
      rw [this, prod_range_succ'] at h4
      push_cast at h4 ⊢
      linarith
    have h4 : √((e : ℝ) + 1) * (((e : ℝ) + 1) / Real.exp 1) ^ (e + 1) ≤
        ((e + 1).factorial : ℕ) := by
      refine le_trans ?_ (Stirling.le_factorial_stirling (e + 1))
      push_cast
      gcongr
      nlinarith [Real.two_le_pi]
    -- the main factor of the bound
    have h5 : ((e : ℝ) / d) ^ e * (n - (e + 1) / 2 : ℝ) ^ e ≤ Real.exp 4 := by
      have ha0 : (0 : ℝ) ≤ n - (e + 1) / 2 := by linarith
      rw [← mul_pow]
      have h6 : (e : ℝ) / d * (n - (e + 1) / 2 : ℝ) ≤ Real.exp (e / d) := by
        have h7 : (e : ℝ) * (n - (e + 1) / 2 : ℝ) ≤ d + e := by
          rw [hd', hM, hM']; nlinarith
        calc (e : ℝ) / d * (n - (e + 1) / 2 : ℝ) = e * (n - (e + 1) / 2 : ℝ) / d := by ring
          _ ≤ (d + e) / d := by gcongr
          _ = e / d + 1 := by field_simp; ring
          _ ≤ _ := Real.add_one_le_exp _
      refine (pow_le_pow_left₀ (by positivity) h6 e).trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_div_assoc', div_le_iff₀ hd1]
      nlinarith
    have h6 : Real.exp (-(((e : ℝ) + 1) * e * (e - 1) / (24 * (n : ℝ) ^ 2))) ≤
        Real.exp 1 * Real.exp (-(((e : ℝ) + 1) ^ 3 / (24 * (n : ℝ) ^ 2))) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
      have : (1 : ℝ) + -(((e : ℝ) + 1) ^ 3 / (24 * (n : ℝ) ^ 2)) -
          -(((e : ℝ) + 1) * e * (e - 1) / (24 * (n : ℝ) ^ 2)) =
          (24 * (n : ℝ) ^ 2 - ((e : ℝ) + 1) * (3 * e + 1)) / (24 * (n : ℝ) ^ 2) := by
        field_simp; ring
      rw [this]
      apply div_nonneg _ (by positivity)
      nlinarith
    have he2 : 2 ≤ e := by omega
    rw [mean_treeCount (by omega), Nat.add_sub_cancel, show e + 1 - 2 = e - 1 by omega]
    push_cast
    set c : ℝ := ((n.choose (e + 1) : ℕ) : ℝ)
    set F : ℝ := (((e + 1).factorial : ℕ) : ℝ)
    set S : ℝ := ((e : ℝ) + 1) ^ (e - 1) with hS
    set X : ℝ := Real.exp (-(((e : ℝ) + 1) * e * (e - 1) / (24 * (n : ℝ) ^ 2)))
    set Y : ℝ := Real.exp (-(((e : ℝ) + 1) ^ 3 / (24 * (n : ℝ) ^ 2)))
    set a : ℝ := (n - (e + 1) / 2 : ℝ) with ha
    have ha0 : 0 ≤ a := by rw [ha]; linarith
    have hS0 : 0 < S := by positivity
    have hF0 : 0 < F := by positivity
    have hQ0 : 0 < Q := by linarith
    have hs0 : 0 < √((e : ℝ) + 1) := hsk
    have h7 : c ≤ n * (a ^ e * X) / F := by
      rw [le_div_iff₀ hF0, h3]; gcongr
    have h8 : √((e : ℝ) + 1) * (S * ((e : ℝ) + 1) ^ 2 * Real.exp (-(e + 1))) ≤ F := by
      refine le_trans (le_of_eq ?_) h4
      rw [div_pow, ← Real.exp_natCast_mul, hS, ← pow_add, show e - 1 + 2 = e + 1 by omega,
        Real.exp_neg]
      push_cast
      rw [mul_one, div_eq_mul_inv]
    have h9 : S * Real.exp (-e) / F ≤ Real.exp 1 / (((e : ℝ) + 1) ^ 2 * √((e : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hF0 (by positivity)]
      calc S * Real.exp (-e) * (((e : ℝ) + 1) ^ 2 * √((e : ℝ) + 1))
          = Real.exp 1 * (√((e : ℝ) + 1) * (S * ((e : ℝ) + 1) ^ 2 * Real.exp (-(e + 1)))) := by
            rw [show -(e : ℝ) = 1 + -(e + 1) by ring, Real.exp_add]; ring
        _ ≤ _ := by gcongr
    have hi0 := isoProb_nonneg n N (e + 1) e
    calc c * S * isoProb n N (e + 1) e
        ≤ n * (a ^ e * X) / F * S * (Q * (((e : ℝ) / d) ^ e * Real.exp (-e))) := by gcongr
      _ = n * Q * X * (((e : ℝ) / d) ^ e * a ^ e) * (S * Real.exp (-e) / F) := by ring
      _ ≤ n * Q * (Real.exp 1 * Y) * Real.exp 4 *
          (Real.exp 1 / (((e : ℝ) + 1) ^ 2 * √((e : ℝ) + 1))) := by gcongr
      _ = _ := by
          rw [show (6 : ℝ) = 1 + 4 + 1 by norm_num, Real.exp_add, Real.exp_add]; ring

/-- `M(τ_k) = O(n k^{-5/2} e^{-k³ / 48 n²})`, uniformly in all the parameters. -/
theorem mean_treeCount_le_exp : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k →
    mean n N (fun G => (treeCount k G : ℝ)) ≤ C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) *
      Real.exp (-((k : ℝ) ^ 3 / (48 * (n : ℝ) ^ 2))) := by
  refine ⟨Real.exp 6 * 294912, by positivity, fun n N k hk => ?_⟩
  rcases lt_or_ge n k with hkn | hkn
  · rw [mean_treeCount_eq_zero_of_lt hkn]; positivity
  refine (mean_treeCount_le_quotient hk hkn N).trans ?_
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM' : (((n - k).choose 2 : ℕ) : ℝ) = (n - k) * (n - k - 1) / 2 := by
    rw [Nat.cast_choose_two ℝ, Nat.cast_sub hkn]
  set y : ℝ := (k : ℝ) ^ 3 / (48 * (n : ℝ) ^ 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : (k : ℝ) ^ 3 / (24 * (n : ℝ) ^ 2) = y + y := by rw [hy]; field_simp; norm_num
  have key : (n.choose 2 + 1 : ℝ) / ((n - k).choose 2 + 1) * Real.exp (-y) ≤ 294912 := by
    rcases le_or_gt (2 * (k : ℝ)) n with h | h
    · have h1 : (n.choose 2 + 1 : ℝ) / ((n - k).choose 2 + 1) ≤ 8 := by
        rw [div_le_iff₀ (by positivity), hM, hM']
        nlinarith [sq_nonneg ((n : ℝ) - 3)]
      calc _ ≤ (8 : ℝ) * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
        _ ≤ _ := by norm_num
    · have h1 : (n.choose 2 + 1 : ℝ) / ((n - k).choose 2 + 1) ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity), hM]
        have : (1 : ℝ) ≤ n := by linarith
        have h2 : (0 : ℝ) ≤ ((n - k).choose 2 : ℕ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) h2]
      have h2 : (n : ℝ) / 384 ≤ y := by
        rw [hy, div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (n : ℝ) ^ 3 ≤ (2 * k) ^ 3 := pow_le_pow_left₀ hn0.le h.le 3
        nlinarith
      have h3 : (n : ℝ) ^ 2 ≤ 294912 * Real.exp y := by
        have h4 := Real.quadratic_le_exp_of_nonneg hy0
        have h5 : ((n : ℝ) / 384) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
        have h6 : (n : ℝ) ^ 2 = 147456 * ((n : ℝ) / 384) ^ 2 := by ring
        rw [h6]; nlinarith
      calc _ ≤ (n : ℝ) ^ 2 * Real.exp (-y) := by gcongr
        _ ≤ 294912 * Real.exp y * Real.exp (-y) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; simp
  rw [hy2, neg_add, Real.exp_add]
  calc _ = Real.exp 6 * ((n.choose 2 + 1 : ℝ) / ((n - k).choose 2 + 1) * Real.exp (-y)) *
        (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-y) := by ring
    _ ≤ _ := by gcongr

/-- `M(τ_k) = O(n / k^{5/2})`, uniformly in all the parameters. -/
theorem mean_treeCount_le : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k → N ≤ n.choose 2 →
    mean n N (fun G => (treeCount k G : ℝ)) ≤ C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := mean_treeCount_le_exp
  refine ⟨C, hC, fun n N k hk _ => (h n N k hk).trans ?_⟩
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_nonpos]; positivity

/-- When `N / n` stays away from `1/2`, the mean number of isolated trees of order `k` decreases
exponentially with `k`. -/
theorem mean_treeCount_le_pow {a b : ℝ} (hab : b < 1 / 2 ∨ 1 / 2 < a) :
    ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ϱ < 1 ∧ ∀ n N k : ℕ, 1 ≤ k → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n →
        mean n N (fun G => (treeCount k G : ℝ)) ≤ C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * ϱ ^ k := by
  obtain ⟨C, hC, h⟩ := mean_treeCount_le_exp
  have h' : ∀ n N k : ℕ, 1 ≤ k → mean n N (fun G => (treeCount k G : ℝ)) ≤
      C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) := fun n N k hk => (h n N k hk).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)))
  have hiso : ∀ {n N₁ N₂ k : ℕ} {x : ℝ}, 1 ≤ k →
      isoProb n N₁ k (k - 1) ≤ Real.exp x * isoProb n N₂ k (k - 1) →
      mean n N₁ (fun G => (treeCount k G : ℝ)) ≤
        C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp x := by
    intro n N₁ N₂ k x hk hx
    calc _ = n.choose k * (k : ℝ) ^ (k - 2) * isoProb n N₁ k (k - 1) := mean_treeCount hk
      _ ≤ n.choose k * (k : ℝ) ^ (k - 2) * (Real.exp x * isoProb n N₂ k (k - 1)) := by gcongr
      _ = Real.exp x * mean n N₂ (fun G => (treeCount k G : ℝ)) := by
          rw [mean_treeCount hk]; ring
      _ ≤ Real.exp x * (C * (n / (k : ℝ) ^ (5 / 2 : ℝ))) := by gcongr; exact h' n N₂ k hk
      _ = _ := mul_comm _ _
  rcases hab with hb | ha
  · -- the comparison with a number of edges between `b n` and `n / 2`
    obtain ⟨g, hg⟩ : ∃ g, g = (1 / 2 - max b 0) / 2 := ⟨_, rfl⟩
    have hb0 : max b 0 < 1 / 2 := max_lt hb (by norm_num)
    have hg0 : 0 < g := by rw [hg]; linarith
    have hg1 : g ≤ 1 := by rw [hg]; linarith [le_max_right b 0]
    refine ⟨C * Real.exp 4, Real.exp (-(g ^ 2 / 4)), by positivity, Real.exp_pos _,
      Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity), fun n N k hk hNM haN hN => ?_⟩
    rcases lt_or_ge n k with hkn | hkn
    · rw [mean_treeCount_eq_zero_of_lt hkn]; positivity
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [← Real.exp_natCast_mul]
    rcases lt_or_ge (g * k) 4 with hk4 | hk4
    · refine (h' n N k hk).trans ?_
      calc C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) = C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * 1 := by ring
        _ ≤ C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * (Real.exp 4 * Real.exp (k * -(g ^ 2 / 4))) := by
            gcongr
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            nlinarith
        _ = _ := by ring
    have hNb : (N : ℝ) ≤ max b 0 * n := hN.trans (by gcongr; exact le_max_left _ _)
    have hb1 : 1 / 2 - g = max b 0 + g := by rw [hg]; ring
    have hN₂ : N ≤ ⌊(1 / 2 - g) * n⌋₊ := Nat.le_floor (by
      refine hNb.trans ?_; rw [hb1]; gcongr; linarith)
    have hx : 0 ≤ (1 / 2 - g) * n := by
      rw [hb1]; have := le_max_right b 0; positivity
    have h1 := le_exp_mul_of_step (f := fun N => isoProb n N k (k - 1))
      (κ := (1 / 2 - (1 / 2 - g)) / 2 * (k / n)) hN₂ fun N' h1 h2 =>
        isoProb_step_below (b := 1 / 2 - g) (by rw [hb1]; linarith [le_max_right b 0])
          (by linarith) hkn (by rw [sub_sub_cancel]; exact hk4)
          (le_trans (by exact_mod_cast h2) (Nat.floor_le hx)) rfl
    refine (hiso hk h1).trans ?_
    rw [mul_right_comm C (Real.exp 4), mul_assoc (C * _) (Real.exp 4), ← Real.exp_add]
    gcongr
    have h3 := Nat.lt_floor_add_one ((1 / 2 - g) * n)
    rw [sub_sub_cancel]
    have h4 : g * n - 1 ≤ (⌊(1 / 2 - g) * n⌋₊ : ℝ) - N := by rw [hb1] at h3 ⊢; linarith
    have h5 : g / 2 * (k / n) * (g * n - 1) ≤
        g / 2 * (k / n) * ((⌊(1 / 2 - g) * n⌋₊ : ℝ) - N) := by gcongr
    have h6 : g / 2 * (k / n) * (g * n - 1) = g ^ 2 * k / 2 - g / 2 * (k / n) := by
      field_simp
    have h7 : g / 2 * (k / n) ≤ 1 / 2 * 1 := by
      gcongr
      exact (div_le_one hn0).2 hkn'
    have h8 : 0 ≤ g ^ 2 * k := by positivity
    linarith
  · -- the comparison with a number of edges between `n / 2` and `a n`
    obtain ⟨g, hg⟩ : ∃ g, g = (a - 1 / 2) / 2 := ⟨_, rfl⟩
    have hg0 : 0 < g := by rw [hg]; linarith
    have ha0 : 0 < 1 / 2 + g := by linarith
    have hb0 : 0 < max a b := lt_of_lt_of_le (by linarith) (le_max_left a b)
    obtain ⟨c, hc⟩ : ∃ c, c = min ((g / (2 * (1 / 2 + g))) ^ 2 / 48) (g ^ 2 / max a b) := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; exact lt_min (by positivity) (by positivity)
    refine ⟨C * Real.exp (g / max a b), Real.exp (-c), by positivity, Real.exp_pos _,
      Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity), fun n N k hk hNM haN hN => ?_⟩
    rcases lt_or_ge n k with hkn | hkn
    · rw [mean_treeCount_eq_zero_of_lt hkn]; positivity
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [← Real.exp_natCast_mul, mul_right_comm C (Real.exp (g / _)),
      mul_assoc (C * _) (Real.exp (g / _)), ← Real.exp_add]
    have hgb : 0 ≤ g / max a b := by positivity
    rcases lt_or_ge (g * n) (2 * (1 / 2 + g) * k) with hk4 | hk4
    · refine (h n N k hk).trans ?_
      gcongr
      have h1 : g / (2 * (1 / 2 + g)) * n ≤ k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have h2 : (g / (2 * (1 / 2 + g))) ^ 2 / 48 * k ≤ (k : ℝ) ^ 3 / (48 * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (by positivity) h1 2
        calc _ = (g / (2 * (1 / 2 + g)) * n) ^ 2 * k := by ring
          _ ≤ (k : ℝ) ^ 2 * k := by gcongr
          _ = _ := by ring
      have h3 : c * k ≤ (g / (2 * (1 / 2 + g))) ^ 2 / 48 * k := by
        gcongr; rw [hc]; exact min_le_left _ _
      linarith
    · have hNb : (N : ℝ) ≤ max a b * n := hN.trans (by gcongr; exact le_max_right _ _)
      have ha1 : a = 1 / 2 + g + g := by rw [hg]; ring
      have hN₂ : ⌈(1 / 2 + g) * n⌉₊ ≤ N := Nat.ceil_le.2 (by
        refine le_trans ?_ haN; rw [ha1]; gcongr; linarith)
      have h1 := le_exp_mul_of_step' (f := fun N => isoProb n N k (k - 1))
        (κ := (1 / 2 + g - 1 / 2) / max a b * (k / n)) hN₂ fun N' h1 h2 =>
          isoProb_step_above (a := 1 / 2 + g) (b := max a b) (by linarith) hk
            (by rw [add_sub_cancel_left]; exact hk4)
            ((Nat.ceil_le.1 h1).trans (by push_cast; linarith))
            (le_trans (by exact_mod_cast h2) hNb) (by omega) rfl
      refine (hiso hk h1).trans ?_
      gcongr
      have h3 := Nat.ceil_lt_add_one (a := (1 / 2 + g) * n) (by positivity)
      rw [add_sub_cancel_left]
      have h4 : g * n - 1 ≤ (N : ℝ) - ⌈(1 / 2 + g) * n⌉₊ := by rw [ha1] at haN; linarith
      have h5 : g / max a b * (k / n) * (g * n - 1) ≤
          g / max a b * (k / n) * ((N : ℝ) - ⌈(1 / 2 + g) * n⌉₊) := by gcongr
      have h6 : g / max a b * (k / n) * (g * n - 1) =
          g ^ 2 / max a b * k - g / max a b * (k / n) := by
        field_simp
      have h7 : g / max a b * (k / n) ≤ g / max a b * 1 := by
        gcongr
        exact (div_le_one hn0).2 hkn'
      have h3 : c * k ≤ g ^ 2 / max a b * k := by
        gcongr; rw [hc]; exact min_le_right _ _
      linarith

/-- For `N ≤ n/2 + O(n^{2/3})` the mean number of isolated trees of order `k` decreases like
`e^{-ck³/n²}` when `k` is of larger order than `n^{2/3}`. -/
theorem mean_treeCount_le_critical (a : ℝ) : ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ∀ n N k : ℕ, 1 ≤ k →
    N ≤ n.choose 2 → (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) →
      mean n N (fun G => (treeCount k G : ℝ)) ≤
        C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := mean_treeCount_le_exp
  refine ⟨C, 1 / 48, hC, by norm_num, fun n N k hk _ _ => (h n N k hk).trans (le_of_eq ?_)⟩
  congr 3
  rw [mul_comm (48 : ℝ), ← div_div, div_mul_eq_mul_div, one_mul, div_right_comm]

/-- A family of numbers with finitely many indices is bounded. -/
theorem exists_forall_lt_le (f : ℕ → ℕ → ℕ → ℕ → ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a < m, ∀ b < m, ∀ c < m, ∀ d < m, f a b c d ≤ C := by
  refine ⟨∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m, ∑ d ∈ range m, |f a b c d| + 1, ?_, ?_⟩
  · positivity
  intro a ha b hb c hc d hd
  have h1 := single_le_sum (f := fun a => ∑ b ∈ range m, ∑ c ∈ range m, ∑ d ∈ range m,
    |f a b c d|) (fun _ _ => by positivity) (mem_range.2 ha)
  have h2 := single_le_sum (f := fun b => ∑ c ∈ range m, ∑ d ∈ range m,
    |f a b c d|) (fun _ _ => by positivity) (mem_range.2 hb)
  have h3 := single_le_sum (f := fun c => ∑ d ∈ range m,
    |f a b c d|) (fun _ _ => by positivity) (mem_range.2 hc)
  have h4 := single_le_sum (f := fun d => |f a b c d|) (fun _ _ => by positivity)
    (mem_range.2 hd)
  have h5 := le_abs_self (f a b c d)
  linarith

/-- `M(τ_k) = M_{n,N} (1 + O(k²/n + (k² - k)/N))`, uniformly in `k`, when `N = O(n)`. The number of
isolated points, `k = 1`, needs no condition on `N`. -/
theorem abs_mean_treeCount_sub_le_sharp (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k → 0 < n →
    N ≤ n.choose 2 → (N : ℝ) ≤ b * n → (k : ℝ) ^ 2 ≤ n → (k = 1 ∨ (k : ℝ) ^ 2 ≤ N) →
      |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
        C * ((k : ℝ) ^ 2 / n + ((k : ℝ) ^ 2 - k) / N) * treeMean k n N := by
  -- the numbers of points below a constant
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌈32 * |b|⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀, h₀⟩ := exists_forall_lt_le (fun n N k _ =>
    |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| /
      (((k : ℝ) ^ 2 / n + ((k : ℝ) ^ 2 - k) / N) * treeMean k n N)) (n₀ ^ 2 + n₀)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 9 + 22 * |b| + 128 * |b| ^ 2 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  refine ⟨C₀ + C₁ * Real.exp (2 * C₁), by positivity, fun n N k hk hn0 hNM hN hkn hkN => ?_⟩
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hkk : 0 ≤ (k : ℝ) ^ 2 - k := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hkn1 : k ≤ n := by
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have ht0 : 0 < treeMean k n N := treeMean_pos_of_edges hk hn0 (hkN.imp id fun h => by
    have : (0 : ℝ) < N := by nlinarith
    exact_mod_cast this)
  have hE0 : 0 < (k : ℝ) ^ 2 / n + ((k : ℝ) ^ 2 - k) / N := by positivity
  rcases lt_or_ge n n₀ with hn | hn
  · have hnn := Nat.pow_le_pow_left hn.le 2
    have h1 := h₀ n (by omega) N (by have := hNM.trans (Nat.choose_le_pow n 2); omega)
      k (by omega) 0 (by omega)
    rw [div_le_iff₀ (by positivity)] at h1
    refine h1.trans ?_
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (abs_mean_treeCount_sub_le_large hC₁ hk (by omega) ?_ hN hkn hkN).trans ?_
    · have h1 := Nat.le_ceil (32 * |b|)
      have h2 : ((⌈32 * |b|⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn₀ ▸ hn
      push_cast at h2; linarith
    · gcongr
      linarith

/-- `M(τ_k) = M_{n,N} (1 + O(k²/n + k²/N))`, uniformly in `k`, when `N = O(n)`. -/
theorem abs_mean_treeCount_sub_le (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k → 0 < N →
    N ≤ n.choose 2 → (N : ℝ) ≤ b * n → (k : ℝ) ^ 2 ≤ n → (k : ℝ) ^ 2 ≤ N →
      |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
        C * ((k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / N) * treeMean k n N := by
  obtain ⟨C, hC, h⟩ := abs_mean_treeCount_sub_le_sharp b
  refine ⟨C, hC, fun n N k hk hN0 hNM hN hkn hkN => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hNM; omega
    · exact hn
  refine (h n N k hk hn hNM hN hkn (Or.inr hkN)).trans ?_
  have := (treeMean_pos_of_edges hk hn (Or.inr hN0)).le
  gcongr
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The mean number of the ordered pairs of different isolated trees, the first one of order `j` and
the second one of order `k`. -/
noncomputable def pairMean (n N j k : ℕ) : ℝ :=
  mean n N fun G => (treeCount j G : ℝ) * treeCount k G - if j = k then (treeCount k G : ℝ) else 0

/-- The mean number of the ordered pairs of different isolated trees of the orders `j` and `k`,
exactly. -/
theorem pairMean_eq_isoProb {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    pairMean n N j k = (j : ℝ) ^ (j - 2) / j.factorial * ((k : ℝ) ^ (k - 2) / k.factorial) *
      n.descFactorial (j + k) * isoProb n N (j + k) (j - 1 + (k - 1)) := by
  classical
  rcases eq_or_ne j k with rfl | hjk
  · have h := mean_choose_treeCount_eq_isoProb (n := n) (N := N) hj 2
    have h1 : pairMean n N j j =
        2 * mean n N (fun G => ((treeCount j G).choose 2 : ℝ)) := by
      rw [pairMean, ← mean_const_mul]
      refine mean_congr fun G _ => ?_
      rw [ite_eq_left rfl, Nat.cast_choose_two]
      ring
    rw [h1, h, two_mul j, two_mul (j - 1)]
    simp only [Nat.factorial_two]
    push_cast
    ring
  · let T : Finset (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
      Set.toFinset {S | (S 0 ∈ trees j n ∧ S 1 ∈ trees k n) ∧ Disjoint (S 0).verts (S 1).verts}
    have hT : ∀ {S}, S ∈ T ↔ (S 0 ∈ trees j n ∧ S 1 ∈ trees k n) ∧
        Disjoint (S 0).verts (S 1).verts := by simp [T]
    have h2 : pairMean n N j k = ∑ S ∈ T, prob n N fun G => ∀ i, IsIsolated (S i) G := by
      rw [← mean_card, pairMean]
      refine mean_congr fun G _ => ?_
      rw [ite_eq_right hjk, sub_zero, ← Nat.cast_mul, treeCount_mul_treeCount hjk,
        ← Set.ncard_coe_finset]
      congr 2
      ext S
      simp only [coe_filter, Set.mem_ofPred_eq, hT]
    have h3 : ∀ S ∈ T, prob n N (fun G => ∀ i, IsIsolated (S i) G) =
        isoProb n N (j + k) (j - 1 + (k - 1)) := by
      intro S hS
      have hS := hT.1 hS
      have h := prob_forall_isIsolated (N := N) univ S fun i _ i' _ hi => by
        revert hi
        fin_cases i <;> fin_cases i' <;> intro hi
        · exact absurd rfl hi
        · exact hS.2
        · exact hS.2.symm
        · exact absurd rfl hi
      rw [Fin.sum_univ_two, Fin.sum_univ_two, ncard_edgeSet_of_mem_trees hS.1.1,
        ncard_edgeSet_of_mem_trees hS.1.2, hS.1.1.2, hS.1.2.2] at h
      rw [← h]
      exact prob_congr fun G _ => by simp
    have h4 := card_treeTuples (n := n) ![j, k] (Fin.forall_fin_two.2 ⟨hj, hk⟩)
    have h5 : {S : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph |
        (∀ i, S i ∈ trees (![j, k] i) n) ∧ Pairwise fun i j => Disjoint (S i).verts (S j).verts} =
        T := by
      ext S
      rw [mem_coe, hT, Set.mem_ofPred_eq, Fin.forall_fin_two]
      refine and_congr_right fun _ => ⟨fun h => h zero_ne_one, fun h i i' hi => ?_⟩
      revert hi
      fin_cases i <;> fin_cases i' <;> intro hi
      · exact absurd rfl hi
      · exact h
      · exact h.symm
      · exact absurd rfl hi
    rw [h5, Set.ncard_coe_finset, Fin.sum_univ_two, Fin.prod_univ_two] at h4
    rw [h2, sum_congr rfl h3, sum_const, nsmul_eq_mul, h4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- When the first tree is isolated, the rest of the random graph is a random graph on the other
points. -/
theorem pairMean_eq {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hjN : j ≤ N + 1) :
    pairMean n N j k = mean n N (fun G => (treeCount j G : ℝ)) *
      mean (n - j) (N - (j - 1)) (fun G => (treeCount k G : ℝ)) := by
  rw [pairMean_eq_isoProb hj hk, mean_treeCount_eq_descFactorial hj,
    mean_treeCount_eq_descFactorial hk]
  have h1 := Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at h1
  rw [← h1]
  rcases lt_or_ge (n - j) k with hk' | hk'
  · rw [Nat.descFactorial_of_lt hk']; simp
  · rw [isoProb_add (by omega) h]
    · push_cast; ring
    · have h2 : k ≤ k.choose 2 + 1 := by
        rcases Nat.lt_or_ge k 2 with h | h
        · omega
        · have := Nat.choose_two_right k
          have h3 : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right _ h
          omega
      have h3 : (n - j - k).choose 2 + k.choose 2 ≤ (n - j).choose 2 := by
        obtain ⟨d, hd⟩ : ∃ d, n - j = d + k := ⟨n - j - k, by omega⟩
        rw [hd, Nat.add_sub_cancel]
        have : ((d.choose 2 + k.choose 2 : ℕ) : ℝ) ≤ ((d + k).choose 2 : ℕ) := by
          push_cast
          rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) k)]
        exact_mod_cast this
      rw [← Nat.sub_sub]
      omega

theorem pairMean_nonneg (n N j k : ℕ) : 0 ≤ pairMean n N j k := by
  refine mean_nonneg fun G _ => ?_
  split_ifs with h
  · subst h
    have : (treeCount j G : ℝ) ≤ (treeCount j G : ℝ) * treeCount j G := by
      exact_mod_cast Nat.le_mul_self _
    linarith
  · rw [sub_zero]; positivity

theorem pairMean_comm (n N j k : ℕ) : pairMean n N j k = pairMean n N k j := by
  refine mean_congr fun G _ => ?_
  by_cases h : j = k
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_comm]

/-- The other tree is one of at most `n` isolated trees. -/
theorem pairMean_le {k : ℕ} (hk : 1 ≤ k) (n N j : ℕ) :
    pairMean n N j k ≤ n * mean n N (fun G => (treeCount j G : ℝ)) := by
  rw [← mean_const_mul]
  refine mean_mono fun G _ => ?_
  have h1 : (treeCount k G : ℝ) ≤ n := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ hk).trans (mul_treeCount_le k G)
  have h2 : (treeCount j G : ℝ) * treeCount k G ≤ treeCount j G * n := by gcongr
  have h3 : (0 : ℝ) ≤ if j = k then (treeCount k G : ℝ) else 0 := by split_ifs <;> positivity
  linarith

/-- For `N` of the order of magnitude `n`, the mean number of isolated trees of a bounded order is
at least a constant times `n`. -/
theorem exists_mul_le_mean_treeCount {a : ℝ} (ha : 0 < a) (b : ℝ) (J : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∃ n₀ : ℕ, ∀ n N j : ℕ, n₀ ≤ n → 1 ≤ j → j ≤ J → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n → c * n ≤ mean n N (fun G => (treeCount j G : ℝ)) := by
  obtain ⟨C, hC, h⟩ := abs_mean_treeCount_sub_le b
  refine ⟨1 / 2 * (1 / J.factorial * min (2 * a) 1 ^ J * Real.exp (-(J * (2 * |b|)))),
    by positivity, ⌈2 * C * (J ^ 2 + J ^ 2 / a) + J ^ 2 + J ^ 2 / a⌉₊ + 1,
    fun n N j hn hj hjJ hNM haN hNb => ?_⟩
  have hn1 : 2 * C * (J ^ 2 + J ^ 2 / a) + J ^ 2 + J ^ 2 / a ≤ n := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.le_succ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjJ' : (j : ℝ) ≤ J := by exact_mod_cast hjJ
  have hJ1 : (j : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := by gcongr
  have p1 : 0 ≤ 2 * C * ((J : ℝ) ^ 2 + J ^ 2 / a) := by positivity
  have p2 : 0 ≤ (J : ℝ) ^ 2 / a := by positivity
  have p3 : 0 ≤ (J : ℝ) ^ 2 := by positivity
  have h1 := h n N j hj (by exact_mod_cast hN0) hNM hNb (by linarith) (by
    refine le_trans ?_ haN
    rw [mul_comm, ← div_le_iff₀ ha]
    exact (by gcongr : (j : ℝ) ^ 2 / a ≤ (J : ℝ) ^ 2 / a).trans (by linarith))
  have h2 : C * ((j : ℝ) ^ 2 / n + (j : ℝ) ^ 2 / N) ≤ 1 / 2 := by
    calc C * ((j : ℝ) ^ 2 / n + (j : ℝ) ^ 2 / N) ≤
          C * ((J : ℝ) ^ 2 / n + (J : ℝ) ^ 2 / (a * n)) := by
          gcongr
      _ = C * (J ^ 2 + J ^ 2 / a) / n := by field_simp
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have ht0 : 0 < treeMean j n N := treeMean_pos_of_edges hj (by exact_mod_cast hn0)
    (Or.inr (by exact_mod_cast hN0))
  have h3 : 1 / 2 * treeMean j n N ≤ mean n N (fun G => (treeCount j G : ℝ)) := by
    have := (abs_le.1 h1).1
    have h4 := mul_le_mul_of_nonneg_right h2 ht0.le
    linarith
  refine le_trans ?_ h3
  rw [treeMean_eq_mul_exp, mul_assoc (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hx1 : 2 * a ≤ 2 * N / n := by rw [le_div_iff₀ hn0]; linarith
  have hx2 : 2 * N / n ≤ 2 * |b| := by
    rw [div_le_iff₀ hn0]
    have := hNb.trans (mul_le_mul_of_nonneg_right (le_abs_self b) hn0.le)
    linarith
  have h4 : min (2 * a) 1 ^ J ≤ (2 * N / n : ℝ) ^ (j - 1) := by
    calc min (2 * a) 1 ^ J ≤ min (2 * a) 1 ^ (j - 1) :=
          pow_le_pow_of_le_one (by positivity) (min_le_right _ _) (by omega)
      _ ≤ _ := by gcongr; exact (min_le_left _ _).trans hx1
  have h5 : (1 : ℝ) / J.factorial ≤ (j : ℝ) ^ (j - 2) / j.factorial := by
    gcongr
    · exact one_le_pow₀ hj0
  have h6 : Real.exp (-(J * (2 * |b|))) ≤ Real.exp (-(j * (2 * N / n))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    gcongr
  calc 1 / (J.factorial : ℝ) * min (2 * a) 1 ^ J * Real.exp (-(J * (2 * |b|))) * n
      = 1 / (J.factorial : ℝ) * (n * min (2 * a) 1 ^ J) * Real.exp (-(J * (2 * |b|))) := by ring
    _ ≤ _ := by gcongr

/-- The numbers of points below a constant: the covariance vanishes when one of the two mean values
does. -/
theorem abs_pairMean_sub_le_small (n₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n N j k : ℕ, n < n₀ →
    1 ≤ j → 1 ≤ k → N ≤ n.choose 2 → (j : ℝ) * k ≤ n →
      |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
          C * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ))) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_forall_lt_le (fun n N j k =>
    |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| / (((j : ℝ) * k / n) *
          (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ))))) (n₀ ^ 2 + n₀)
  refine ⟨C₀, hC₀, fun n N j k hn hj hk hNM hjk => ?_⟩
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hMj : 0 ≤ mean n N (fun G => (treeCount j G : ℝ)) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have hMk : 0 ≤ mean n N (fun G => (treeCount k G : ℝ)) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have q0 := pairMean_nonneg n N j k
  have q1 := pairMean_le hk n N j
  have q2 := pairMean_le hj n N k
  rw [pairMean_comm] at q2
  have hnn := Nat.pow_le_pow_left hn.le 2
  have hjk1 : j * k ≤ n := by exact_mod_cast hjk
  have hjn : j ≤ n := (Nat.le_mul_of_pos_right j hk).trans hjk1
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k hj).trans hjk1
  have h1 := h₀ n (by omega) N (by have := hNM.trans (Nat.choose_le_pow n 2); omega)
    j (by omega) k (by omega)
  rcases hMj.eq_or_lt with h | hMj'
  · rw [← h] at q1 ⊢
    have : pairMean n N j k = 0 := le_antisymm (by linarith) q0
    simp [this]
  rcases hMk.eq_or_lt with h | hMk'
  · rw [← h] at q2 ⊢
    have : pairMean n N j k = 0 := le_antisymm (by linarith) q0
    simp [this]
  rw [div_le_iff₀ (by positivity)] at h1
  exact h1.trans_eq (mul_assoc _ _ _).symm

/-- The case of two orders of which the larger one is of the order of magnitude `n`. -/
theorem abs_pairMean_sub_le_far {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {n N j k : ℕ} (hj : 1 ≤ j)
    (hkδ : δ * n < k) (h : c * n ≤ mean n N (fun G => (treeCount j G : ℝ))) :
    |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
      1 / (c * δ) * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))) := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hMj : 0 ≤ mean n N (fun G => (treeCount j G : ℝ)) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have hMk : 0 ≤ mean n N (fun G => (treeCount k G : ℝ)) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have q0 := pairMean_nonneg n N j k
  have q2 := pairMean_le hj n N k
  rw [pairMean_comm] at q2
  have q3 := mean_treeCount_le_points hj n N
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : mean 0 N (fun G => (treeCount k G : ℝ)) = 0 := by
      have h1 : (k : ℝ) > 0 := by simpa using hkδ
      exact mean_treeCount_eq_zero_of_lt (by exact_mod_cast h1) N
    rw [this] at q2 ⊢
    have : pairMean 0 N j k = 0 := le_antisymm (by simpa using q2) q0
    simp [this]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : δ ≤ j * k / n := by
    rw [le_div_iff₀ hn0]
    calc δ * n ≤ k := hkδ.le
      _ = 1 * k := (one_mul _).symm
      _ ≤ j * k := by gcongr
  have h4 : |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
      mean n N (fun G => (treeCount k G : ℝ))| ≤
      n * mean n N (fun G => (treeCount k G : ℝ)) := by
    have h5 := mul_le_mul_of_nonneg_right q3 hMk
    have h6 := mul_nonneg hMj hMk
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine h4.trans ?_
  calc n * mean n N (fun G => (treeCount k G : ℝ))
      = 1 / (c * δ) * δ * ((c * n) * mean n N (fun G => (treeCount k G : ℝ))) := by
        field_simp
    _ ≤ _ := by gcongr

/-- The case of two orders that are small against `n`. -/
theorem abs_pairMean_sub_le_near {a β C₁ : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hC₁ : C₁ = 4 + 2 / a + 4 + 4 / a ^ 2 + (8 + 8 * β) + (2 + 11 * β + 128 * β ^ 2) +
      2 * (2 + 11 * (2 * β) + 128 * (2 * β) ^ 2)) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hNM : N ≤ n.choose 2) (haN : a * n ≤ N) (hNb : (N : ℝ) ≤ β * n) (h1 : 2 * (j : ℝ) ≤ n)
    (h2 : 4 * (k : ℝ) ≤ n) (h3 : 2 * (j : ℝ) ≤ a * n) (h4 : 4 * (k : ℝ) ≤ a * n)
    (h5 : 128 * β ≤ n) (hjk : (j : ℝ) * k ≤ n) :
    |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
      C₁ * Real.exp C₁ * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))) := by
  have hMj : 0 ≤ mean n N (fun G => (treeCount j G : ℝ)) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have h6 := abs_mean_treeCount_shift_le ha hβ hC₁ hj hk haN hNb h1 h2 h3 h4 h5 hjk
  have hjN : j ≤ N + 1 := by
    have : (j : ℝ) ≤ N := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have : j ≤ N := by exact_mod_cast this
    omega
  rw [pairMean_eq hj hk hNM hjN, ← mul_sub, abs_mul, abs_of_nonneg hMj]
  refine (mul_le_mul_of_nonneg_left h6 hMj).trans (le_of_eq ?_)
  ring

/-- The numbers of isolated trees of two orders are almost uncorrelated, for `N` of the order of
magnitude `n`. -/
theorem abs_pairMean_sub_le {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N j k : ℕ,
    1 ≤ j → 1 ≤ k → N ≤ n.choose 2 → a * n ≤ N → (N : ℝ) ≤ b * n → (j : ℝ) * k ≤ n →
      |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
          C * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ))) := by
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ n N j k : ℕ,
      1 ≤ j → j ≤ k → N ≤ n.choose 2 → a * n ≤ N → (N : ℝ) ≤ b * n → (j : ℝ) * k ≤ n →
      |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
          C * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ))) by
    obtain ⟨C, hC, h⟩ := h
    refine ⟨C, hC, fun n N j k hj hk hNM haN hNb hjk => ?_⟩
    rcases le_total j k with hle | hle
    · exact h n N j k hj hle hNM haN hNb hjk
    · have := h n N k j hk hle hNM haN hNb (by linarith)
      rwa [pairMean_comm, mul_comm (k : ℝ),
        mul_comm (mean n N fun G => (treeCount k G : ℝ))] at this
  obtain ⟨β, hβ⟩ : ∃ β, β = |b| + 1 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 4) (a / 4) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨c, hc, n₁, h₁⟩ := exists_mul_le_mean_treeCount ha b ⌈1 / δ⌉₊
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = n₁ + ⌈128 * β⌉₊ + ⌈4 / a ^ 2⌉₊ + 4 := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀, h₀⟩ := abs_pairMean_sub_le_small n₀
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 4 + 2 / a + 4 + 4 / a ^ 2 + (8 + 8 * β) +
    (2 + 11 * β + 128 * β ^ 2) + 2 * (2 + 11 * (2 * β) + 128 * (2 * β) ^ 2) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hC₂ : 0 < C₁ * Real.exp C₁ := by positivity
  have hC₃ : 0 < 1 / (c * δ) := by positivity
  refine ⟨C₀ + C₁ * Real.exp C₁ + 1 / (c * δ), by positivity,
    fun n N j k hj hjk' hNM haN hNb hjk => ?_⟩
  have hk : 1 ≤ k := hj.trans hjk'
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjk0 : (j : ℝ) ≤ k := by exact_mod_cast hjk'
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hNβ : (N : ℝ) ≤ β * n := hNb.trans (by
    gcongr; rw [hβ]; linarith [le_abs_self b])
  have hmono : ∀ C : ℝ, C ≤ C₀ + C₁ * Real.exp C₁ + 1 / (c * δ) →
      C * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))) ≤ (C₀ + C₁ * Real.exp C₁ + 1 / (c * δ)) *
          ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ))) := fun C hC =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (mul_nonneg (mean_nonneg fun _ _ => Nat.cast_nonneg _)
        (mean_nonneg fun _ _ => Nat.cast_nonneg _))
  rcases lt_or_ge n n₀ with hn | hn
  · exact (h₀ n N j k hn hj hk hNM hjk).trans (hmono _ (by linarith))
  have hn' : (n₁ : ℝ) + ⌈128 * β⌉₊ + ⌈4 / a ^ 2⌉₊ + 4 ≤ n := by exact_mod_cast hn₀ ▸ hn
  have r1 := Nat.le_ceil (128 * β)
  have r2 := Nat.le_ceil (4 / a ^ 2)
  have r3 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have r4 : (0 : ℝ) ≤ 4 / a ^ 2 := by positivity
  rcases le_or_gt (k : ℝ) (δ * n) with hkδ | hkδ
  · have hjj : (j : ℝ) ^ 2 ≤ n := by nlinarith
    have hjn : 2 * (j : ℝ) ≤ n := by
      refine le_of_sq_le_sq ?_ hn0.le
      nlinarith
    have hja : 2 * (j : ℝ) ≤ a * n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : 4 ≤ a ^ 2 * n := by
        have : 4 / a ^ 2 ≤ n := by linarith
        rwa [div_le_iff₀ (by positivity), mul_comm] at this
      nlinarith
    have hk4 : 4 * (k : ℝ) ≤ n := by
      have : δ * n ≤ 1 / 4 * n := by gcongr; rw [hδ]; exact min_le_left _ _
      linarith
    have hka : 4 * (k : ℝ) ≤ a * n := by
      have : δ * n ≤ a / 4 * n := by gcongr; rw [hδ]; exact min_le_right _ _
      linarith
    exact (abs_pairMean_sub_le_near ha hβ0 hC₁ hj hk hNM haN hNβ hjn hk4 hja hka (by linarith)
      hjk).trans (hmono _ (by linarith))
  · have hjJ : j ≤ ⌈1 / δ⌉₊ := by
      have : (j : ℝ) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ0]
        have : (j : ℝ) * (δ * n) ≤ j * k := by gcongr
        nlinarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    exact (abs_pairMean_sub_le_far hc hδ0 hj hkδ
      (h₁ n N j (by omega) hj hjJ hNM haN hNb)).trans (hmono _ (by linarith))

/-- The variance of a sum `∑ w_k τ_k`. -/
theorem variance_sum_treeCount (h : N ≤ n.choose 2) (s : Finset ℕ) (w : ℕ → ℝ) :
    variance n N (fun G => ∑ k ∈ s, w k * treeCount k G) =
      ∑ k ∈ s, w k ^ 2 * mean n N (fun G => (treeCount k G : ℝ)) +
        ∑ j ∈ s, ∑ k ∈ s, w j * w k * (pairMean n N j k -
          mean n N (fun G => (treeCount j G : ℝ)) * mean n N fun G => (treeCount k G : ℝ)) := by
  have h1 : ∀ j k, pairMean n N j k = mean n N (fun G => (treeCount j G : ℝ) * treeCount k G) -
      if j = k then mean n N (fun G => (treeCount k G : ℝ)) else 0 := by
    intro j k
    rw [pairMean, mean_sub]
    congr 1
    split_ifs with hjk
    · rfl
    · exact mean_const h 0
  have h2 : mean n N (fun G => (∑ k ∈ s, w k * (treeCount k G : ℝ)) ^ 2) =
      ∑ j ∈ s, ∑ k ∈ s, w j * w k * mean n N (fun G => (treeCount j G : ℝ) * treeCount k G) := by
    simp_rw [sq, sum_mul_sum]
    rw [mean_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mean_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mean_const_mul]
    exact mean_congr fun G _ => by ring
  rw [variance_eq h, h2, mean_sum, sq, sum_mul_sum, ← sum_sub_distrib, ← sub_eq_iff_eq_add',
    ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_sub_distrib, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, ← sum_sub_distrib]
  simp_rw [mean_const_mul, h1]
  rw [← sum_ite_eq_of_mem s j (fun k => w j ^ 2 * mean n N fun G => (treeCount j G : ℝ)) hj]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · subst hjk; ring
  · ring

/-- The number of isolated trees of order at least `h`, by their orders. -/
theorem treeCountFrom_eq (h : ℕ) (G : SimpleGraph (Fin n)) :
    treeCountFrom h G = ∑ k ∈ Icc (max h 1) n, treeCount k G := by
  classical
  have h1 : ∀ C : G.ConnectedComponent, 1 ≤ C.supp.ncard ∧ C.supp.ncard ≤ n := fun C =>
    ⟨(Set.ncard_pos).2 C.nonempty_supp, (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
      (by simp [Set.ncard_univ])⟩
  rw [treeCountFrom, Set.ncard_eq_toFinset_card',
    card_eq_sum_card_fiberwise (f := fun C : G.ConnectedComponent => C.supp.ncard)
    (t := Icc (max h 1) n) (by
      intro C hC
      simp only [Set.coe_toFinset, Set.mem_ofPred_eq] at hC
      simp only [coe_Icc, Set.mem_Icc]
      have := h1 C
      omega)]
  refine sum_congr rfl fun k hk => ?_
  rw [treeCount, Set.ncard_eq_toFinset_card']
  congr 1
  ext C
  simp only [mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
  have := mem_Icc.1 hk
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨h4, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨⟨by omega, h3⟩, h2⟩

/-- The factorial moments of the number of isolated trees of order at least `h`: the sum over the
orders of the trees. -/
theorem mean_descFactorial_treeCountFrom (h r : ℕ) :
    mean n N (fun G => ((treeCountFrom h G).descFactorial r : ℝ)) =
      ∑ κ ∈ Fintype.piFinset fun _ : Fin r => Icc (max h 1) n,
        n.descFactorial (∑ i, κ i) * (∏ i, (κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) *
          isoProb n N (∑ i, κ i) (∑ i, (κ i - 1)) := by
  classical
  have h1 : ∀ G : SimpleGraph (Fin n), treeCountFrom h G =
      {S ∈ {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.coe.IsTree ∧ h ≤ S.verts.ncard} |
        IsIsolated S G}.ncard := by
    intro G
    have h2 : {C : G.ConnectedComponent | h ≤ C.supp.ncard ∧ (G.induce C.supp).IsTree} =
        {C : G.ConnectedComponent | (compSubgraph C).coe.IsTree ∧
          h ≤ (compSubgraph C).verts.ncard} := by
      ext C
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, compSubgraph_coe]
      exact and_comm
    rw [treeCountFrom, h2, ncard_components fun S => S.coe.IsTree ∧ h ≤ S.verts.ncard]
    congr 1
    ext S
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.1.1.connected, h.1⟩, h.2⟩⟩
  simp_rw [h1]
  rw [mean_descFactorial_isolated {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
    S.coe.IsTree ∧ h ≤ S.verts.ncard} (fun S hS => hS.1.connected) r]
  rw [← sum_fiberwise_of_maps_to (g := fun S i => (S i).verts.ncard)
    (t := Fintype.piFinset fun _ : Fin r => Icc (max h 1) n)]
  swap
  · intro S hS
    have hS := (mem_disjointTuples.1 hS).1
    refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 ⟨max_le (hS i).2 ?_, ?_⟩
    · obtain ⟨⟨v, hv⟩⟩ := (hS i).1.connected.nonempty
      exact (Set.ncard_pos).2 ⟨v, hv⟩
    · exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])
  refine sum_congr rfl fun κ hκ => ?_
  have hκ1 := fun i => mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)
  have h3 : ∀ S ∈ {S ∈ disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      S.coe.IsTree ∧ h ≤ S.verts.ncard} | (fun i => (S i).verts.ncard) = κ},
      isoProb n N (∑ i, (S i).verts.ncard) (∑ i, (S i).edgeSet.ncard) =
        isoProb n N (∑ i, κ i) (∑ i, (κ i - 1)) := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    have hS3 := (mem_disjointTuples.1 hS1).1
    subst hS2
    congr 1
    exact sum_congr rfl fun i _ => ncard_edgeSet_of_mem_trees ⟨(hS3 i).1, rfl⟩
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul,
    ← card_treeTuples κ fun i => (le_max_right h 1).trans (hκ1 i).1]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S
  simp only [coe_filter, mem_disjointTuples, Set.mem_ofPred_eq, trees]
  constructor
  · rintro ⟨⟨h4, h5⟩, rfl⟩; exact ⟨fun i => ⟨(h4 i).1, rfl⟩, h5⟩
  · rintro ⟨h4, h5⟩
    refine ⟨⟨fun i => ⟨(h4 i).1, ?_⟩, h5⟩, funext fun i => (h4 i).2⟩
    rw [(h4 i).2]; exact (le_max_left h 1).trans (hκ1 i).1

end Erdos1960
