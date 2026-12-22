module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Sym.Sym2

/-! # Section 8: sequences of different points with weights

Let `E` be a set of pairs of points of a finite set, with the end points in a set `V`, such that
every point belongs to at most two pairs of `E`, and to at most three when it belongs to a set `R`.
A sequence of different points `x_0, …, x_m` gets a weight, the product of a factor for each step
from `x_{t-1}` to `x_t`:

* in general the factor `q` when the pair of the two points is in `E`, and `1` otherwise;
* for `t` in a set `F` the factor `q` when the pair is in `E`, and `0` otherwise;
* for `t` in a set `B` the factor `1` when `x_t` is in `V`, and `0` otherwise.

The sum of the weights is bounded by a product over the positions `t`. For the second moment of the
number of cycles with diagonals, `E` is the set of the edges of one cycle and its diagonals, and the
sequence runs through the points of another one. -/

@[expose] public section

namespace Erdos1960.CrossingCount

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sum of the products of the weights `w t u v` of the steps, over the continuations by `m`
points of a sequence that has used the points of `U` and is at the point `v`, at the position
`j`. -/
noncomputable def pathSum (w : ℕ → α → α → ℝ) : ℕ → ℕ → Finset α → α → ℝ
  | 0, _, _, _ => 1
  | m + 1, j, U, v => ∑ y ∈ Uᶜ, w (j + 1) v y * pathSum w m (j + 1) (insert y U) y

/-- `pathSum` is the sum over the sequences of different points outside `U`. -/
theorem pathSum_eq (w : ℕ → α → α → ℝ) (m j : ℕ) (U : Finset α) (v : α) :
    pathSum w m j U v = ∑ x : Fin m → α, if Function.Injective x ∧ ∀ i, x i ∉ U then
      ∏ t : Fin m, w (j + t + 1) ((Fin.cons v x : Fin (m + 1) → α) t.castSucc) (x t) else 0 := by
  induction m generalizing j U v with
  | zero =>
    rw [pathSum, Fintype.sum_unique, ite_eq_left ⟨Function.injective_of_subsingleton _,
      fun i => i.elim0⟩, Fin.prod_univ_zero]
  | succ m ih =>
    rw [pathSum, ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type,
      ← sum_filter_add_sum_filter_not univ (fun y => y ∉ U)]
    have h0 : ∑ y : α with ¬ y ∉ U, ∑ x : Fin m → α,
        (if Function.Injective ((Fin.consEquiv fun _ : Fin (m + 1) => α) (y, x)) ∧
            ∀ i, (Fin.consEquiv fun _ : Fin (m + 1) => α) (y, x) i ∉ U then
          ∏ t : Fin (m + 1), w (j + t + 1)
            ((Fin.cons v ((Fin.consEquiv fun _ : Fin (m + 1) => α) (y, x)) : Fin (m + 2) → α)
              t.castSucc) ((Fin.consEquiv fun _ : Fin (m + 1) => α) (y, x) t) else 0) = 0 := by
      refine sum_eq_zero fun y hy => sum_eq_zero fun x _ => ite_eq_right ?_
      rintro ⟨-, h⟩
      exact (mem_filter.1 hy).2 (h 0)
    rw [h0, add_zero]
    have hset : Uᶜ = univ.filter (fun y => y ∉ U) := by ext; simp
    rw [hset]
    refine sum_congr rfl fun y hy => ?_
    have hy : y ∉ U := (mem_filter.1 hy).2
    rw [ih, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hiff : (Function.Injective ((Fin.consEquiv fun _ : Fin (m + 1) => α) (y, x)) ∧
        ∀ i, (Fin.consEquiv fun _ : Fin (m + 1) => α) (y, x) i ∉ U) ↔
        (Function.Injective x ∧ ∀ i, x i ∉ insert y U) := by
      change (Function.Injective (Fin.cons y x : Fin (m + 1) → α) ∧
        ∀ i, (Fin.cons y x : Fin (m + 1) → α) i ∉ U) ↔ _
      rw [Fin.cons_injective_iff, Fin.forall_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mem_insert, not_or, Set.mem_range, not_exists]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        exact ⟨h2, fun i => ⟨h1 i, h3 i⟩⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨fun i => (h3 i).1, h2⟩, hy, fun i => (h3 i).2⟩
    simp only [hiff]
    split_ifs with h
    · change _ = ∏ t : Fin (m + 1), w (j + t + 1)
        ((Fin.cons v (Fin.cons y x : Fin (m + 1) → α) : Fin (m + 2) → α) t.castSucc)
          ((Fin.cons y x : Fin (m + 1) → α) t)
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, add_zero,
        Fin.val_succ, ← Fin.succ_castSucc]
      congr 1
      refine prod_congr rfl fun t _ => ?_
      rw [show j + 1 + (t : ℕ) + 1 = j + ((t : ℕ) + 1) + 1 by ring]
    · rw [mul_zero]

/-- The sum over all sequences of `m + 1` different points. -/
theorem sum_embedding_eq (w : ℕ → α → α → ℝ) (φ : α → ℝ) (m : ℕ) :
    ∑ x : Fin (m + 1) ↪ α, φ (x 0) * ∏ t : Fin m, w (t + 1) (x t.castSucc) (x t.succ) =
      ∑ v, φ v * pathSum w m 0 {v} v := by
  have h1 : ∑ x : Fin (m + 1) ↪ α, φ (x 0) * ∏ t : Fin m, w (t + 1) (x t.castSucc) (x t.succ) =
      ∑ x : Fin (m + 1) → α, if Function.Injective x then
        φ (x 0) * ∏ t : Fin m, w (t + 1) (x t.castSucc) (x t.succ) else 0 := by
    rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ,
      ← (Equiv.subtypeInjectiveEquivEmbedding (Fin (m + 1)) α).sum_comp]
    exact sum_congr rfl fun x _ => rfl
  rw [h1, ← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [pathSum_eq, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hiff : Function.Injective ((Fin.consEquiv fun _ : Fin (m + 1) => α) (v, x)) ↔
      (Function.Injective x ∧ ∀ i, x i ∉ ({v} : Finset α)) := by
    change Function.Injective (Fin.cons v x : Fin (m + 1) → α) ↔ _
    rw [Fin.cons_injective_iff]
    simp only [Set.mem_range, not_exists, mem_singleton]
    exact and_comm
  simp only [hiff]
  split_ifs with h
  · simp only [zero_add]
    rfl
  · rw [mul_zero]

/-- The factor of the step from `u` to `v`, the point of the sequence at the position `t`. -/
noncomputable def stepWeight (E : Finset (Sym2 α)) (V : Finset α) (q : ℝ) (B F : Finset ℕ)
    (t : ℕ) (u v : α) : ℝ :=
  if t ∈ B then (if v ∈ V then 1 else 0) else if s(u, v) ∈ E then q else if t ∈ F then 0 else 1

/-- The factor of the position `t` in the bound: `a` for `t` in `B`, `q` for `t` in `F`, and `b` for
the other positions. -/
noncomputable def stepFactor (a b q : ℝ) (B F : Finset ℕ) (t : ℕ) : ℝ :=
  if t ∈ B then a else if t ∈ F then q else b

/-- The part of the bound that depends on the last point `v` of the sequence: `1` outside `V`, `C`
when `v` is joined by a pair of `E` to a point used before, and `2 C` for the other points of
`V`. -/
noncomputable def endValue (E : Finset (Sym2 α)) (V : Finset α) (C : ℝ) (U : Finset α) (v : α) :
    ℝ :=
  if v ∈ V then (if ∃ u ∈ U, s(v, u) ∈ E then C else 2 * C) else 1

variable {E : Finset (Sym2 α)} {V R : Finset α} {q ρ C : ℝ} {B F : Finset ℕ}

omit [Fintype α] in
theorem stepWeight_nonneg (hq : 0 ≤ q) (t : ℕ) (u v : α) : 0 ≤ stepWeight E V q B F t u v := by
  unfold stepWeight; split_ifs <;> simp [hq]

omit [Fintype α] in
theorem one_le_endValue (hC : 1 ≤ C) (U : Finset α) (v : α) : 1 ≤ endValue E V C U v := by
  unfold endValue; split_ifs <;> linarith

omit [Fintype α] in
theorem endValue_le (hC : 1 ≤ C) (U : Finset α) (v : α) :
    endValue E V C U v ≤ 1 + if v ∈ V then 2 * C else 0 := by
  unfold endValue; split_ifs <;> linarith

/-- The bound of the sum over all continuations of a sequence. The number of the points of `R` that
the sequence has not left yet enters by a power of `2`: only at these points there can be two
continuations by a pair of `E`. -/
theorem pathSum_le (hEV : ∀ u v, s(u, v) ∈ E → u ∈ V)
    (hdeg : ∀ v, #{y | s(v, y) ∈ E} ≤ 2 + if v ∈ R then 1 else 0) (hρ : ρ < 1) (hq : 0 ≤ q)
    (hqρ : q ≤ ρ * Fintype.card α) (hC : C = 1 / (1 - ρ)) (hρ0 : 0 ≤ ρ) (m j : ℕ) (U : Finset α)
    (v : α) (hv : v ∈ U) :
    pathSum (stepWeight E V q B F) m j U v ≤
      2 ^ #(R \ U.erase v) * endValue E V C U v *
        ∏ i ∈ range m, stepFactor (2 * C * #V) (Fintype.card α + 2 * C * #V) q B F (j + i + 1) := by
  have hC1 : 1 ≤ C := by rw [hC, le_div_iff₀ (by linarith)]; linarith
  have hCρ : ρ * C = C - 1 := by
    have : 1 - ρ ≠ 0 := by linarith
    rw [hC]; field_simp; ring
  set a : ℝ := 2 * C * #V with ha
  have ha0 : 0 ≤ a := by positivity
  set ν : ℝ := (Fintype.card α : ℝ) with hν
  have hν0 : 0 ≤ ν := Nat.cast_nonneg _
  have hfac : ∀ t, 0 ≤ stepFactor a (ν + a) q B F t := fun t => by
    unfold stepFactor; split_ifs <;> positivity
  induction m generalizing j U v with
  | zero =>
    rw [pathSum, range_zero, prod_empty, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_endValue hC1 U v)
  | succ m ih =>
    set P : ℝ := ∏ i ∈ range m, stepFactor a (ν + a) q B F (j + 1 + i + 1) with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => hfac _
    set β : ℝ := 2 ^ #(R \ U.erase v) with hβ
    set β' : ℝ := 2 ^ #(R \ U) with hβ'
    have hβ0 : 0 < β' := by positivity
    have hββ : β = β' * if v ∈ R then 2 else 1 := by
      split_ifs with hR
      · have h1 : R \ U.erase v = insert v (R \ U) := by
          ext y; simp only [mem_sdiff, mem_erase, mem_insert, not_and]
          by_cases hy : y = v
          · subst hy; simp [hR]
          · simp [hy]
        rw [hβ, h1, card_insert_of_notMem (by simp [hv]), pow_succ]
      · have h1 : R \ U.erase v = R \ U := by
          ext y; simp only [mem_sdiff, mem_erase, not_and]
          by_cases hy : y = v
          · subst hy; simp [hR]
          · simp [hy]
        rw [hβ, h1, mul_one]
    have hββ' : β' ≤ β := by rw [hββ]; split_ifs <;> linarith
    -- the first step and the rest
    have h1 : pathSum (stepWeight E V q B F) (m + 1) j U v ≤
        β' * (∑ y ∈ Uᶜ, stepWeight E V q B F (j + 1) v y * endValue E V C (insert y U) y) * P := by
      rw [pathSum, mul_sum, sum_mul]
      refine sum_le_sum fun y hy => ?_
      have hy : y ∉ U := by simpa using hy
      have h2 := ih (j + 1) (insert y U) y (mem_insert_self _ _)
      rw [erase_insert hy] at h2
      calc _ ≤ stepWeight E V q B F (j + 1) v y * (β' * endValue E V C (insert y U) y * P) :=
            mul_le_mul_of_nonneg_left h2 (stepWeight_nonneg hq _ _ _)
        _ = _ := by ring
    -- the steps along a pair of `E`
    set d : ℕ := #{y ∈ Uᶜ | s(v, y) ∈ E} with hd
    have hdΦ : β' * (d * C) ≤ β * endValue E V C U v ∧ (v ∉ V → d = 0) := by
      have hd1 : d ≤ 2 + if v ∈ R then 1 else 0 :=
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg v)
      have hnV : v ∉ V → d = 0 := fun hV => by
        rw [hd, card_eq_zero, filter_eq_empty_iff]
        exact fun y _ h => hV (hEV _ _ h)
      refine ⟨?_, hnV⟩
      by_cases hV : v ∈ V
      · unfold endValue
        rw [ite_eq_left hV]
        split_ifs with hU
        · obtain ⟨u, hu, huE⟩ := hU
          have hd2 : d + 1 ≤ 2 + if v ∈ R then 1 else 0 := by
            refine le_trans ?_ (hdeg v)
            rw [hd, ← card_insert_of_notMem (a := u) (by simp [hu])]
            refine card_le_card fun y hy => ?_
            rcases mem_insert.1 hy with rfl | hy
            · simp [huE]
            · simp [(mem_filter.1 hy).2]
          have hd3 : (d : ℝ) ≤ if v ∈ R then 2 else 1 := by
            split_ifs at hd2 ⊢ <;> [exact_mod_cast (by omega : d ≤ 2);
              exact_mod_cast (by omega : d ≤ 1)]
          rw [hββ, mul_assoc]
          gcongr
        · have hd3 : (d : ℝ) ≤ 2 * if v ∈ R then 2 else 1 := by
            split_ifs at hd1 ⊢
            · have : (d : ℝ) ≤ 3 := by exact_mod_cast hd1
              linarith
            · have : (d : ℝ) ≤ 2 := by exact_mod_cast hd1
              linarith
          rw [hββ, mul_assoc, show (if v ∈ R then (2 : ℝ) else 1) * (2 * C) =
            (2 * if v ∈ R then 2 else 1) * C by ring]
          gcongr
      · rw [hnV hV, Nat.cast_zero, zero_mul, mul_zero]
        exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_endValue hC1 _ _))
    have hV2 : ∑ y ∈ Uᶜ, (if y ∈ V then 2 * C else 0) ≤ a := by
      calc _ ≤ ∑ y, (if y ∈ V then 2 * C else 0) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by split_ifs <;> positivity
        _ = a := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
    have hU1 : (#Uᶜ : ℝ) ≤ ν := by rw [hν]; exact_mod_cast card_le_univ Uᶜ
    have hΦ1 : 1 ≤ endValue E V C U v := one_le_endValue hC1 _ _
    -- the factor of the first step
    have h3 : β' * (∑ y ∈ Uᶜ, stepWeight E V q B F (j + 1) v y * endValue E V C (insert y U) y) ≤
        β * endValue E V C U v * stepFactor a (ν + a) q B F (j + 1) := by
      by_cases hB : j + 1 ∈ B
      · have h4 : ∑ y ∈ Uᶜ, stepWeight E V q B F (j + 1) v y * endValue E V C (insert y U) y ≤
            a := by
          refine (sum_le_sum fun y _ => ?_).trans hV2
          rw [stepWeight, ite_eq_left hB]
          unfold endValue
          split_ifs <;> linarith
        rw [stepFactor, ite_eq_left hB]
        calc _ ≤ β' * a := by gcongr
          _ ≤ β * endValue E V C U v * a := by
              gcongr
              exact hββ'.trans (le_mul_of_one_le_right (by positivity) hΦ1)
      -- a step along a pair of `E`, and the other steps
      have h4 : ∑ y ∈ Uᶜ, stepWeight E V q B F (j + 1) v y * endValue E V C (insert y U) y ≤
          d * (q * C) + if j + 1 ∈ F then 0 else ν + a := by
        rw [← sum_filter_add_sum_filter_not Uᶜ (fun y => s(v, y) ∈ E)]
        refine add_le_add ?_ ?_
        · rw [hd, ← nsmul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun y hy => ?_
          have hy := (mem_filter.1 hy).2
          have hyV : y ∈ V := hEV y v (by rwa [Sym2.eq_swap])
          rw [stepWeight, ite_eq_right hB, ite_eq_left hy, endValue, ite_eq_left hyV,
            ite_eq_left ⟨v, mem_insert_of_mem hv, by rwa [Sym2.eq_swap]⟩]
        · split_ifs with hF
          · refine le_of_eq (sum_eq_zero fun y hy => ?_)
            rw [stepWeight, ite_eq_right hB, ite_eq_right (mem_filter.1 hy).2, ite_eq_left hF,
              zero_mul]
          · calc _ ≤ ∑ y ∈ Uᶜ with ¬ s(v, y) ∈ E, (1 + if y ∈ V then 2 * C else 0) := by
                  refine sum_le_sum fun y hy => ?_
                  rw [stepWeight, ite_eq_right hB, ite_eq_right (mem_filter.1 hy).2,
                    ite_eq_right hF, one_mul]
                  exact endValue_le hC1 _ _
              _ ≤ ∑ y ∈ Uᶜ, (1 + if y ∈ V then 2 * C else 0) :=
                  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => by
                    split_ifs <;> positivity
              _ ≤ ν + a := by
                  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
                  exact add_le_add hU1 hV2
      rw [stepFactor, ite_eq_right hB]
      refine (mul_le_mul_of_nonneg_left h4 hβ0.le).trans ?_
      split_ifs with hF
      · calc β' * (d * (q * C) + 0) = β' * (d * C) * q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hdΦ.1 hq
      · -- `d q C + ν + a ≤ (ν + a)` times the ratio of the values
        have hνa : 0 ≤ ν + a := by positivity
        by_cases hV : v ∈ V
        · have hqC : q * C ≤ (C - 1) * ν := by
            calc q * C ≤ ρ * ν * C := by gcongr
              _ = ρ * C * ν := by ring
              _ = _ := by rw [hCρ]
          have hC0 : 0 < C := by linarith
          have h5 : C ≤ endValue E V C U v := by
            unfold endValue; rw [ite_eq_left hV]; split_ifs <;> linarith
          have h6 : β' * (d * (q * C)) ≤ β * endValue E V C U v / C * ((C - 1) * ν) := by
            calc β' * (d * (q * C)) = β' * (d * C) / C * (q * C) := by field_simp
              _ ≤ β * endValue E V C U v / C * ((C - 1) * ν) :=
                  mul_le_mul (div_le_div_of_nonneg_right hdΦ.1 hC0.le) hqC (by positivity)
                    (div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hΦ1)) hC0.le)
          have h7 : β' ≤ β * endValue E V C U v / C := by
            rw [le_div_iff₀ hC0]
            exact mul_le_mul hββ' h5 hC0.le (by positivity)
          have h8 : 0 ≤ β * endValue E V C U v / C := le_trans hβ0.le h7
          calc β' * (d * (q * C) + (ν + a)) = β' * (d * (q * C)) + β' * (ν + a) := by ring
            _ ≤ β * endValue E V C U v / C * ((C - 1) * ν) +
                β * endValue E V C U v / C * (ν + a) := by gcongr
            _ = β * endValue E V C U v / C * (C * ν + a) := by ring
            _ ≤ β * endValue E V C U v / C * (C * (ν + a)) := by
                gcongr
                nlinarith
            _ = _ := by field_simp
        · rw [hdΦ.2 hV, Nat.cast_zero, zero_mul, zero_add]
          gcongr
          exact hββ'.trans (le_mul_of_one_le_right (by positivity) hΦ1)
    calc _ ≤ _ := h1
      _ ≤ β * endValue E V C U v * stepFactor a (ν + a) q B F (j + 1) * P := by gcongr
      _ = _ := by
          rw [prod_range_succ', hP, mul_assoc, add_zero]
          congr 1
          rw [mul_comm]
          congr 1
          exact prod_congr rfl fun i _ => by rw [show j + 1 + i + 1 = j + (i + 1) + 1 by ring]

/-- The bound of the sum over all sequences of `m + 1` different points. -/
theorem sum_stepWeight_le (hEV : ∀ u v, s(u, v) ∈ E → u ∈ V)
    (hdeg : ∀ v, #{y | s(v, y) ∈ E} ≤ 2 + if v ∈ R then 1 else 0) (hρ : ρ < 1) (hq : 0 ≤ q)
    (hqρ : q ≤ ρ * Fintype.card α) (hC : C = 1 / (1 - ρ)) (hρ0 : 0 ≤ ρ) (hF : 0 ∉ F) (m : ℕ) :
    ∑ x : Fin (m + 1) ↪ α, (if 0 ∈ B then (if x 0 ∈ V then 1 else 0) else 1) *
        ∏ t : Fin m, stepWeight E V q B F (t + 1) (x t.castSucc) (x t.succ) ≤
      2 ^ #R * ∏ t ∈ range (m + 1),
        stepFactor (2 * C * #V) (Fintype.card α + 2 * C * #V) q B F t := by
  have hC1 : 1 ≤ C := by rw [hC, le_div_iff₀ (by linarith)]; linarith
  rw [sum_embedding_eq (stepWeight E V q B F)
    (fun v => if 0 ∈ B then (if v ∈ V then 1 else 0) else 1) m]
  set a : ℝ := 2 * C * #V with ha
  have ha0 : 0 ≤ a := by positivity
  set ν : ℝ := (Fintype.card α : ℝ) with hν
  have hfac : ∀ t, 0 ≤ stepFactor a (ν + a) q B F t := fun t => by
    unfold stepFactor; split_ifs <;> positivity
  set P : ℝ := ∏ i ∈ range m, stepFactor a (ν + a) q B F (i + 1) with hP
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => hfac _
  have hV2 : ∑ y : α, (if y ∈ V then 2 * C else 0) = a := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
  calc _ ≤ ∑ v, (if 0 ∈ B then (if v ∈ V then 1 else 0) else 1) *
        (2 ^ #R * endValue E V C {v} v * P) := by
        refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
        have h := pathSum_le (B := B) (F := F) hEV hdeg hρ hq hqρ hC hρ0 m 0 {v} v
          (mem_singleton_self v)
        simpa [zero_add, erase_singleton, hP] using h
    _ = 2 ^ #R * (P * ∑ v, (if 0 ∈ B then (if v ∈ V then 1 else 0) else 1) *
        endValue E V C {v} v) := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ 2 ^ #R * (P * stepFactor a (ν + a) q B F 0) := by
        gcongr
        unfold stepFactor
        split_ifs with hB
        · rw [← hV2]
          refine sum_le_sum fun v _ => ?_
          unfold endValue
          split_ifs <;> linarith
        · calc _ ≤ ∑ v : α, (1 + if v ∈ V then 2 * C else 0) :=
                sum_le_sum fun v _ => by rw [one_mul]; exact endValue_le hC1 _ _
            _ = ν + a := by
                rw [sum_add_distrib, hV2, sum_const, nsmul_eq_mul, mul_one, card_univ]
    _ = _ := by rw [prod_range_succ', hP]

end Erdos1960.CrossingCount
