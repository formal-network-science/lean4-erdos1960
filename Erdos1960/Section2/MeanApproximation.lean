module

public import Erdos1960.Section2.MeanInterpolation

/-! # Section 2: the mean number of isolated trees and the function `n m_k(2N / n)`

The mean number of isolated trees of order `k`, as an analytic function of the number `z` of the
trees that are taken away, is (2.22), at the remaining points and edges, up to a relative error
`O((k-1)/N + 1/n + N/n² + N²/n³)` that is uniform in the disc of `Erdos1960.treeDisc`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric

variable {k : ℕ} {N : ℕ → ℕ} {l : Filter ℕ}

/-! ### The two analytic functions -/

/-- The mean number of isolated trees of order `k` when `z` such trees are taken away, extended to
complex numbers `z` by an interpolation between the integers `z ≤ J`. -/
noncomputable def meanExt (k n N J : ℕ) (z : ℂ) : ℂ :=
  (k : ℂ) ^ (k - 2) / k.factorial * (∏ i ∈ range k, (pointsExt k n z - i)) *
    (∏ i ∈ range (k - 1), (edgesExt k N z - i)) /
    (∏ i ∈ range (k - 1), (pointsExt k n z * (pointsExt k n z - 1) / 2 -
      (edgesExt k N z - (k - 1 : ℕ) + i))) * Complex.exp (logSum k n N J z)

/-- The function `n m_k(2N / n)` of (2.22) at `n - kz` points and `N - (k-1)z` edges. -/
noncomputable def treeMeanExt (k n N : ℕ) (z : ℂ) : ℂ :=
  pointsExt k n z * ((k : ℂ) ^ (k - 2) * (2 * edgesExt k N z / pointsExt k n z) ^ (k - 1) *
    Complex.exp (-(k * (2 * edgesExt k N z / pointsExt k n z))) / k.factorial)

/-- The number of points that remain when `j` trees are taken away. -/
theorem pointsExt_natCast {n j : ℕ} (h : k * j ≤ n) :
    pointsExt k n j = ((n - k * j : ℕ) : ℂ) := by
  rw [pointsExt, Nat.cast_sub h, Nat.cast_mul]

/-- The number of edges that remain when `j` trees are taken away. -/
theorem edgesExt_natCast {N j : ℕ} (h : (k - 1) * j ≤ N) :
    edgesExt k N j = ((N - (k - 1) * j : ℕ) : ℂ) := by
  rw [edgesExt, Nat.cast_sub h, Nat.cast_mul]

/-- At the integers `j`, the function is the value of (2.22) for the remaining numbers of points and
edges. -/
theorem treeMeanExt_natCast {n N j : ℕ} (hn : k * j ≤ n) (hN : (k - 1) * j ≤ N) :
    treeMeanExt k n N j = (treeMean k (n - k * j) (N - (k - 1) * j) : ℂ) := by
  rw [treeMeanExt, pointsExt_natCast hn, edgesExt_natCast hN, treeMean, m]
  push_cast
  rfl

/-- The exact mean number of isolated trees of order `k`, with the logarithms of the quotients of
the numbers of pairs. -/
theorem mean_treeCount_eq_exp (hk : 1 ≤ k) {n N : ℕ} (hN : k - 1 ≤ N) (h : N ≤ n.choose 2)
    (h' : N - (k - 1) ≤ (n - k).choose 2) :
    ((mean n N fun G => (treeCount k G : ℝ) : ℝ) : ℂ) =
      (k : ℂ) ^ (k - 2) / k.factorial * (∏ i ∈ range k, ((n : ℂ) - i)) *
        (∏ i ∈ range (k - 1), ((N : ℂ) - i)) /
        (∏ i ∈ range (k - 1), (((n.choose 2 : ℕ) : ℂ) - ((N - (k - 1) : ℕ) + i))) *
        Complex.exp (∑ i ∈ range (N - (k - 1)), Complex.log
          (1 - (((n.choose 2 : ℕ) : ℂ) - ((n - k).choose 2 : ℕ)) /
            (((n.choose 2 : ℕ) : ℂ) - i))) := by
  have h1 := mean_choose_treeCount_eq_isoProb (n := n) (N := N) hk 1
  simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    one_mul] at h1
  rw [h1, isoProb, ite_eq_left hN]
  set a := n.choose 2 with ha
  set b := (n - k).choose 2 with hb
  set e := k - 1 with he
  obtain ⟨N₁, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left] at h' ⊢
  have hab : b ≤ a := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  have h2 : Complex.exp (∑ i ∈ range N₁, Complex.log (1 - ((a : ℂ) - b) / ((a : ℂ) - i))) =
      (b.descFactorial N₁ : ℂ) / a.descFactorial N₁ := by
    rw [Complex.exp_sum, ← prod_range_natCast_sub, ← prod_range_natCast_sub, ← prod_div_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have h3 : (a : ℂ) - i ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (by omega : a ≠ i)
    have h4 : (b : ℂ) - i ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (by omega : b ≠ i)
    have h5 : 1 - ((a : ℂ) - b) / ((a : ℂ) - i) = ((b : ℂ) - i) / ((a : ℂ) - i) := by
      field_simp; ring
    rw [h5, Complex.exp_log (div_ne_zero h4 h3)]
  have h6 : ∏ i ∈ range e, ((a : ℂ) - ((N₁ : ℂ) + i)) = ((a - N₁).descFactorial e : ℂ) := by
    rw [← prod_range_natCast_sub]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub (by omega)]
    ring
  rw [h2, h6, prod_range_natCast_sub, prod_range_natCast_sub]
  have h7 : ((a.descFactorial (e + N₁) : ℕ) : ℂ) =
      (a - N₁).descFactorial e * a.descFactorial N₁ := by
    have := Nat.descFactorial_mul_descFactorial (k := N₁) (m := e + N₁) (n := a)
      (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at this
    rw [← this]; push_cast; ring
  have h8 : (((e + N₁).factorial : ℕ) : ℂ) = N₁.factorial * (e + N₁).descFactorial e := by
    have := Nat.factorial_mul_descFactorial (n := e + N₁) (k := e) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this]; push_cast; ring
  have h9 : ((a.choose (e + N₁) : ℕ) : ℂ) = a.descFactorial (e + N₁) / (e + N₁).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have : (((e + N₁).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast; field_simp
  have h10 : ((b.choose N₁ : ℕ) : ℂ) = b.descFactorial N₁ / N₁.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have : ((N₁.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast; field_simp
  push_cast
  rw [h9, h10, h7, h8]
  have h11 : ((N₁.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h12 : ((a.descFactorial N₁ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have h13 : (((a - N₁).descFactorial e : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have h14 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- There are enough points and edges to take `j` trees away, and enough pairs of points for the
edges. -/
theorem TreeRegime.eventually_le_choose (H : TreeRegime k N l) (j : ℕ) :
    ∀ᶠ n in l, k * j ≤ n ∧ (k - 1) * j ≤ N n ∧ N n ≤ (n - k * j).choose 2 := by
  have hN : ∀ᶠ n in l, (k - 1) * j ≤ N n := by
    by_cases hk : k - 1 = 0
    · exact Eventually.of_forall fun p => by rw [hk, zero_mul]; exact Nat.zero_le _
    · filter_upwards [(H.edges hk).eventually_ge_atTop (((k - 1) * j : ℕ) : ℝ)] with p hp
      exact_mod_cast hp
  filter_upwards [hN, H.eventually_edges_lt 0,
    H.points.eventually_ge_atTop ((2 * (k * j) + 4 : ℕ) : ℝ)] with n h1 h2 h3
  have h4 : 2 * (k * j) + 4 ≤ n := by exact_mod_cast h3
  refine ⟨by omega, h1, ?_⟩
  have h5 : k * j ≤ n := by omega
  have h6 : ((N n : ℕ) : ℝ) ≤ (((n - k * j).choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_sub h5]
    push_cast at h2 h3 ⊢
    have h7 : (n : ℝ) / 2 ≤ n - k * j := by linarith
    have h8 : (n : ℝ) / 4 ≤ n - k * j - 1 := by linarith
    have h9 : (n : ℝ) / 2 * (n / 4) ≤ (n - k * j) * (n - k * j - 1) := by
      apply mul_le_mul h7 h8 <;> linarith
    nlinarith
  exact_mod_cast h6

/-- The analytic function takes the exact mean values at the integers. -/
theorem TreeRegime.meanExt_natCast (H : TreeRegime k N l) {J j : ℕ} (hj : j ≤ J) :
    ∀ᶠ n in l, meanExt k n (N n) J j = (treeMu k n (N n) j : ℂ) := by
  filter_upwards [H.eventually_le_choose j, H.eventually_le_choose (j + 1),
    H.eventually_le_choose (J + 1)] with n ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ ⟨_, h7, _⟩
  have hn : n - k * j - k = n - k * (j + 1) := by rw [Nat.sub_sub, Nat.mul_succ]
  have hN : N n - (k - 1) * j - (k - 1) = N n - (k - 1) * (j + 1) := by
    rw [Nat.sub_sub, Nat.mul_succ]
  have h8 := mean_treeCount_eq_exp H.pos (n := n - k * j) (N := N n - (k - 1) * j)
    (by rw [Nat.mul_succ] at h5; omega) (by omega) (by rw [hn, hN]; omega)
  rw [treeMu, h8, meanExt, logSum_natCast hj h7, pointsExt_natCast h1,
    edgesExt_natCast h2, hn, hN]
  have h9 : (((n - k * j).choose 2 : ℕ) : ℂ) =
      ((n - k * j : ℕ) : ℂ) * (((n - k * j : ℕ) : ℂ) - 1) / 2 := Nat.cast_choose_two ℂ _
  have h10 : (((n - k * (j + 1)).choose 2 : ℕ) : ℂ) =
      (((n - k * j : ℕ) : ℂ) - k) * (((n - k * j : ℕ) : ℂ) - k - 1) / 2 := by
    rw [Nat.cast_choose_two, ← hn, Nat.cast_sub (n := n - k * j) (by
      rw [Nat.mul_succ] at h4; omega)]
  have h11 : ((N n - (k - 1) * (j + 1) : ℕ) : ℂ) =
      ((N n - (k - 1) * j : ℕ) : ℂ) - ((k - 1 : ℕ) : ℂ) := by
    rw [← hN, Nat.cast_sub (by rw [Nat.mul_succ] at h5; omega)]
  have h12 : ∀ i : ℕ, logTerm k n j i = Complex.log (1 - ((((n - k * j).choose 2 : ℕ) : ℂ) -
      ((n - k * (j + 1)).choose 2 : ℕ)) / ((((n - k * j).choose 2 : ℕ) : ℂ) - i)) := by
    intro i
    rw [logTerm, pointsExt_natCast h1, h9, h10]
    congr 3
    ring
  simp only [h12, h9, h11]

/-! ### The relative error -/

/-- The relative error `(k-1)/N + 1/n + N/n² + N²/n³` of the approximation. -/
noncomputable def treeError (k : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) / N n + pointError N n

/-- The error is not negative. -/
theorem treeError_nonneg (k : ℕ) (N : ℕ → ℕ) (n : ℕ) : 0 ≤ treeError k N n :=
  add_nonneg (by positivity) (pointError_nonneg N n)

/-- The error of the exponent is a part of the whole error. -/
theorem pointError_le_treeError (k : ℕ) (N : ℕ → ℕ) (n : ℕ) : pointError N n ≤ treeError k N n :=
  le_add_of_nonneg_left (by positivity)

/-- The error tends to `0`. -/
theorem TreeRegime.tendsto_treeError (H : TreeRegime k N l) : Tendsto (treeError k N) l (𝓝 0) := by
  have h1 : Tendsto (fun n => ((k - 1 : ℕ) : ℝ) / N n) l (𝓝 0) := by
    by_cases hk : k - 1 = 0
    · simp only [hk, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds.div_atTop (H.edges hk)
  have h := h1.add H.tendsto_pointError
  rw [add_zero] at h
  exact h

/-- The error is bounded. -/
theorem TreeRegime.isBigO_treeError_one (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => treeError k N p.1) =O[treeDisc k N l] fun _ => (1 : ℝ) :=
  (H.tendsto_treeError.isBigO_one ℝ).comp_tendsto H.tendsto_fst

/-- A product of a fixed number of factors `1 + O(ε)` is `1 + O(ε)`. -/
theorem isBigO_prod_sub_one {ι κ : Type*} {F : Filter ι} {ε : ι → ℝ} (hε : ε =O[F] fun _ => (1 : ℝ))
    (s : Finset κ) {f : κ → ι → ℂ} (h : ∀ a ∈ s, (fun i => f a i - 1) =O[F] ε) :
    (fun i => ∏ a ∈ s, f a i - 1) =O[F] ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero ε F
  | insert a s ha ih =>
    have h1 := ih fun b hb => h b (mem_insert_of_mem hb)
    have h2 := h a (mem_insert_self a s)
    have h3 : f a =O[F] fun _ => (1 : ℝ) := by
      refine ((h2.trans hε).add (isBigO_const_const (1 : ℂ) (one_ne_zero (α := ℝ)) F)).congr_left
        fun i => ?_
      ring
    refine (((h3.mul h1).congr_right fun i => one_mul _).add h2).congr_left fun i => ?_
    rw [prod_insert ha]
    ring

/-- A product of two factors `1 + O(ε)` is `1 + O(ε)`. -/
theorem isBigO_mul_sub_one {ι : Type*} {F : Filter ι} {ε : ι → ℝ} (hε : ε =O[F] fun _ => (1 : ℝ))
    {f g : ι → ℂ} (hf : (fun i => f i - 1) =O[F] ε) (hg : (fun i => g i - 1) =O[F] ε) :
    (fun i => f i * g i - 1) =O[F] ε := by
  have h3 : f =O[F] fun _ => (1 : ℝ) := by
    refine ((hf.trans hε).add (isBigO_const_const (1 : ℂ) (one_ne_zero (α := ℝ)) F)).congr_left
      fun i => ?_
    ring
  refine (((h3.mul hg).congr_right fun i => one_mul _).add hf).congr_left fun i => ?_
  ring

/-- The error is at least of the order `1/n`. -/
theorem TreeRegime.isBigO_inv_nat (_H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => 1 / (p.1 : ℝ)) =O[treeDisc k N l] fun p => treeError k N p.1 := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
  have h1 := pointError_le_treeError k N p.1
  have h2 : 1 / (p.1 : ℝ) ≤ pointError N p.1 := by
    have h7 : 0 ≤ (N p.1 : ℝ) / (p.1 : ℝ) ^ 2 := by positivity
    have h8 : 0 ≤ (N p.1 : ℝ) ^ 2 / (p.1 : ℝ) ^ 3 := by positivity
    unfold pointError
    linarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (treeError_nonneg _ _ _)]
  linarith

/-- The factors `1 - i / (n - kz)` of the falling factorial of the number of points. -/
theorem TreeRegime.isBigO_prod_points (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => ∏ i ∈ range k, (1 - (i : ℂ) * (pointsExt k p.1 p.2)⁻¹) - 1)
      =O[treeDisc k N l] fun p => treeError k N p.1 := by
  refine isBigO_prod_sub_one H.isBigO_treeError_one _ fun i _ => ?_
  refine ((H.isBigO_inv_points.trans H.isBigO_inv_nat).const_mul_left (-(i : ℂ))).congr_left
    fun p => ?_
  ring

/-- The factors `1 - i / (N - (k-1)z)` of the falling factorial of the number of edges. -/
theorem TreeRegime.isBigO_prod_edges (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => ∏ i ∈ range (k - 1), (1 - (i : ℂ) * (edgesExt k (N p.1) p.2)⁻¹) - 1)
      =O[treeDisc k N l] fun p => treeError k N p.1 := by
  refine isBigO_prod_sub_one H.isBigO_treeError_one _ fun i hi => ?_
  have hk : k - 1 ≠ 0 := fun h => by rw [h] at hi; simp at hi
  have h1 : (fun p : ℕ × ℂ => 1 / (N p.1 : ℝ)) =O[treeDisc k N l]
      fun p => treeError k N p.1 := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
    have h2 : 1 / (N p.1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / N p.1 := by
      gcongr
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have h3 := pointError_nonneg N p.1
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (treeError_nonneg _ _ _)]
    unfold treeError
    linarith
  refine (((H.isBigO_inv_edges hk).trans h1).const_mul_left (-(i : ℂ))).congr_left
    fun p => ?_
  ring

/-- A number that is less than `n²/16` in the disc can be put in for the number of pairs of points.
-/
theorem TreeRegime.tendsto_pairDisc (H : TreeRegime k N l) {u : ℕ × ℂ → ℂ}
    (hu : ∀ᶠ p in treeDisc k N l, ‖u p‖ < (p.1 : ℝ) ^ 2 / 16) :
    Tendsto (fun p => (p, u p)) (treeDisc k N l) (pairDisc k N l) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 ?_⟩
  filter_upwards [hu, H.eventually_disc] with p h1 h2
  have := h2.1
  have h3 : u p ∈ ball (0 : ℂ) (1 / 16 / (1 / (p.1 : ℝ) ^ 2)) := by
    rw [mem_ball_zero_iff, show 1 / 16 / (1 / (p.1 : ℝ) ^ 2) = (p.1 : ℝ) ^ 2 / 16 by field_simp]
    exact h1
  exact h3

/-- The factors of the falling factorial of the number of pairs that are not edges. -/
theorem TreeRegime.isBigO_prod_pairs (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => ∏ i ∈ range (k - 1), (1 - pairShift k p.1 p.2
      (edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i))⁻¹ - 1)
        =O[treeDisc k N l] fun p => treeError k N p.1 := by
  refine isBigO_prod_sub_one H.isBigO_treeError_one _ fun i hi => ?_
  have hu : ∀ᶠ p in treeDisc k N l,
      ‖edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i‖ ≤ N p.1 * (9 / 8) + ((k - 1 : ℕ) + i) := by
    filter_upwards [H.eventually_edges] with p hp
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    rw [Complex.norm_natCast, Complex.norm_natCast]
    linarith [hp.2]
  have h1 := H.tendsto_pairDisc (u := fun p => edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i) (by
    filter_upwards [hu, H.tendsto_fst.eventually (H.eventually_edges_lt (k - 1 + i))]
      with p h2 h3
    push_cast at h3
    have : (0 : ℝ) ≤ N p.1 := Nat.cast_nonneg _
    linarith)
  have h2 := H.isBigO_inv_one_sub.comp_tendsto h1
  have h3 : (fun p : ℕ × ℂ => pairShift k p.1 p.2
      (edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i)) =O[treeDisc k N l]
        fun p => treeError k N p.1 := by
    refine (H.isBigO_inv_points.trans H.isBigO_inv_nat).add ?_
    have h4 : (fun p : ℕ × ℂ => edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i)
        =O[treeDisc k N l] fun p => (N p.1 : ℝ) * (9 / 8) + ((k - 1 : ℕ) + i) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hu] with p hp
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact hp
    refine ((h4.const_mul_left 2).mul (H.isBigO_inv_points.pow 2)).trans
      (IsBigO.of_bound (2 + ((k - 1 : ℕ) + i)) ?_)
    filter_upwards [H.tendsto_fst.eventually (H.points.eventually_ge_atTop 1)] with p hp
    have h7 : 0 ≤ (N p.1 : ℝ) / (p.1 : ℝ) ^ 2 := by positivity
    have h8 : 0 ≤ (N p.1 : ℝ) ^ 2 / (p.1 : ℝ) ^ 3 := by positivity
    have h9 : 0 ≤ 1 / (p.1 : ℝ) := by positivity
    have h10 : 1 / (p.1 : ℝ) ^ 2 ≤ 1 / p.1 := by
      apply one_div_le_one_div_of_le (by linarith)
      nlinarith
    have h11 := pointError_le_treeError k N p.1
    have hc : (0 : ℝ) ≤ (k - 1 : ℕ) + i := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (treeError_nonneg _ _ _)]
    calc ((N p.1 : ℝ) * (9 / 8) + ((k - 1 : ℕ) + i)) * (1 / (p.1 : ℝ)) ^ 2
        = 9 / 8 * (N p.1 / (p.1 : ℝ) ^ 2) + ((k - 1 : ℕ) + i) * (1 / (p.1 : ℝ) ^ 2) := by
          rw [one_div_pow]; ring
      _ ≤ 2 * pointError N p.1 + ((k - 1 : ℕ) + i) * pointError N p.1 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hc)
          · unfold pointError; linarith
          · unfold pointError; linarith
      _ = (2 + ((k - 1 : ℕ) + i)) * pointError N p.1 := by ring
      _ ≤ _ := by gcongr
  refine ((h3.mul h2).congr_right fun p => mul_one _).congr' ?_ EventuallyEq.rfl
  filter_upwards [h1.eventually H.norm_pairShift_le] with p h5
  have h6 : 1 - pairShift k p.1 p.2 (edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i) ≠ 0 :=
    fun h => by
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at h5
      norm_num at h5
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The exponential factor. -/
theorem TreeRegime.isBigO_exp_logSum (H : TreeRegime k N l) (J : ℕ) :
    (fun p : ℕ × ℂ => Complex.exp (logSum k p.1 (N p.1) J p.2 +
      2 * k * edgesExt k (N p.1) p.2 * (pointsExt k p.1 p.2)⁻¹) - 1)
        =O[treeDisc k N l] fun p => treeError k N p.1 := by
  have h1 := H.isBigO_logSum_add J
  have h2 := h1.trans_tendsto (H.tendsto_pointError.comp H.tendsto_fst)
  have h3 := (Complex.hasDerivAt_exp 0).isBigO_sub.comp_tendsto h2
  simp only [Complex.exp_zero, sub_zero] at h3
  refine (h3.trans h1).trans (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_))
  rw [one_mul, Real.norm_of_nonneg (pointError_nonneg _ _),
    Real.norm_of_nonneg (treeError_nonneg _ _ _)]
  exact pointError_le_treeError k N p.1

/-- In the disc, the mean number of isolated trees is `n m_k(2N / n)` up to the relative error. -/
theorem TreeRegime.exists_meanExt_eq (H : TreeRegime k N l) (J : ℕ) : ∃ R : ℕ × ℂ → ℂ,
    R =O[treeDisc k N l] (fun p => treeError k N p.1) ∧ ∀ᶠ p in treeDisc k N l,
      meanExt k p.1 (N p.1) J p.2 = treeMeanExt k p.1 (N p.1) p.2 * (1 + R p) := by
  have hε := H.isBigO_treeError_one
  refine ⟨_, isBigO_mul_sub_one hε (isBigO_mul_sub_one hε (isBigO_mul_sub_one hε
    H.isBigO_prod_points H.isBigO_prod_edges) H.isBigO_prod_pairs) (H.isBigO_exp_logSum J), ?_⟩
  have hq : ∀ᶠ p in treeDisc k N l, k - 1 ≠ 0 → edgesExt k (N p.1) p.2 ≠ 0 := by
    by_cases hk : k - 1 = 0
    · exact Eventually.of_forall fun p h => absurd hk h
    · filter_upwards [H.tendsto_fst.eventually ((H.edges hk).eventually_gt_atTop 0),
        H.eventually_edges] with p h1 h2 _
      rw [← norm_pos_iff]
      linarith [h2.1]
  filter_upwards [H.points_ne_zero, hq] with p hP hQ
  set P := pointsExt k p.1 p.2 with hPdef
  set Q := edgesExt k (N p.1) p.2 with hQdef
  have h1 : ∏ i ∈ range k, (P - i) = P ^ k * ∏ i ∈ range k, (1 - (i : ℂ) * P⁻¹) := by
    rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by field_simp
  have h2 : ∏ i ∈ range (k - 1), (Q - i) =
      Q ^ (k - 1) * ∏ i ∈ range (k - 1), (1 - (i : ℂ) * Q⁻¹) := by
    rw [← card_range (k - 1), ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have := hQ fun h => by rw [h] at hi; simp at hi
    field_simp
  have h3 : ∏ i ∈ range (k - 1), (P * (P - 1) / 2 - (Q - (k - 1 : ℕ) + i)) =
      (P ^ 2 / 2) ^ (k - 1) * ∏ i ∈ range (k - 1),
        (1 - pairShift k p.1 p.2 (Q - (k - 1 : ℕ) + i)) := by
    rw [← card_range (k - 1), ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => pairs_sub_eq hP
  have h4 : Complex.exp (logSum k p.1 (N p.1) J p.2) =
      Complex.exp (-(k * (2 * Q / P))) *
        Complex.exp (logSum k p.1 (N p.1) J p.2 + 2 * k * Q * P⁻¹) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [meanExt, treeMeanExt, ← hPdef, ← hQdef, h1, h2, h3, h4, prod_inv_distrib]
  set A := ∏ i ∈ range k, (1 - (i : ℂ) * P⁻¹)
  set B := ∏ i ∈ range (k - 1), (1 - (i : ℂ) * Q⁻¹)
  set D := ∏ i ∈ range (k - 1), (1 - pairShift k p.1 p.2 (Q - (k - 1 : ℕ) + i))
  set E := Complex.exp (-(k * (2 * Q / P)))
  set F := Complex.exp (logSum k p.1 (N p.1) J p.2 + 2 * k * Q * P⁻¹)
  have h5 : P ^ k * (P ^ 2 / 2)⁻¹ ^ (k - 1) * Q ^ (k - 1) = P * (2 * Q / P) ^ (k - 1) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le H.pos
    have h6 : k - 1 = e := by omega
    rw [h6, he, pow_add, pow_one, mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
    congr 2
    field_simp
  rw [add_sub_cancel]
  calc _ = (k : ℂ) ^ (k - 2) / k.factorial * (P ^ k * (P ^ 2 / 2)⁻¹ ^ (k - 1) * Q ^ (k - 1)) *
        E * (A * B * D⁻¹ * F) := by
        rw [inv_pow]; ring
    _ = _ := by rw [h5]; ring

end Erdos1960
