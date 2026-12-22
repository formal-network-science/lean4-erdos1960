module

public import Erdos1960.Section2.Differences
public import Erdos1960.Section2.TreeRecursion
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Section 2: the mean number of isolated trees as an analytic function

When `z` isolated trees of order `k` are taken away from `Γ_{n,N}`, there remain `n - kz` points and
`N - (k - 1) z` edges. The mean number of isolated trees of order `k` in the remaining random graph
extends to an analytic function of `z`, in a disc whose radius is of the order `1 / η` with
`η = (k-1)/N + 1/n + N/n²`, and it differs there from the function `n m_k(2N / n)` of (2.22), taken
at the same arguments, by a bounded number. So its finite differences are those of (2.22) up to
smaller terms. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric
open scoped fwdDiff

/-- The scale `η = (k-1)/N + 1/n + N/n²` of the relative change of the mean number of isolated trees
of order `k` when one such tree is taken away. -/
noncomputable def treeScale (k : ℕ) (N : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) / N n + 1 / n + N n / (n : ℝ) ^ 2

/-- The number `n - kz` of the remaining points, for a complex number `z`. -/
noncomputable def pointsExt (k n : ℕ) (z : ℂ) : ℂ := n - k * z

/-- The number `N - (k-1)z` of the remaining edges, for a complex number `z`. -/
noncomputable def edgesExt (k N : ℕ) (z : ℂ) : ℂ := N - ((k - 1 : ℕ) : ℂ) * z

/-- The range of the numbers of points and edges in which the mean number of isolated trees is
approximated: `n → ∞`, `N² / n³ → 0`, and `N → ∞` for the trees that have edges. -/
structure TreeRegime (k : ℕ) (N : ℕ → ℕ) (l : Filter ℕ) : Prop where
  /-- The order of the trees is positive. -/
  pos : 1 ≤ k
  /-- The number of points tends to infinity. -/
  points : Tendsto (fun n : ℕ => (n : ℝ)) l atTop
  /-- The number of edges tends to infinity, when the trees have edges. -/
  edges : k - 1 ≠ 0 → Tendsto (fun n => (N n : ℝ)) l atTop
  /-- The number of edges is of smaller order than `n^{3/2}`. -/
  small : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) l (𝓝 0)

variable {k : ℕ} {N : ℕ → ℕ} {l : Filter ℕ}

namespace TreeRegime

/-- The number of points is positive, eventually. -/
theorem eventually_pos (H : TreeRegime k N l) : ∀ᶠ n : ℕ in l, (0 : ℝ) < n :=
  H.points.eventually_gt_atTop 0

/-- `1 / n` tends to `0`. -/
theorem tendsto_inv (H : TreeRegime k N l) : Tendsto (fun n : ℕ => 1 / (n : ℝ)) l (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp H.points

/-- `N / n²` tends to `0`. -/
theorem tendsto_div_sq (H : TreeRegime k N l) :
    Tendsto (fun n => (N n : ℝ) / (n : ℝ) ^ 2) l (𝓝 0) := by
  have h1 : Tendsto (fun n => ((N n : ℝ) / (n : ℝ) ^ 2) ^ 2) l (𝓝 0) := by
    have h2 := H.small.mul H.tendsto_inv
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    ring
  have h3 := h1.sqrt
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun n => Real.sqrt_sq (by positivity)

/-- The scale `η` tends to `0`. -/
theorem tendsto_treeScale (H : TreeRegime k N l) : Tendsto (treeScale k N) l (𝓝 0) := by
  have h1 : Tendsto (fun n => ((k - 1 : ℕ) : ℝ) / N n) l (𝓝 0) := by
    by_cases hk : k - 1 = 0
    · simp only [hk, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds.div_atTop (H.edges hk)
  have h2 := (h1.add H.tendsto_inv).add H.tendsto_div_sq
  rw [add_zero, add_zero] at h2
  exact h2

/-- The scale `η` is positive. -/
theorem eventually_treeScale_pos (H : TreeRegime k N l) : ∀ᶠ n in l, 0 < treeScale k N n := by
  filter_upwards [H.eventually_pos] with n hn
  have : 0 < 1 / (n : ℝ) := by positivity
  unfold treeScale
  positivity

end TreeRegime

/-- The numbers `n` of points with the complex numbers `z` of a disc of the radius `1 / (8kη)`. -/
noncomputable def treeDisc (k : ℕ) (N : ℕ → ℕ) (l : Filter ℕ) : Filter (ℕ × ℂ) :=
  discFilter l (treeScale k N) (1 / (8 * k))

/-- In the disc, `kz`, `(k-1)z` and `zN/n` are small against `n`, `N` and `n`. -/
theorem TreeRegime.eventually_disc (H : TreeRegime k N l) : ∀ᶠ p in treeDisc k N l,
    (0 : ℝ) < p.1 ∧ k * ‖p.2‖ ≤ p.1 / 8 ∧ ((k - 1 : ℕ) : ℝ) * ‖p.2‖ ≤ N p.1 / 8 ∧
      ‖p.2‖ * N p.1 ≤ (p.1 : ℝ) ^ 2 / 8 := by
  rw [treeDisc, eventually_discFilter]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast H.pos
  have hN : ∀ᶠ n in l, k - 1 ≠ 0 → (0 : ℝ) < N n := by
    by_cases hk : k - 1 = 0
    · exact Eventually.of_forall fun n h => absurd hk h
    · filter_upwards [(H.edges hk).eventually_gt_atTop 0] with n hn _ using hn
  filter_upwards [H.eventually_pos, H.eventually_treeScale_pos, hN] with n hn hs hN z hz
  rw [mem_ball_zero_iff, lt_div_iff₀ hs, treeScale] at hz
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have ha : 0 ≤ ‖z‖ * (((k - 1 : ℕ) : ℝ) / N n) := by positivity
  have hb : 0 ≤ ‖z‖ * (1 / n) := by positivity
  have hc : 0 ≤ ‖z‖ * (N n / (n : ℝ) ^ 2) := by positivity
  have hz' : ‖z‖ * (((k - 1 : ℕ) : ℝ) / N n) + ‖z‖ * (1 / n) + ‖z‖ * (N n / (n : ℝ) ^ 2) <
      1 / (8 * k) := by linarith
  have h8 : (1 : ℝ) / (8 * k) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le <;> linarith
  refine ⟨hn, ?_, ?_, ?_⟩
  · have h1 : ‖z‖ * (1 / n) ≤ 1 / (8 * k) := by linarith
    rw [mul_one_div, div_le_div_iff₀ hn (by positivity)] at h1
    linarith
  · by_cases hk1 : k - 1 = 0
    · rw [hk1]; simp; positivity
    · have hN := hN hk1
      have h1 : ‖z‖ * (((k - 1 : ℕ) : ℝ) / N n) ≤ 1 / 8 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hN] at h1
      linarith
  · have h1 : ‖z‖ * (N n / (n : ℝ) ^ 2) ≤ 1 / 8 := by linarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
    linarith

/-- The number of points follows the given filter. -/
theorem TreeRegime.tendsto_fst (_H : TreeRegime k N l) : Tendsto Prod.fst (treeDisc k N l) l :=
  tendsto_fst_discFilter

/-- In the disc, the number of points is between `n / 2` and `2n`. -/
theorem TreeRegime.eventually_points (H : TreeRegime k N l) : ∀ᶠ p in treeDisc k N l,
    (p.1 : ℝ) * (7 / 8) ≤ ‖pointsExt k p.1 p.2‖ ∧
      ‖pointsExt k p.1 p.2‖ ≤ p.1 * (9 / 8) := by
  filter_upwards [H.eventually_disc] with p ⟨h1, h2, _, _⟩
  have h3 : ‖(k : ℂ) * p.2‖ = k * ‖p.2‖ := by rw [norm_mul, Complex.norm_natCast]
  have h4 : ‖(p.1 : ℂ)‖ = p.1 := Complex.norm_natCast _
  constructor
  · have := norm_sub_norm_le (p.1 : ℂ) (k * p.2)
    rw [h3, h4] at this
    unfold pointsExt
    linarith
  · have := norm_sub_le (p.1 : ℂ) (k * p.2)
    rw [h3, h4] at this
    unfold pointsExt
    linarith

/-- In the disc, the number of edges is between `N / 2` and `2N`. -/
theorem TreeRegime.eventually_edges (H : TreeRegime k N l) : ∀ᶠ p in treeDisc k N l,
    (N p.1 : ℝ) * (7 / 8) ≤ ‖edgesExt k (N p.1) p.2‖ ∧
      ‖edgesExt k (N p.1) p.2‖ ≤ N p.1 * (9 / 8) := by
  filter_upwards [H.eventually_disc] with p ⟨h1, _, h2, _⟩
  have h3 : ‖((k - 1 : ℕ) : ℂ) * p.2‖ = ((k - 1 : ℕ) : ℝ) * ‖p.2‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have h4 : ‖(N p.1 : ℂ)‖ = N p.1 := Complex.norm_natCast _
  constructor
  · have := norm_sub_norm_le (N p.1 : ℂ) (((k - 1 : ℕ) : ℂ) * p.2)
    rw [h3, h4] at this
    unfold edgesExt
    linarith
  · have := norm_sub_le (N p.1 : ℂ) (((k - 1 : ℕ) : ℂ) * p.2)
    rw [h3, h4] at this
    unfold edgesExt
    linarith

/-- In the disc, the number of points is not `0`. -/
theorem TreeRegime.points_ne_zero (H : TreeRegime k N l) :
    ∀ᶠ p in treeDisc k N l, pointsExt k p.1 p.2 ≠ 0 := by
  filter_upwards [H.eventually_disc, H.eventually_points] with p h1 h2
  rw [← norm_pos_iff]
  linarith [h1.1, h2.1]

/-- In the disc, the inverse of the number of points is `O(1/n)`. -/
theorem TreeRegime.isBigO_inv_points (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => (pointsExt k p.1 p.2)⁻¹) =O[treeDisc k N l]
      fun p => 1 / (p.1 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [H.eventually_disc, H.eventually_points] with p h1 h2
  have hn := h1.1
  rw [norm_inv, Real.norm_of_nonneg (by positivity), inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by linarith) hn]
  linarith

/-- In the disc, the number of points is `O(n)`. -/
theorem TreeRegime.isBigO_points (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => pointsExt k p.1 p.2) =O[treeDisc k N l] fun p => (p.1 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [H.eventually_disc, H.eventually_points] with p h1 h2
  rw [Real.norm_of_nonneg h1.1.le]
  linarith [h1.1]

/-- In the disc, the number of edges is `O(N)`. -/
theorem TreeRegime.isBigO_edges (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => edgesExt k (N p.1) p.2) =O[treeDisc k N l] fun p => (N p.1 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [H.eventually_edges] with p h2
  have : (0 : ℝ) ≤ N p.1 := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg this]
  linarith

/-- In the disc, the inverse of the number of edges is `O(1/N)`. -/
theorem TreeRegime.isBigO_inv_edges (H : TreeRegime k N l) (hk : k - 1 ≠ 0) :
    (fun p : ℕ × ℂ => (edgesExt k (N p.1) p.2)⁻¹) =O[treeDisc k N l]
      fun p => 1 / (N p.1 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [H.tendsto_fst.eventually ((H.edges hk).eventually_gt_atTop 0),
    H.eventually_edges] with p hn h2
  rw [norm_inv, Real.norm_of_nonneg (by positivity), inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by linarith) hn]
  linarith

/-! ### The logarithms -/

/-- The logarithm of `(b - u) / (a - u)`, where `a` and `b` are the numbers of pairs of `n - kz`
points and of `n - kz - k` points. -/
noncomputable def logTerm (k n : ℕ) (z u : ℂ) : ℂ :=
  Complex.log (1 - (k * pointsExt k n z - k * (k + 1) / 2) /
    (pointsExt k n z * (pointsExt k n z - 1) / 2 - u))

/-- The points of the disc with the complex numbers `u` of modulus less than `n² / 16`. -/
noncomputable def pairDisc (k : ℕ) (N : ℕ → ℕ) (l : Filter ℕ) : Filter ((ℕ × ℂ) × ℂ) :=
  discFilter (treeDisc k N l) (fun p => 1 / (p.1 : ℝ) ^ 2) (1 / 16)

/-- The first coordinate stays in the disc of the numbers of trees. -/
theorem tendsto_fst_pairDisc : Tendsto Prod.fst (pairDisc k N l) (treeDisc k N l) :=
  tendsto_fst_discFilter

/-- The second coordinate is less than `n² / 16`. -/
theorem TreeRegime.eventually_pairDisc (H : TreeRegime k N l) : ∀ᶠ x in pairDisc k N l,
    ‖x.2‖ < (x.1.1 : ℝ) ^ 2 / 16 := by
  rw [pairDisc, eventually_discFilter]
  filter_upwards [H.eventually_disc] with p hp u hu
  rw [mem_ball_zero_iff] at hu
  have := hp.1
  rwa [div_div_eq_mul_div, div_one, one_div_mul_eq_div] at hu

/-- The quantity `x = 1/p + 2u/p²`, where `p = n - kz`: the number `p(p-1)/2 - u` is
`(p²/2)(1 - x)`. -/
noncomputable def pairShift (k n : ℕ) (z u : ℂ) : ℂ :=
  (pointsExt k n z)⁻¹ + 2 * u * (pointsExt k n z)⁻¹ ^ 2

/-- The relative change of the number of pairs of points is at most `1/2`. -/
theorem TreeRegime.norm_pairShift_le (H : TreeRegime k N l) : ∀ᶠ x in pairDisc k N l,
    ‖pairShift k x.1.1 x.1.2 x.2‖ ≤ 1 / 2 := by
  have hn : ∀ᶠ x in pairDisc k N l, (16 : ℝ) ≤ x.1.1 :=
    (H.tendsto_fst.comp tendsto_fst_pairDisc).eventually (H.points.eventually_ge_atTop 16)
  filter_upwards [hn, H.eventually_pairDisc, tendsto_fst_pairDisc.eventually H.eventually_points]
    with x h1 h2 h3
  have h4 : ‖(pointsExt k x.1.1 x.1.2)⁻¹‖ ≤ 8 / (7 * x.1.1) := by
    rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h5 : ‖(pointsExt k x.1.1 x.1.2)⁻¹‖ ^ 2 ≤ (8 / (7 * x.1.1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h4 2
  have h6 : (8 : ℝ) / (7 * x.1.1) ≤ 1 / 14 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpos : (0 : ℝ) < x.1.1 := by linarith
  calc ‖pairShift k x.1.1 x.1.2 x.2‖
      ≤ ‖(pointsExt k x.1.1 x.1.2)⁻¹‖ +
          2 * ‖x.2‖ * ‖(pointsExt k x.1.1 x.1.2)⁻¹‖ ^ 2 := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    _ ≤ 1 / 14 + 2 * ((x.1.1 : ℝ) ^ 2 / 16) * (8 / (7 * x.1.1)) ^ 2 := by
        gcongr
        exact h4.trans h6
    _ = 1 / 14 + 8 / 49 := by field_simp; norm_num
    _ ≤ 1 / 2 := by norm_num

/-- The number of pairs of points without `u` of them, as the main term `n²/2` with a factor. -/
theorem pairs_sub_eq {k n : ℕ} {z u : ℂ} (h : pointsExt k n z ≠ 0) :
    pointsExt k n z * (pointsExt k n z - 1) / 2 - u =
      pointsExt k n z ^ 2 / 2 * (1 - pairShift k n z u) := by
  unfold pairShift
  field_simp
  ring

/-- The factor of the number of pairs of points is bounded from below. -/
theorem TreeRegime.isBigO_inv_one_sub (H : TreeRegime k N l) :
    (fun x : (ℕ × ℂ) × ℂ => (1 - pairShift k x.1.1 x.1.2 x.2)⁻¹) =O[pairDisc k N l]
      fun _ => (1 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [H.norm_pairShift_le] with x h1
  have h2 := norm_sub_norm_le (1 : ℂ) (pairShift k x.1.1 x.1.2 x.2)
  rw [norm_one] at h2
  rw [norm_inv, norm_one, mul_one, inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

/-- `(kp - k(k+1)/2) / (p(p-1)/2 - u) = 2k/p + O(1/n² + |u|/n³)`. -/
theorem TreeRegime.isBigO_quotient_sub (H : TreeRegime k N l) :
    (fun x : (ℕ × ℂ) × ℂ => (k * pointsExt k x.1.1 x.1.2 - k * (k + 1) / 2) /
      (pointsExt k x.1.1 x.1.2 * (pointsExt k x.1.1 x.1.2 - 1) / 2 - x.2) -
        2 * k * (pointsExt k x.1.1 x.1.2)⁻¹) =O[pairDisc k N l]
      fun x => 1 / (x.1.1 : ℝ) ^ 2 + ‖x.2‖ / (x.1.1 : ℝ) ^ 3 := by
  have hP := H.isBigO_inv_points.comp_tendsto tendsto_fst_pairDisc
  have h1 : (fun x : (ℕ × ℂ) × ℂ => pairShift k x.1.1 x.1.2 x.2 -
      (k + 1) / 2 * (pointsExt k x.1.1 x.1.2)⁻¹) =O[pairDisc k N l]
        fun x => 1 / (x.1.1 : ℝ) + ‖x.2‖ / (x.1.1 : ℝ) ^ 2 := by
    have h2 : (fun x : (ℕ × ℂ) × ℂ => (1 - (k + 1) / 2 : ℂ) *
        (pointsExt k x.1.1 x.1.2)⁻¹) =O[pairDisc k N l]
          fun x => 1 / (x.1.1 : ℝ) + ‖x.2‖ / (x.1.1 : ℝ) ^ 2 := by
      refine (hP.const_mul_left _).trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
      have h3 : 0 ≤ ‖x.2‖ / (x.1.1 : ℝ) ^ 2 := by positivity
      simp only [Function.comp_apply]
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      linarith
    have h4 : (fun x : (ℕ × ℂ) × ℂ => 2 * x.2 * (pointsExt k x.1.1 x.1.2)⁻¹ ^ 2)
        =O[pairDisc k N l] fun x => 1 / (x.1.1 : ℝ) + ‖x.2‖ / (x.1.1 : ℝ) ^ 2 := by
      have h5 := ((isBigO_refl (fun x : (ℕ × ℂ) × ℂ => x.2)
        (pairDisc k N l)).norm_right.const_mul_left 2).mul (hP.pow 2)
      refine h5.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
      have h3 : 0 ≤ 1 / (x.1.1 : ℝ) := by positivity
      simp only [Function.comp_apply]
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        one_div_pow, mul_one_div]
      linarith
    refine (h2.add h4).congr_left fun x => ?_
    unfold pairShift
    ring
  have h6 := ((hP.const_mul_left (2 * k : ℂ)).mul H.isBigO_inv_one_sub).mul h1
  refine h6.congr' ?_ ?_
  · filter_upwards [tendsto_fst_pairDisc.eventually H.points_ne_zero, H.norm_pairShift_le]
      with x h7 h8
    have h9 : 1 - pairShift k x.1.1 x.1.2 x.2 ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at h8
      norm_num at h8
    rw [pairs_sub_eq h7]
    simp only [Function.comp_apply]
    field_simp
    ring
  · refine Eventually.of_forall fun x => ?_
    simp only [Function.comp_apply]
    ring

/-- The part of the pairs of points that meet a given tree is `O(1/n)`. -/
theorem TreeRegime.isBigO_quotient (H : TreeRegime k N l) :
    (fun x : (ℕ × ℂ) × ℂ => (k * pointsExt k x.1.1 x.1.2 - k * (k + 1) / 2) /
      (pointsExt k x.1.1 x.1.2 * (pointsExt k x.1.1 x.1.2 - 1) / 2 - x.2))
        =O[pairDisc k N l] fun x => 1 / (x.1.1 : ℝ) := by
  have hP := H.isBigO_inv_points.comp_tendsto tendsto_fst_pairDisc
  have h1 : (fun x : (ℕ × ℂ) × ℂ => 1 / (x.1.1 : ℝ) ^ 2 + ‖x.2‖ / (x.1.1 : ℝ) ^ 3)
      =O[pairDisc k N l] fun x => 1 / (x.1.1 : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [H.eventually_pairDisc, (H.tendsto_fst.comp tendsto_fst_pairDisc).eventually
      (H.points.eventually_ge_atTop 1)] with x h2 h3
    simp only [Function.comp_apply] at h3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h4 : 1 / (x.1.1 : ℝ) ^ 2 ≤ 1 / x.1.1 := by
      apply one_div_le_one_div_of_le (by linarith)
      nlinarith
    have h5 : ‖x.2‖ / (x.1.1 : ℝ) ^ 3 ≤ 1 / x.1.1 := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have : ‖x.2‖ ≤ (x.1.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x.1.1 : ℝ)]
      nlinarith
    linarith
  refine ((H.isBigO_quotient_sub.trans h1).add (hP.const_mul_left (2 * k : ℂ))).congr_left
    fun x => ?_
  simp only [Function.comp_apply]
  ring

/-- The part of the pairs of points that meet a given tree tends to `0`. -/
theorem TreeRegime.tendsto_quotient (H : TreeRegime k N l) :
    Tendsto (fun x : (ℕ × ℂ) × ℂ => (k * pointsExt k x.1.1 x.1.2 - k * (k + 1) / 2) /
      (pointsExt k x.1.1 x.1.2 * (pointsExt k x.1.1 x.1.2 - 1) / 2 - x.2))
        (pairDisc k N l) (𝓝 0) :=
  H.isBigO_quotient.trans_tendsto
    (H.tendsto_inv.comp (H.tendsto_fst.comp tendsto_fst_pairDisc))

/-- `log ((b - u) / (a - u)) = -2k/p + O(1/n² + |u|/n³)`, uniformly in the disc. -/
theorem TreeRegime.isBigO_logTerm_add (H : TreeRegime k N l) :
    (fun x : (ℕ × ℂ) × ℂ => logTerm k x.1.1 x.1.2 x.2 +
        2 * k * (pointsExt k x.1.1 x.1.2)⁻¹) =O[pairDisc k N l]
      fun x => 1 / (x.1.1 : ℝ) ^ 2 + ‖x.2‖ / (x.1.1 : ℝ) ^ 3 := by
  have h1 := Complex.log_sub_self_isBigO.comp_tendsto (by simpa using H.tendsto_quotient.neg)
  have h2 := h1.trans ((H.isBigO_quotient.neg_left).pow 2)
  have h3 : (fun x : (ℕ × ℂ) × ℂ => (1 / (x.1.1 : ℝ)) ^ 2) =O[pairDisc k N l]
      fun x => 1 / (x.1.1 : ℝ) ^ 2 + ‖x.2‖ / (x.1.1 : ℝ) ^ 3 := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    have h3 : 0 ≤ ‖x.2‖ / (x.1.1 : ℝ) ^ 3 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_div_pow]
    linarith
  refine ((h2.trans h3).sub H.isBigO_quotient_sub).congr_left fun x => ?_
  simp only [Function.comp_apply, logTerm, sub_eq_add_neg]
  ring

/-- Each logarithm is `O(1/n)`. -/
theorem TreeRegime.isBigO_logTerm (H : TreeRegime k N l) :
    (fun x : (ℕ × ℂ) × ℂ => logTerm k x.1.1 x.1.2 x.2) =O[pairDisc k N l]
      fun x => 1 / (x.1.1 : ℝ) := by
  have h1 := Complex.log_sub_self_isBigO.comp_tendsto (by simpa using H.tendsto_quotient.neg)
  have h2 : (fun z : ℂ => Complex.log (1 + z)) =O[𝓝 0] fun z => z := by
    have h3 : (fun z : ℂ => z ^ 2) =O[𝓝 0] fun z => z := by
      have := ((continuous_id (X := ℂ)).tendsto 0).isBigO_one ℂ |>.mul
        (isBigO_refl (fun z : ℂ => z) (𝓝 0))
      simpa [pow_two] using this
    refine ((Complex.log_sub_self_isBigO.trans h3).add (isBigO_refl _ _)).congr_left fun z => ?_
    ring
  have h4 := h2.comp_tendsto (by simpa using H.tendsto_quotient.neg)
  refine (h4.trans H.isBigO_quotient.neg_left).congr_left fun x => ?_
  simp only [Function.comp_apply, logTerm, sub_eq_add_neg]

/-- In the disc, the argument of the logarithm is close to `1`. -/
theorem TreeRegime.eventually_slitPlane (H : TreeRegime k N l) : ∀ᶠ x in pairDisc k N l,
    pointsExt k x.1.1 x.1.2 * (pointsExt k x.1.1 x.1.2 - 1) / 2 - x.2 ≠ 0 ∧
      1 - (k * pointsExt k x.1.1 x.1.2 - k * (k + 1) / 2) /
        (pointsExt k x.1.1 x.1.2 * (pointsExt k x.1.1 x.1.2 - 1) / 2 - x.2) ∈
          Complex.slitPlane := by
  filter_upwards [tendsto_fst_pairDisc.eventually H.points_ne_zero, H.norm_pairShift_le,
    H.tendsto_quotient.eventually (ball_mem_nhds 0 one_pos)] with x h7 h8 h9
  constructor
  · have h9 : 1 - pairShift k x.1.1 x.1.2 x.2 ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at h8
      norm_num at h8
    rw [pairs_sub_eq h7]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 h7) two_ne_zero) h9
  · rw [sub_eq_add_neg]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg]
    simpa using h9

end Erdos1960
