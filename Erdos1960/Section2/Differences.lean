module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Liouville

/-! # Section 2: functions with small finite differences

The central moments of the number of isolated trees are compared with those of the Poisson law
through the finite differences of the mean number of isolated trees, when groups of points are taken
away one after the other. This module has the calculus of these differences: they are of the order
`A η^m`, where `m` is the order of the difference, for the values at the integers of a function that
is analytic and bounded by `A` in a disc whose radius is of the order `1 / η`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric
open scoped fwdDiff

variable {ι : Type*} {l : Filter ι} {η A B : ι → ℝ} {f g : ι → ℕ → ℝ}

/-- The functions `g_i` of an integer are of the order `A_i`, and each finite difference divides the
order by `1 / η_i`: the difference of the order `m` is `O(A_i η_i^m)` at each integer. -/
def DiffOrder (l : Filter ι) (η A : ι → ℝ) (g : ι → ℕ → ℝ) : Prop :=
  ∀ m j : ℕ, (fun i => Δ_[1]^[m] (g i) j) =O[l] fun i => A i * η i ^ m

namespace DiffOrder

/-- The functions themselves are of the order `A`. -/
theorem isBigO (h : DiffOrder l η A g) (j : ℕ) : (fun i => g i j) =O[l] A := by
  simpa using h 0 j

/-- A larger bound `B` can take the place of `A`. -/
theorem mono (h : DiffOrder l η A g) (hAB : A =O[l] B) : DiffOrder l η B g := fun m j =>
  (h m j).trans (hAB.mul (isBigO_refl _ _))

/-- Functions that agree at each integer, eventually, have differences of the same order. -/
theorem congr (h : DiffOrder l η A g) (hfg : ∀ j, ∀ᶠ i in l, g i j = f i j) :
    DiffOrder l η A f := fun m j => by
  refine (h m j).congr' ?_ EventuallyEq.rfl
  have : ∀ᶠ i in l, ∀ a ∈ range (m + 1), g i (j + a • 1) = f i (j + a • 1) :=
    (eventually_all_finset _).2 fun a _ => hfg _
  filter_upwards [this] with i hi
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  exact sum_congr rfl fun a ha => by rw [hi a ha]

/-- The first difference is of the order `A η`. -/
protected theorem fwdDiff (h : DiffOrder l η A g) :
    DiffOrder l η (fun i => A i * η i) fun i => Δ_[1] (g i) := fun m j => by
  refine (h (m + 1) j).congr (fun i => ?_) fun i => ?_
  · rw [Function.iterate_succ_apply]
  · ring

/-- The bounds are the same for the values at the next integer. -/
theorem shift (h : DiffOrder l η A g) : DiffOrder l η A fun i j => g i (j + 1) := fun m j =>
  (h m (j + 1)).congr (fun i => (fwdDiff_iter_comp_add 1 (g i) 1 m j).symm) fun _ => rfl

/-- Constant functions have no differences of positive order. -/
theorem const {c : ι → ℝ} (h : c =O[l] A) : DiffOrder l η A fun i _ => c i := fun m j => by
  rcases m with _ | m
  · simpa using h
  · have : ∀ i, Δ_[1]^[m + 1] (fun _ : ℕ => c i) j = 0 := fun i => by
      rw [Function.iterate_succ_apply, fwdDiff_const]
      clear h
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply, fwdDiff_const, ih]
    simp only [this]
    exact isBigO_zero _ _

/-- The sum of two such functions. -/
theorem add (hf : DiffOrder l η A f) (hg : DiffOrder l η A g) :
    DiffOrder l η A fun i j => f i j + g i j := fun m j =>
  ((hf m j).add (hg m j)).congr (fun i => by
    have := congrFun (fwdDiff_iter_add 1 (f i) (g i) m) j
    exact this.symm) fun _ => rfl

/-- A factor that does not depend on the integer multiplies the bound. -/
theorem const_mul (hg : DiffOrder l η A g) (c : ι → ℝ) :
    DiffOrder l η (fun i => c i * A i) fun i j => c i * g i j := fun m j =>
  ((isBigO_refl c l).mul (hg m j)).congr (fun i => by
    have := congrFun (fwdDiff_iter_const_smul 1 (c i) (g i) m) j
    exact this.symm) fun i => by ring

/-- A numerical factor does not change the order. -/
theorem const_mul' (hg : DiffOrder l η A g) (c : ℝ) :
    DiffOrder l η A fun i j => c * g i j :=
  (hg.const_mul fun _ => c).mono (isBigO_const_mul_self c A l)

/-- The difference of two such functions. -/
theorem sub (hf : DiffOrder l η A f) (hg : DiffOrder l η A g) :
    DiffOrder l η A fun i j => f i j - g i j := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul' (-1))

/-- A finite sum of such functions. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ι → ℕ → ℝ}
    (h : ∀ a ∈ s, DiffOrder l η A (F a)) : DiffOrder l η A fun i j => ∑ a ∈ s, F a i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DiffOrder.const (η := η) (isBigO_zero A l)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-- The product of two functions, by Leibniz's rule. -/
theorem mul (hf : DiffOrder l η A f) (hg : DiffOrder l η B g) :
    DiffOrder l η (fun i => A i * B i) fun i j => f i j * g i j := fun m => by
  induction m generalizing A B f g with
  | zero => exact fun j => by simpa using (hf.isBigO j).mul (hg.isBigO j)
  | succ m ih =>
    intro j
    have h1 := ih hf.fwdDiff hg j
    have h2 := ih hf.shift hg.fwdDiff j
    refine ((h1.congr_right (g₂ := fun i => A i * B i * η i ^ (m + 1)) fun i => by ring).add
      (h2.congr_right (g₂ := fun i => A i * B i * η i ^ (m + 1)) fun i => by ring)).congr_left
        fun i => ?_
    rw [Function.iterate_succ_apply]
    have h3 : Δ_[1] (fun j => f i j * g i j) =
        (fun j => Δ_[1] (f i) j * g i j) + fun j => f i (j + 1) * Δ_[1] (g i) j := by
      ext a; simp only [fwdDiff, Pi.add_apply]; ring
    rw [h3, fwdDiff_iter_add]
    rfl

/-- The powers of such a function. -/
theorem pow (hg : DiffOrder l η A g) (a : ℕ) :
    DiffOrder l η (fun i => A i ^ a) fun i j => g i j ^ a := by
  induction a with
  | zero => simpa using DiffOrder.const (η := η) (isBigO_refl (fun _ : ι => (1 : ℝ)) l)
  | succ a ih => simpa only [pow_succ] using ih.mul hg

end DiffOrder

/-- The finite differences of an analytic function that is bounded by `A` in a disc, by Cauchy's
estimate of the derivative. -/
theorem norm_fwdDiff_iter_le (m : ℕ) {ρ A δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hA : ∀ z ∈ ball (0 : ℂ) ρ, ‖g z‖ ≤ A) :
    ∀ z ∈ ball (0 : ℂ) (ρ - m * (δ + 1)), ‖Δ_[1]^[m] g z‖ ≤ A / δ ^ m := by
  induction m generalizing ρ A g with
  | zero => simpa using hA
  | succ m ih =>
    have h1 : ∀ z ∈ ball (0 : ℂ) (ρ - δ), ‖deriv g z‖ ≤ A / δ := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      have hsub : closedBall z δ ⊆ ball 0 ρ := fun w hw => by
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball_zero_iff]
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          _ < ρ := by linarith
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ ?_
        fun w hw => hA w (hsub (sphere_subset_closedBall hw))
      exact (hg.mono hsub).diffContOnCl_ball subset_rfl
    have h2 : ∀ z ∈ ball (0 : ℂ) (ρ - (δ + 1)), z ∈ ball (0 : ℂ) (ρ - δ) ∧
        z + 1 ∈ ball (0 : ℂ) (ρ - δ) := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      simp only [mem_ball_zero_iff]
      refine ⟨by linarith, (norm_add_le _ _).trans_lt ?_⟩
      rw [norm_one]; linarith
    have h3 : ball (0 : ℂ) (ρ - δ) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
    have h4 : DifferentiableOn ℂ (Δ_[1] g) (ball 0 (ρ - (δ + 1))) := by
      refine DifferentiableOn.sub ?_ (hg.mono (ball_subset_ball (by linarith)))
      exact hg.comp (by fun_prop) fun z hz => h3 (h2 z hz).2
    have h5 : ∀ z ∈ ball (0 : ℂ) (ρ - (δ + 1)), ‖Δ_[1] g z‖ ≤ A / δ := fun z hz => by
      have := (convex_ball (0 : ℂ) (ρ - δ)).norm_image_sub_le_of_norm_deriv_le
        (fun w hw => (hg w (h3 hw)).differentiableAt (isOpen_ball.mem_nhds (h3 hw))) h1
        (h2 z hz).1 (h2 z hz).2
      simpa [fwdDiff] using this
    intro z hz
    rw [Function.iterate_succ_apply]
    refine (ih h4 h5 z ?_).trans_eq (by rw [pow_succ', div_div])
    convert! hz using 2
    push_cast; ring

/-- An analytic function on a disc differs from its linear part at `0` by the square of the
quotient of the radius: `|g(1) - g(0) - g'(0)| ≤ A / δ²`. -/
theorem norm_sub_sub_deriv_le {ρ A δ : ℝ} (hδ : 0 < δ) (hρ : 2 * δ + 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hA : ∀ z ∈ ball (0 : ℂ) ρ, ‖g z‖ ≤ A) :
    ‖g 1 - g 0 - deriv g 0‖ ≤ A / δ ^ 2 := by
  have key : ∀ {ρ' A' : ℝ} {h : ℂ → ℂ}, DifferentiableOn ℂ h (ball 0 ρ') →
      (∀ z ∈ ball (0 : ℂ) ρ', ‖h z‖ ≤ A') → ∀ z ∈ ball (0 : ℂ) (ρ' - δ), ‖deriv h z‖ ≤ A' / δ := by
    intro ρ' A' h hh hA' z hz
    rw [mem_ball_zero_iff] at hz
    have hsub : closedBall z δ ⊆ ball 0 ρ' := fun w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ < ρ' := by linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ ?_
      fun w hw => hA' w (hsub (sphere_subset_closedBall hw))
    exact (hh.mono hsub).diffContOnCl_ball subset_rfl
  have h1 := key hg hA
  have h2 : DifferentiableOn ℂ (deriv g) (ball 0 (ρ - δ)) :=
    (hg.deriv isOpen_ball).mono (ball_subset_ball (by linarith))
  have h3 := key h2 h1
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 (ρ - δ - δ) :=
    closedBall_subset_ball (by linarith)
  have hsub' : ball (0 : ℂ) (ρ - δ - δ) ⊆ ball 0 (ρ - δ) := ball_subset_ball (by linarith)
  have hsub'' : ball (0 : ℂ) (ρ - δ) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h4 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖deriv g z - deriv g 0‖ ≤ A / δ ^ 2 := fun z hz => by
    have := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun w hw => (h2 w (hsub' (hsub hw))).differentiableAt
        (isOpen_ball.mem_nhds (hsub' (hsub hw)))) (fun w hw => h3 w (hsub hw)) h0 hz
    refine this.trans ?_
    have hA0 : 0 ≤ A / δ / δ := (norm_nonneg _).trans (h3 0 (hsub h0))
    rw [sub_zero, pow_two, ← div_div]
    exact mul_le_of_le_one_right hA0 (by simpa using hz)
  have h5 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => g z - z * deriv g 0) (f' := fun z => deriv g z - deriv g 0) (C := A / δ ^ 2)
    (fun w hw => by
      have := ((hg w (hsub'' (hsub' (hsub hw)))).differentiableAt
        (isOpen_ball.mem_nhds (hsub'' (hsub' (hsub hw))))).hasDerivAt
      have h6 := (this.sub ((hasDerivAt_id w).mul_const (deriv g 0))).hasDerivWithinAt
        (s := closedBall (0 : ℂ) 1)
      rw [one_mul] at h6
      exact h6) h4 h0 (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1)
  have h6 : g 1 - g 0 - deriv g 0 = g 1 - 1 * deriv g 0 - (g 0 - 0 * deriv g 0) := by ring
  rw [h6]
  exact h5.trans_eq (by rw [sub_zero, norm_one, mul_one])

/-- The pairs of an index `i` and of a complex number `z` with `|z| < c / η_i`, for `i` far out in
the filter. A bound that holds eventually along this filter is uniform in `z`. -/
def discFilter (l : Filter ι) (η : ι → ℝ) (c : ℝ) : Filter (ι × ℂ) :=
  comap Prod.fst l ⊓ 𝓟 {p | p.2 ∈ ball (0 : ℂ) (c / η p.1)}

/-- A property holds eventually along the filter when, for almost all `i`, it holds in the whole
disc. -/
theorem eventually_discFilter {c : ℝ} {P : ι × ℂ → Prop} :
    (∀ᶠ p in discFilter l η c, P p) ↔ ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) (c / η i), P (i, z) := by
  rw [discFilter, eventually_inf_principal, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun i => ?_)
  constructor
  · exact fun h z hz => h (i, z) rfl hz
  · rintro h ⟨j, z⟩ rfl hz
    exact h z hz

/-- The first coordinate follows the given filter. -/
theorem tendsto_fst_discFilter {c : ℝ} : Tendsto Prod.fst (discFilter l η c) l :=
  tendsto_comap.mono_left inf_le_left

/-- The values at the integers of functions that are analytic in discs of a radius of the order
`1 / η`, and `O(A)` there, have small finite differences. -/
theorem diffOrder_of_analytic {c : ℝ} (hc : 0 < c) (hη0 : ∀ᶠ i in l, 0 < η i)
    (hη : Tendsto η l (𝓝 0)) (h : ∀ J : ℕ, ∃ G : ι → ℂ → ℂ,
      (∀ᶠ i in l, DifferentiableOn ℂ (G i) (ball 0 (c / η i))) ∧
      ((fun p => G p.1 p.2) =O[discFilter l η c] fun p => A p.1) ∧
      ∀ j ≤ J, ∀ᶠ i in l, G i j = (g i j : ℂ)) : DiffOrder l η A g := by
  intro m j
  obtain ⟨G, hG, hGA, hGg⟩ := h (j + m)
  obtain ⟨C, hC⟩ := hGA.bound
  rw [eventually_discFilter] at hC
  refine IsBigO.of_bound (C * (2 * (m + 1) / c) ^ m) ?_
  have hsmall : ∀ᶠ i in l, η i * (2 * (m + j + 1)) < c := by
    have := hη.mul_const (2 * (m + j + 1 : ℝ))
    rw [zero_mul] at this
    exact this.eventually_lt_const hc
  have hGg' : ∀ᶠ i in l, ∀ a ∈ range (m + 1), G i ((j + a : ℕ) : ℂ) = (g i (j + a) : ℂ) :=
    (eventually_all_finset _).2 fun a ha => hGg _ (by rw [mem_range] at ha; omega)
  filter_upwards [hG, hC, hη0, hsmall, hGg'] with i h1 h2 h3 h4 h5
  have hm : (0 : ℝ) < 2 * (m + 1) := by positivity
  have hδ : 0 < c / η i / (2 * (m + 1)) := by positivity
  have h6 := norm_fwdDiff_iter_le m hδ h1 h2 (j : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_natCast]
    have h7 : 2 * (m + j + 1 : ℝ) < c / η i := by rw [lt_div_iff₀ h3]; linarith
    have h8 : (m : ℝ) * (c / η i / (2 * (m + 1))) ≤ c / η i / 2 := by
      rw [div_mul_eq_div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [div_pos (div_pos hc h3) two_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have h7 : Δ_[1]^[m] (G i) (j : ℂ) = ((Δ_[1]^[m] (g i) j : ℝ) : ℂ) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    push_cast
    refine sum_congr rfl fun a ha => ?_
    have := h5 a ha
    push_cast at this
    simp only [nsmul_eq_mul, mul_one, smul_eq_mul, zsmul_eq_mul, this]
  rw [h7, Complex.norm_real] at h6
  refine h6.trans_eq ?_
  have h8 : (2 * (m + 1) / c : ℝ) ^ m * η i ^ m = ((c / η i / (2 * (m + 1))) ^ m)⁻¹ := by
    rw [← mul_pow, ← inv_pow]
    congr 1
    field_simp
  rw [norm_mul, norm_pow, Real.norm_of_nonneg h3.le, div_eq_mul_inv, ← h8]
  ring

end Erdos1960
