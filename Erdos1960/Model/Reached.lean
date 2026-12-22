module

public import Erdos1960.Model.Binomial
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Relation

/-! # The exploration of the points joined to given points

The points that are joined to a set `A` of active points by paths in a set `U` of unexplored points
are found one after another: an active point `x` is chosen, its neighbours in `U` become active, and
`x` is done. When the pairs are edges independently with the probability `p`, the number of the new
active points has a binomial distribution, as in a branching process, but with a number of
unexplored points that decreases. The law of the number of the points that are found is given by a
recursion (`exploreMean`), and it is bounded by induction with a potential: an exponential for its
tails, a linear function for its mean value, and a quadratic function for its second moment. -/

@[expose] public section

namespace Erdos1960

open Finset

/-! ### The points that are found -/

section reached

variable {V : Type*} [Fintype V] {S S' : Finset (Sym2 V)} {A U : Finset V}

open Classical in
/-- The points that are reached from the points of `A` by steps into `U` along the pairs of `S`. -/
noncomputable def reached (S : Finset (Sym2 V)) (A U : Finset V) : Finset V :=
  {v | ∃ a ∈ A, Relation.ReflTransGen (fun x y => s(x, y) ∈ S ∧ y ∈ U) a v}

/-- A point is reached when a path of such steps leads to it from a point of `A`. -/
theorem mem_reached {v : V} : v ∈ reached S A U ↔
    ∃ a ∈ A, Relation.ReflTransGen (fun x y => s(x, y) ∈ S ∧ y ∈ U) a v := by
  simp [reached]

/-- Nothing is reached from the empty set. -/
theorem reached_empty : reached S ∅ U = ∅ := by
  ext v; simp [mem_reached]

/-- The points of `A` are reached. -/
theorem subset_reached : A ⊆ reached S A U := fun a ha =>
  mem_reached.2 ⟨a, ha, Relation.ReflTransGen.refl⟩

/-- Only points of `A` and of `U` are reached. -/
theorem reached_subset [DecidableEq V] : reached S A U ⊆ A ∪ U := by
  intro v hv
  obtain ⟨a, ha, h⟩ := mem_reached.1 hv
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨w, -, hw⟩
  · exact mem_union_left _ ha
  · exact mem_union_right _ hw.2

/-- More pairs reach more points. -/
theorem reached_mono (h : S ⊆ S') : reached S A U ⊆ reached S' A U := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := mem_reached.1 hv
  exact mem_reached.2 ⟨a, ha, Relation.ReflTransGen.mono (fun x y hxy => ⟨h hxy.1, hxy.2⟩) _ _ hv⟩

/-- Only the pairs with a point of `A ∪ U` and a point of `U` matter. -/
theorem reached_congr [DecidableEq V]
    (h : ∀ y ∈ A ∪ U, ∀ u ∈ U, (s(y, u) ∈ S ↔ s(y, u) ∈ S')) : reached S A U = reached S' A U := by
  have key : ∀ {S S' : Finset (Sym2 V)}, (∀ y ∈ A ∪ U, ∀ u ∈ U, (s(y, u) ∈ S ↔ s(y, u) ∈ S')) →
      reached S A U ⊆ reached S' A U := by
    intro S S' h v hv
    obtain ⟨a, ha, hv'⟩ := mem_reached.1 hv
    refine mem_reached.2 ⟨a, ha, ?_⟩
    clear hv
    induction hv' with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      exact ih.tail ⟨(h b (reached_subset (S := S) (mem_reached.2 ⟨a, ha, hab⟩)) c hbc.2).1 hbc.1,
        hbc.2⟩
  exact (key h).antisymm (key fun y hy u hu => (h y hy u hu).symm)

/-- One step of the exploration: the active point `x` is done, and its neighbours in `U` become
active. -/
theorem reached_step [DecidableEq V] {x : V} (hx : x ∈ A) {B : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ U ∧ s(x, u) ∈ S) :
    reached S A U = insert x (reached S (A.erase x ∪ B) (U \ B)) := by
  ext v
  rw [mem_insert]
  constructor
  · intro hv
    obtain ⟨a, ha, hv'⟩ := mem_reached.1 hv
    clear hv
    induction hv' with
    | refl =>
      by_cases h : a = x
      · exact Or.inl h
      · exact Or.inr (subset_reached (mem_union_left _ (mem_erase.2 ⟨h, ha⟩)))
    | @tail b c _ hbc ih =>
      right
      by_cases hc : c ∈ B
      · exact subset_reached (mem_union_right _ hc)
      · rcases ih with rfl | ih
        · exact absurd ((hB c).2 ⟨hbc.2, hbc.1⟩) hc
        · obtain ⟨a', ha', h'⟩ := mem_reached.1 ih
          exact mem_reached.2 ⟨a', ha', h'.tail ⟨hbc.1, mem_sdiff.2 ⟨hbc.2, hc⟩⟩⟩
  · rintro (rfl | hv)
    · exact subset_reached hx
    · obtain ⟨a, ha, hv⟩ := mem_reached.1 hv
      have hv' : Relation.ReflTransGen (fun x y => s(x, y) ∈ S ∧ y ∈ U) a v :=
        Relation.ReflTransGen.mono (fun y z h => ⟨h.1, (mem_sdiff.1 h.2).1⟩) _ _ hv
      rcases mem_union.1 ha with ha | ha
      · exact mem_reached.2 ⟨a, mem_of_mem_erase ha, hv'⟩
      · obtain ⟨h1, h2⟩ := (hB a).1 ha
        exact mem_reached.2 ⟨x, hx, Relation.ReflTransGen.head ⟨h2, h1⟩ hv'⟩

/-- One step of the exploration finds the active point `x` and leaves the exploration from the other
active points and the neighbours of `x`. -/
theorem card_reached_step [DecidableEq V] (hAU : Disjoint A U) {x : V} (hx : x ∈ A) {B : Finset V}
    (hB : ∀ u, u ∈ B ↔ u ∈ U ∧ s(x, u) ∈ S) :
    #(reached S A U) = #(reached S (A.erase x ∪ B) (U \ B)) + 1 := by
  rw [reached_step hx hB, card_insert_of_notMem]
  intro h
  have hxU : x ∉ U := disjoint_left.1 hAU hx
  rcases mem_union.1 (reached_subset h) with h | h
  · rcases mem_union.1 h with h | h
    · exact (mem_erase.1 h).1 rfl
    · exact hxU ((hB x).1 h).1
  · exact hxU (mem_sdiff.1 h).1

/-- The points that are reached from points of one component belong to it. -/
theorem reached_subset_supp {n : ℕ} {S : Finset (Sym2 (Fin n))} {A U : Finset (Fin n)} {v : Fin n}
    (hA : ∀ a ∈ A, (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Reachable v a) :
    (reached S A U : Set (Fin n)) ⊆
      ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).connectedComponentMk v).supp := by
  intro w hw'
  obtain ⟨a, ha, hw⟩ := mem_reached.1 (mem_coe.1 hw')
  clear hw'
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine SimpleGraph.Reachable.symm ?_
  induction hw with
  | refl => exact hA a ha
  | @tail b c _ hbc ih =>
    by_cases h : b = c
    · exact h ▸ ih
    · refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hbc.1, h⟩

/-- The component of a point consists of the points that the exploration from this point finds. -/
theorem ncard_supp_eq_card_reached {n : ℕ} (S : Finset (Sym2 (Fin n))) (v : Fin n) :
    ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).connectedComponentMk v).supp.ncard =
      #(reached S {v} (univ.erase v)) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  refine Set.Subset.antisymm ?_ (reached_subset_supp fun a ha => by rw [mem_singleton.1 ha])
  intro w hw'
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw'
  have hw := (SimpleGraph.reachable_iff_reflTransGen _ _).1 hw'.symm
  clear hw'
  refine mem_coe.2 ?_
  induction hw with
  | refl => exact subset_reached (mem_singleton_self v)
  | @tail b c _ hbc ih =>
    by_cases hc : c = v
    · rw [hc]; exact subset_reached (mem_singleton_self v)
    · obtain ⟨a, ha, h⟩ := mem_reached.1 ih
      rw [SimpleGraph.fromEdgeSet_adj] at hbc
      exact mem_reached.2 ⟨a, ha, h.tail ⟨hbc.1, mem_erase.2 ⟨hc, mem_univ c⟩⟩⟩

end reached

/-! ### The law of the number of the points that are found -/

/-- The mean value of `g(T)`, where `T` is the number of the points that are found by the
exploration from `a` active points when there are `m` points that are active or unexplored, and the
pairs are edges independently with the probability `p`. -/
noncomputable def exploreMean (p : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, g => g 0
  | _ + 1, 0, g => g 0
  | m + 1, a + 1, g => ∑ j ∈ range (m - a + 1),
      ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
        exploreMean p m (a + j) fun t => g (t + 1)

/-- Without active points the exploration finds nothing. -/
theorem exploreMean_zero (p : ℝ) (m : ℕ) (g : ℕ → ℝ) : exploreMean p m 0 g = g 0 := by
  cases m <;> rfl

/-- One step of the exploration: an active point is replaced by its neighbours, whose number has a
binomial distribution. -/
theorem exploreMean_succ (p : ℝ) (m a : ℕ) (g : ℕ → ℝ) : exploreMean p (m + 1) (a + 1) g =
    ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
      exploreMean p m (a + j) fun t => g (t + 1) := rfl

/-- The mean value of a sum. -/
theorem exploreMean_add (p : ℝ) (m a : ℕ) (f g : ℕ → ℝ) :
    exploreMean p m a (fun t => f t + g t) = exploreMean p m a f + exploreMean p m a g := by
  induction m generalizing a f g with
  | zero => rfl
  | succ m ih =>
    cases a with
    | zero => rfl
    | succ a =>
      simp only [exploreMean_succ]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [ih, mul_add]

/-- The mean value of a multiple. -/
theorem exploreMean_const_mul (p : ℝ) (m a : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    exploreMean p m a (fun t => c * f t) = c * exploreMean p m a f := by
  induction m generalizing a f with
  | zero => rfl
  | succ m ih =>
    cases a with
    | zero => rfl
    | succ a =>
      simp only [exploreMean_succ]
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [ih]; ring

/-- The mean value of a constant. -/
theorem exploreMean_const (p : ℝ) (m a : ℕ) (c : ℝ) : exploreMean p m a (fun _ => c) = c := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    cases a with
    | zero => rfl
    | succ a =>
      simp only [exploreMean_succ, ih]
      rw [← sum_mul, sum_binomial, one_mul]

/-- The mean value of a larger function is larger. -/
theorem exploreMean_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m a : ℕ) {f g : ℕ → ℝ}
    (h : ∀ t, f t ≤ g t) : exploreMean p m a f ≤ exploreMean p m a g := by
  induction m generalizing a f g with
  | zero => exact h 0
  | succ m ih =>
    cases a with
    | zero => exact h 0
    | succ a =>
      simp only [exploreMean_succ]
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ fun t => h (t + 1)) ?_
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
        (pow_nonneg (sub_nonneg.2 hp1) _)

/-- The number of the points that are found by the exploration has the law `exploreMean`. The set
`D` of the pairs that can be edges must contain the pairs that the exploration looks at. -/
theorem binMean_card_reached {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (m : ℕ)
    {D : Finset (Sym2 V)} {A U : Finset V} (hAU : Disjoint A U) (hm : #A + #U = m)
    (hD : ∀ y ∈ A ∪ U, ∀ u ∈ U, y ≠ u → s(y, u) ∈ D) (g : ℕ → ℝ) :
    binMean p D (fun S => g #(reached S A U)) = exploreMean p m #A g := by
  induction m generalizing D A U g with
  | zero =>
    obtain rfl : A = ∅ := card_eq_zero.1 (by omega)
    simp only [reached_empty, card_empty, binMean_const, exploreMean_zero]
  | succ m ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [reached_empty, card_empty, binMean_const, exploreMean_zero]
    have hxU : x ∉ U := disjoint_left.1 hAU hx
    obtain ⟨a, ha⟩ : ∃ a, #A = a + 1 := ⟨#A - 1, by have := card_pos.2 ⟨x, hx⟩; omega⟩
    have hinj : Function.Injective fun u : V => s(x, u) := fun u v h =>
      Sym2.congr_right.1 h
    let E : Finset (Sym2 V) := U.image fun u => s(x, u)
    have hEc : #E = m - a := by rw [card_image_of_injective _ hinj]; omega
    have hE : E ⊆ D := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      exact hD x (mem_union_left _ hx) u hu fun h => hxU (h ▸ hu)
    rw [binMean_split hE, ha, exploreMean_succ, hEc]
    have key : ∀ B' ∈ E.powerset, binMean p (D \ E) (fun S => g #(reached (S ∪ B') A U)) =
        exploreMean p m (a + #B') fun t => g (t + 1) := by
      intro B' hB'
      rw [mem_powerset] at hB'
      let B : Finset V := U.filter fun u => s(x, u) ∈ B'
      have hBU : B ⊆ U := filter_subset _ _
      have hBB' : B.image (fun u => s(x, u)) = B' := by
        ext e
        simp only [mem_image, B, mem_filter]
        constructor
        · rintro ⟨u, ⟨-, h⟩, rfl⟩; exact h
        · intro he
          obtain ⟨u, hu, rfl⟩ := mem_image.1 (hB' he)
          exact ⟨u, ⟨hu, he⟩, rfl⟩
      have hBc : #B = #B' := by rw [← hBB', card_image_of_injective _ hinj]
      have hd : Disjoint (A.erase x) B :=
        disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right hBU hAU)
      have hA' : #(A.erase x ∪ B) = a + #B' := by
        rw [card_union_of_disjoint hd, card_erase_of_mem hx, ha, hBc]; rfl
      have hne : ∀ y ∈ A.erase x ∪ B ∪ U \ B, y ≠ x := by
        rintro y hy rfl
        rcases mem_union.1 hy with hy | hy
        · rcases mem_union.1 hy with hy | hy
          · exact (mem_erase.1 hy).1 rfl
          · exact hxU (hBU hy)
        · exact hxU (mem_sdiff.1 hy).1
      have hnE : ∀ y ∈ A.erase x ∪ B ∪ U \ B, ∀ u ∈ U \ B, s(y, u) ∉ E := by
        intro y hy u hu h
        obtain ⟨w, -, hw⟩ := mem_image.1 h
        rcases Sym2.eq_iff.1 hw with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hne y hy h1.symm
        · exact hne u (mem_union_right _ hu) h1.symm
      rw [← hA', ← ih (D := D \ E) (A := A.erase x ∪ B) (U := U \ B) ?_ ?_ ?_]
      · refine binMean_congr fun S hS => ?_
        have hSE : ∀ e ∈ S, e ∉ E := fun e he => (mem_sdiff.1 (hS he)).2
        rw [card_reached_step hAU hx (B := B) fun u => ?_]
        · congr 3
          refine reached_congr fun y hy u hu => ?_
          rw [mem_union]
          exact ⟨fun h => h.resolve_right fun h' => hnE y hy u hu (hB' h'), Or.inl⟩
        · simp only [B, mem_filter, mem_union]
          refine and_congr_right fun hu => ⟨Or.inr, fun h => h.resolve_left fun h' => ?_⟩
          exact hSE _ h' (mem_image_of_mem _ hu)
      · refine disjoint_union_left.2 ⟨?_, disjoint_sdiff⟩
        exact disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right sdiff_subset hAU)
      · rw [hA', card_sdiff_of_subset hBU, hBc]
        have := card_le_card hBU
        omega
      · intro y hy u hu hyu
        refine mem_sdiff.2 ⟨hD y ?_ u (mem_sdiff.1 hu).1 hyu, hnE y hy u hu⟩
        rcases mem_union.1 hy with hy | hy
        · rcases mem_union.1 hy with hy | hy
          · exact mem_union_left _ (mem_of_mem_erase hy)
          · exact mem_union_right _ (hBU hy)
        · exact mem_union_right _ (mem_sdiff.1 hy).1
    rw [sum_congr rfl fun B' hB' => by rw [key B' hB'],
      sum_powerset_apply_card (fun j => p ^ j * (1 - p) ^ (m - a - j) *
        exploreMean p m (a + j) fun t => g (t + 1)), hEc]
    exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring

/-! ### Bounds by a potential -/

section potential

variable {p : ℝ}

private theorem weight_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (u j : ℕ) :
    0 ≤ (u.choose j * p ^ j * (1 - p) ^ (u - j) : ℝ) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.2 hp1) _)

private theorem sum_weight_exp (u : ℕ) (p θ : ℝ) :
    ∑ j ∈ range (u + 1), (u.choose j * p ^ j * (1 - p) ^ (u - j)) * Real.exp (-(θ * j)) =
      (1 - p + p * Real.exp (-θ)) ^ u := by
  rw [add_comm (1 - p), add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  ring_nf

/-- The mean value of a binomial distribution. -/
theorem sum_mul_binomial (u : ℕ) (p : ℝ) :
    ∑ j ∈ range (u + 1), (u.choose j * p ^ j * (1 - p) ^ (u - j)) * (j : ℝ) = u * p := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul (R := ℝ) u)
  simp only [bernsteinPolynomial, Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at this
  rw [← this]
  exact sum_congr rfl fun j _ => by ring

/-- An exponential lower bound for the mean value of `e^{-sT}`. -/
theorem exp_le_exploreMean (hp : 0 ≤ p) (hp1 : p ≤ 1) {θ s : ℝ} {n : ℕ}
    (h : ∀ u ≤ n, Real.exp (s - θ) ≤ (1 - p + p * Real.exp (-θ)) ^ u) {m a : ℕ} (ham : a ≤ m)
    (hmn : m ≤ n + 1) {c : ℝ} (hc : 0 ≤ c) :
    c * Real.exp (-(θ * a)) ≤ exploreMean p m a fun t => c * Real.exp (-(s * t)) := by
  induction m generalizing a c with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp [exploreMean_zero]
  | succ m ih =>
    cases a with
    | zero => simp [exploreMean_zero]
    | succ a =>
      have hf : (fun t : ℕ => c * Real.exp (-(s * (t + 1 : ℕ)))) =
          fun t : ℕ => c * Real.exp (-s) * Real.exp (-(s * t)) := by
        funext t
        rw [mul_assoc, ← Real.exp_add]
        push_cast; ring_nf
      rw [exploreMean_succ, hf]
      calc c * Real.exp (-(θ * (a + 1 : ℕ)))
          = c * Real.exp (-s) * Real.exp (-(θ * a)) * Real.exp (s - θ) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            push_cast; ring_nf
        _ ≤ c * Real.exp (-s) * Real.exp (-(θ * a)) * (1 - p + p * Real.exp (-θ)) ^ (m - a) := by
            gcongr
            exact h _ (by omega)
        _ = ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
              (c * Real.exp (-s) * Real.exp (-(θ * (a + j : ℕ)))) := by
            rw [← sum_weight_exp, mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [show -(θ * (a + j : ℕ)) = -(θ * a) + -(θ * j) by push_cast; ring, Real.exp_add]
            ring
        _ ≤ _ := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp hp1 _ _)
            refine ih ?_ (by omega) (by positivity)
            have := mem_range.1 hj
            omega

/-- The mean value of `T` is at most `a / δ` when an active point has at most `1 - δ` new neighbours
in the mean. -/
theorem exploreMean_id_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (h : p * n ≤ 1 - δ) {m a : ℕ} (ham : a ≤ m) (hmn : m ≤ n) (c : ℝ) :
    exploreMean p m a (fun t => t + c) ≤ a / δ + c := by
  induction m generalizing a c with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp [exploreMean_zero]
  | succ m ih =>
    cases a with
    | zero => simp [exploreMean_zero]
    | succ a =>
      have hf : (fun t : ℕ => ((t + 1 : ℕ) : ℝ) + c) = fun t : ℕ => (t : ℝ) + (c + 1) := by
        funext t; push_cast; ring
      rw [exploreMean_succ, hf]
      calc ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
            exploreMean p m (a + j) (fun t => t + (c + 1))
          ≤ ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
            (((a + j : ℕ) : ℝ) / δ + (c + 1)) := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp hp1 _ _)
            refine ih ?_ (by omega) _
            have := mem_range.1 hj
            omega
        _ = (a / δ + (c + 1)) * ∑ j ∈ range (m - a + 1),
              ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j) : ℝ) +
            1 / δ * ∑ j ∈ range (m - a + 1),
              ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) * (j : ℝ) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            push_cast; ring
        _ = (a + (m - a : ℕ) * p + δ) / δ + c := by
            rw [sum_binomial, sum_mul_binomial]
            field_simp
            ring
        _ ≤ ((a + 1 : ℕ) : ℝ) / δ + c := by
            have h1 : ((m - a : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m - a ≤ n)
            have h2 : ((m - a : ℕ) : ℝ) * p ≤ p * n := by nlinarith
            gcongr
            push_cast
            linarith

/-- The quadratic potential: the mean value of `p T (T - 1) / 2 - (p m - 1) T` is at most `a`. -/
theorem exploreMean_sq_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {m a : ℕ} (ham : a ≤ m) (c : ℝ) :
    exploreMean p m a (fun t => p * (t * (t - 1)) / 2 - (p * m - 1) * t + c) ≤ a + c := by
  induction m generalizing a c with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp [exploreMean_zero]
  | succ m ih =>
    cases a with
    | zero => simp [exploreMean_zero]
    | succ a =>
      have hf : (fun t : ℕ => p * (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1)) / 2 -
          (p * (m + 1 : ℕ) - 1) * ((t + 1 : ℕ) : ℝ) + c) =
          fun t : ℕ => p * (t * (t - 1)) / 2 - (p * m - 1) * t + (c - (p * (m + 1) - 1)) := by
        funext t; push_cast; ring
      rw [exploreMean_succ, hf]
      calc ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
            exploreMean p m (a + j) (fun t => p * (t * (t - 1)) / 2 - (p * m - 1) * t +
              (c - (p * (m + 1) - 1)))
          ≤ ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
            (((a + j : ℕ) : ℝ) + (c - (p * (m + 1) - 1))) := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp hp1 _ _)
            refine ih ?_ _
            have := mem_range.1 hj
            omega
        _ = (a + (c - (p * (m + 1) - 1))) * ∑ j ∈ range (m - a + 1),
              ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j) : ℝ) +
            ∑ j ∈ range (m - a + 1),
              ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) * (j : ℝ) := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            push_cast; ring
        _ ≤ ((a + 1 : ℕ) : ℝ) + c := by
            rw [sum_binomial, sum_mul_binomial, Nat.cast_sub (by omega)]
            push_cast
            have : 0 ≤ p * a := by positivity
            nlinarith

/-- At least the active points are found. -/
theorem exploreMean_eq_zero {m a : ℕ} (ham : a ≤ m) {g : ℕ → ℝ} (hg : ∀ t, a ≤ t → g t = 0) :
    exploreMean p m a g = 0 := by
  induction m generalizing a g with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact hg 0 le_rfl
  | succ m ih =>
    cases a with
    | zero => rw [exploreMean_zero]; exact hg 0 le_rfl
    | succ a =>
      rw [exploreMean_succ]
      refine sum_eq_zero fun j hj => ?_
      have := mem_range.1 hj
      rw [ih (by omega) fun t ht => hg (t + 1) (by omega), mul_zero]

/-- An exponential bound for the probability that at most `l` points are found, when at least `r`
points remain unexplored in this case. -/
theorem exploreMean_le_exp (hp : 0 ≤ p) (hp1 : p ≤ 1) {θ s : ℝ} (hs : 0 ≤ s) {r : ℕ}
    (h : ∀ u, r ≤ u → (1 - p + p * Real.exp (-θ)) ^ u ≤ Real.exp (s - θ)) {m a l : ℕ}
    (ham : a ≤ m) (hl : l + r ≤ m) :
    exploreMean p m a (fun t => if t ≤ l then 1 else 0) ≤ Real.exp (s * l - θ * a) := by
  induction m generalizing a l with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp only [exploreMean_zero, zero_le, ite_true]
    refine Real.one_le_exp ?_
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    positivity
  | succ m ih =>
    cases a with
    | zero =>
      simp only [exploreMean_zero, zero_le, ite_true]
      refine Real.one_le_exp ?_
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      positivity
    | succ a =>
      by_cases hal : a + 1 ≤ l
      · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        rw [exploreMean_succ]
        simp only [Nat.add_le_add_iff_right]
        calc ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
              exploreMean p m (a + j) (fun t => if t ≤ l then 1 else 0)
            ≤ ∑ j ∈ range (m - a + 1), ((m - a).choose j * p ^ j * (1 - p) ^ (m - a - j)) *
              Real.exp (s * l - θ * (a + j : ℕ)) := by
              refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp hp1 _ _)
              refine ih ?_ (by omega)
              have := mem_range.1 hj
              omega
          _ = Real.exp (s * l - θ * a) * (1 - p + p * Real.exp (-θ)) ^ (m - a) := by
              rw [← sum_weight_exp, mul_sum]
              refine sum_congr rfl fun j _ => ?_
              rw [show s * l - θ * (a + j : ℕ) = s * l - θ * a + -(θ * j) by push_cast; ring,
                Real.exp_add]
              ring
          _ ≤ Real.exp (s * l - θ * a) * Real.exp (s - θ) := by
              gcongr
              exact h _ (by omega)
          _ = _ := by
              rw [← Real.exp_add]
              push_cast; ring_nf
      · rw [exploreMean_eq_zero ham fun t ht => ite_eq_right (by omega)]
        positivity

end potential

end Erdos1960
