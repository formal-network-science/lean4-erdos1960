module

public import Erdos1960.Section8.Joined
public import Erdos1960.Section8.LargeTrees
public import Erdos1960.Section8.NewEdges
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 8: six joined groups of points just above `n/2`

At `N = n/2` there are, with a probability as close to `1` as we wish, six isolated trees of order
at least `δ n^{2/3}`, if `δ` is small. Among the next `ω_n n^{2/3}` edges there are, with
probability tending to `1`, edges between any two of these trees. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {N : ℕ → ℕ}

/-- Six disjoint connected groups of at least `m` points, `A 0, A 1, A 2` and `B 0, B 1, B 2`, with
an edge between `A i` and `B j` for the first `t` of the nine pairs `(i, j)`. -/
private structure JoinedUpTo {n : ℕ} (m t : ℕ) (G : SimpleGraph (Fin n))
    (A B : Fin 3 → Set (Fin n)) : Prop where
  connected_left : ∀ i, (G.induce (A i)).Connected
  connected_right : ∀ i, (G.induce (B i)).Connected
  disjoint_left : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  disjoint_right : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  disjoint : ∀ i j, Disjoint (A i) (B j)
  card_left : ∀ i, m ≤ (A i).ncard
  card_right : ∀ i, m ≤ (B i).ncard
  adj : ∀ i j : Fin 3, 3 * i.val + j.val < t → ∃ a ∈ A i, ∃ b ∈ B j, G.Adj a b

/-- More edges do not separate the groups. -/
private theorem JoinedUpTo.mono {n m t : ℕ} {G H : SimpleGraph (Fin n)} {A B : Fin 3 → Set (Fin n)}
    (h : JoinedUpTo m t G A B) (hGH : G ≤ H) : JoinedUpTo m t H A B where
  connected_left i := (h.connected_left i).mono (SimpleGraph.comap_monotone _ hGH)
  connected_right i := (h.connected_right i).mono (SimpleGraph.comap_monotone _ hGH)
  disjoint_left := h.disjoint_left
  disjoint_right := h.disjoint_right
  disjoint := h.disjoint
  card_left := h.card_left
  card_right := h.card_right
  adj i j hij := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.adj i j hij
    exact ⟨a, ha, b, hb, hGH hab⟩

/-- An edge between the groups of the next pair. -/
private theorem JoinedUpTo.succ {n m t : ℕ} {G : SimpleGraph (Fin n)} {A B : Fin 3 → Set (Fin n)}
    (h : JoinedUpTo m t G A B) {i j : Fin 3} (hij : 3 * i.val + j.val = t) {a b : Fin n}
    (ha : a ∈ A i) (hb : b ∈ B j) (hab : G.Adj a b) : JoinedUpTo m (t + 1) G A B where
  __ := h
  adj i' j' h' := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | h'
    · exact h.adj i' j' h'
    · obtain rfl : i' = i := by omega
      obtain rfl : j' = j := by omega
      exact ⟨a, ha, b, hb, hab⟩

/-- Six isolated trees of order at least `m` are six connected groups of points. -/
private theorem exists_joinedUpTo_zero {n m : ℕ} {G : SimpleGraph (Fin n)}
    (h : 6 ≤ treeCountFrom m G) : ∃ A B, JoinedUpTo m 0 G A B := by
  classical
  rw [treeCountFrom, Set.ncard_eq_toFinset_card'] at h
  set T := {C : G.ConnectedComponent | m ≤ C.supp.ncard ∧ (G.induce C.supp).IsTree}.toFinset
    with hT
  obtain ⟨f⟩ : Nonempty (Fin 3 ⊕ Fin 3 ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hf : ∀ x, m ≤ (f x).1.supp.ncard := fun x => by
    have h1 : ∀ C ∈ T, m ≤ C.supp.ncard := fun C hC => by
      rw [hT, Set.mem_toFinset] at hC
      exact hC.1
    exact h1 _ (f x).2
  have hd : ∀ x y, x ≠ y → Disjoint (f x).1.supp (f y).1.supp := fun x y hxy =>
    G.pairwise_disjoint_supp_connectedComponent fun h => hxy (f.injective (Subtype.ext h))
  exact ⟨fun i => (f (.inl i)).1.supp, fun i => (f (.inr i)).1.supp,
    fun i => (f (.inl i)).1.connected_toSimpleGraph,
    fun i => (f (.inr i)).1.connected_toSimpleGraph,
    fun i j hij => hd _ _ (by simpa using hij), fun i j hij => hd _ _ (by simpa using hij),
    fun i j => hd _ _ (by simp), fun i => hf _, fun i => hf _, fun i j h => absurd h (by omega)⟩

/-- Among the next `s` edges there is an edge between two groups of at least `m` points each, with
probability at least `1 - e^{-s m² / binom(n, 2)}`. -/
private theorem prob_joinedUpTo_succ {n N s m t : ℕ} (hN : N + s ≤ n.choose 2) (ht : t < 9) :
    (1 - Real.exp (-(s * m ^ 2 / n.choose 2 : ℝ))) *
        prob n N (fun G => ∃ A B, JoinedUpTo m t G A B) ≤
      prob n (N + s) fun G => ∃ A B, JoinedUpTo m (t + 1) G A B := by
  classical
  set q := Real.exp (-(s * m ^ 2 / n.choose 2 : ℝ)) with hq
  rw [← process hN, probOrder_two_steps (Nat.le_add_right N s) hN
    (fun _ H => ∃ A B, JoinedUpTo m (t + 1) H A B), prob_eq_mean, ← mean_const_mul,
    Nat.add_sub_cancel_left]
  refine mean_mono fun G hG => ?_
  split_ifs with h
  swap
  · rw [mul_zero]; exact probNew_nonneg _ _ _
  obtain ⟨A, B, h⟩ := h
  rw [mul_one]
  have hs : s ≤ (newPairs G).card := by rw [card_newPairs hG]; omega
  suffices hfail : probNew s G (fun S => ¬ ∃ A B, JoinedUpTo m (t + 1)
      (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) A B) ≤ q by
    rw [probNew_not hs] at hfail
    linarith
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, 3 * i.val + j.val = t :=
    ⟨⟨t / 3, by omega⟩, ⟨t % 3, by omega⟩, by simp only; omega⟩
  have hd : Disjoint (A i).toFinset (B j).toFinset := Set.disjoint_toFinset.2 (h.disjoint i j)
  have hcard : (m ^ 2 : ℝ) ≤ (between (A i).toFinset (B j).toFinset).card := by
    rw [card_between hd, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card', pow_two]
    exact_mod_cast Nat.mul_le_mul (h.card_left i) (h.card_right j)
  -- either there is an edge between the two groups, or all the pairs between them are new
  by_cases hold : ∃ a ∈ A i, ∃ b ∈ B j, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := hold
    refine le_trans (le_of_eq ?_) (Real.exp_nonneg _)
    have : ∀ S : Finset (Sym2 (Fin n)), ∃ A B, JoinedUpTo m (t + 1)
        (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) A B := fun S =>
      ⟨A, B, (h.succ hij ha hb hab).mono le_sup_left⟩
    rw [probNew_eq]
    simp [this]
  · have hP : between (A i).toFinset (B j).toFinset ⊆ newPairs G := by
      intro e he
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_between.1 he
      rw [mem_newPairs, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
      refine ⟨?_, fun hab => hold ⟨a, Set.mem_toFinset.1 ha, b, Set.mem_toFinset.1 hb, hab⟩⟩
      rintro rfl
      exact Finset.disjoint_left.1 hd ha hb
    refine (probNew_mono fun S _ hS hn => ?_).trans ((probNew_disjoint_le hP s).trans ?_)
    · rw [Finset.disjoint_left]
      intro e heS he
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_between.1 he
      refine hn ⟨A, B, (h.mono le_sup_left).succ hij (Set.mem_toFinset.1 ha)
        (Set.mem_toFinset.1 hb) (Or.inr ?_)⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨heS, ?_⟩
      rintro rfl
      exact Finset.disjoint_left.1 hd ha hb
    · rw [hq]
      gcongr

/-- When there are six isolated trees of order at least `m`, the next `9 s` edges join them with
probability at least `(1 - e^{-s m² / binom(n, 2)})^9`. -/
private theorem prob_isJoined_ge {n N s m : ℕ} (hN : N + 9 * s ≤ n.choose 2) :
    (1 - Real.exp (-(s * m ^ 2 / n.choose 2 : ℝ))) ^ 9 *
        prob n N (fun G => 6 ≤ treeCountFrom m G) ≤
      prob n (N + 9 * s) fun G => ∃ A B : Fin 3 → Set (Fin n), IsJoined G A B := by
  set p := 1 - Real.exp (-(s * m ^ 2 / n.choose 2 : ℝ)) with hp
  have hp0 : 0 ≤ p := by
    rw [hp, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
  have key : ∀ t ≤ 9, p ^ t * prob n N (fun G => 6 ≤ treeCountFrom m G) ≤
      prob n (N + t * s) fun G => ∃ A B, JoinedUpTo m t G A B := by
    intro t ht
    induction t with
    | zero =>
      simpa using prob_mono fun G _ h => exists_joinedUpTo_zero h
    | succ t ih =>
      have h1 := ih (by omega)
      have hts : (t + 1) * s ≤ 9 * s := Nat.mul_le_mul_right _ ht
      have h2 := prob_joinedUpTo_succ (n := n) (N := N + t * s) (s := s) (m := m) (t := t)
        (by rw [add_assoc, ← Nat.succ_mul]; exact (Nat.add_le_add_left hts N).trans hN) ht
      rw [add_assoc, ← Nat.succ_mul] at h2
      calc p ^ (t + 1) * prob n N (fun G => 6 ≤ treeCountFrom m G)
          = p * (p ^ t * prob n N (fun G => 6 ≤ treeCountFrom m G)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 hp0).trans h2
  refine (key 9 le_rfl).trans (prob_mono fun G _ => ?_)
  rintro ⟨A, B, h⟩
  exact ⟨A, B, h.connected_left, h.connected_right, h.disjoint_left, h.disjoint_right, h.disjoint,
    fun i j => h.adj i j (by omega)⟩

/-- The number `N(n)` of edges is at most the number of pairs, when `N(n) = n/2 + O(n^{2/3})`. -/
private theorem admissible_of_isBigO
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    Admissible N := by
  obtain ⟨C, hC, h⟩ := hN.exists_pos
  filter_upwards [h.bound, eventually_ge_atTop (⌈C⌉₊ * 2 + 4)] with n hn hn4
  have hn4' : (⌈C⌉₊ * 2 + 4 : ℝ) ≤ n := by exact_mod_cast hn4
  have h4 : (4 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ ⌈C⌉₊ := Nat.cast_nonneg _
    linarith
  have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  have h2 := (le_abs_self _).trans hn
  have h3 : C * (n : ℝ) ^ (2 / 3 : ℝ) ≤ C * n := by gcongr
  have h5 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have h6 : (N n : ℝ) ≤ n.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith
  exact_mod_cast h6

/-- More edges do not separate joined groups of points. -/
private theorem IsJoined.mono_window {V : Type*} {G H : SimpleGraph V} {A B : Fin 3 → Set V}
    (h : IsJoined G A B) (hGH : G ≤ H) : IsJoined H A B where
  connected_left i := (h.connected_left i).mono (SimpleGraph.comap_monotone _ hGH)
  connected_right i := (h.connected_right i).mono (SimpleGraph.comap_monotone _ hGH)
  disjoint_left := h.disjoint_left
  disjoint_right := h.disjoint_right
  disjoint := h.disjoint
  adj i j := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.adj i j
    exact ⟨a, ha, b, hb, hGH hab⟩

/-- `prob_isJoined_ge`, for any later number of edges. -/
private theorem prob_isJoined_ge_of_le {n N₁ N s m : ℕ} (h : N₁ + 9 * s ≤ N)
    (hN : N ≤ n.choose 2) :
    (1 - Real.exp (-(s * m ^ 2 / n.choose 2 : ℝ))) ^ 9 *
        prob n N₁ (fun G => 6 ≤ treeCountFrom m G) ≤
      prob n N fun G => ∃ A B : Fin 3 → Set (Fin n), IsJoined G A B :=
  (prob_isJoined_ge (h.trans hN)).trans (prob_mono_edges h hN fun _ _ hGH ⟨A, B, h⟩ =>
    ⟨A, B, h.mono_window hGH⟩)

/-- If `(N(n) - n/2) / n^{2/3}` tends to infinity, then `Γ_{n,N(n)}` contains six joined groups of
points with probability tending to `1`. -/
theorem tendsto_prob_isJoined (hN : ∀ᶠ n in atTop, N n ≤ n.choose 2)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ A B : Fin 3 → Set (Fin n), IsJoined G A B) atTop
      (𝓝 1) := by
  set x : ℕ → ℝ := fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ) with hx
  -- `⌊n/2⌋` steps, and then nine times `s` steps; the trees have `m ≥ n^{2/3} / x^{1/3}` points
  set m : ℕ → ℕ := fun n => ⌈(n : ℝ) ^ (2 / 3 : ℝ) / x n ^ (1 / 3 : ℝ)⌉₊ with hm
  set s : ℕ → ℕ := fun n => (N n - n / 2) / 9 with hs
  have hn23 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hx13 : Tendsto (fun n => x n ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp h
  have hhalf : (fun n : ℕ => ((n / 2 : ℕ) : ℝ) - n / 2) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hn23.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)), one_mul]
    refine le_trans ?_ hn
    rw [Real.norm_eq_abs, abs_le]
    have h1 : n ≤ 2 * (n / 2) + 1 := by omega
    have h2 : 2 * (n / 2) ≤ n := by omega
    have h1' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have h2' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    constructor <;> linarith
  have hP := tendsto_prob_le_treeCountFrom_ceil (admissible_of_isBigO hhalf) hhalf hx13 6
  have hexp : Tendsto (fun n => (s n * m n ^ 2 / n.choose 2 : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hx13.atTop_div_const (by norm_num : (0 : ℝ) < 9))
    filter_upwards [hn23.eventually_ge_atTop 1, hx13.eventually_ge_atTop 1,
      h.eventually_ge_atTop 18, eventually_ge_atTop 2] with n h1 h2 h3 hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hx0 : 0 < x n := by linarith
    have h4 : (n : ℝ) ^ (2 / 3 : ℝ) / x n ^ (1 / 3 : ℝ) ≤ m n := Nat.le_ceil _
    have h5 : x n * (n : ℝ) ^ (2 / 3 : ℝ) = N n - n / 2 := by
      simp only [hx]; field_simp
    have h6 : x n * (n : ℝ) ^ (2 / 3 : ℝ) / 18 ≤ s n := by
      have h7 : N n < n / 2 + 9 * (s n + 1) := by simp only [hs]; omega
      have h7' : (N n : ℝ) < ((n / 2 : ℕ) : ℝ) + 9 * (s n + 1) := by exact_mod_cast h7
      have h8 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
      have h9 : 18 ≤ x n * (n : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
      linarith
    have h10 : (n.choose 2 : ℝ) ≤ n ^ 2 / 2 := by
      rw [Nat.cast_choose_two]; nlinarith
    have h11 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
    have h12 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = n ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h13 : (x n ^ (1 / 3 : ℝ)) ^ 3 = x n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    set y := x n ^ (1 / 3 : ℝ) with hy
    set z := (n : ℝ) ^ (2 / 3 : ℝ) with hz
    have hy0 : 0 < y := by positivity
    have hz0 : 0 < z := by positivity
    rw [le_div_iff₀ h11]
    calc y / 9 * n.choose 2 ≤ y / 9 * (n ^ 2 / 2) := by gcongr
      _ = x n * z / 18 * (z / y) ^ 2 := by rw [← h12, ← h13]; field_simp; norm_num
      _ ≤ s n * m n ^ 2 := by gcongr
  have hlow : Tendsto (fun n => (1 - Real.exp (-(s n * m n ^ 2 / n.choose 2 : ℝ))) ^ 9 *
      prob n (n / 2) (fun G => 6 ≤ treeCountFrom (m n) G)) atTop (𝓝 1) := by
    have := (((Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp).const_sub 1).pow 9).mul hP
    rw [show ((1 : ℝ) - 0) ^ 9 * 1 = 1 by norm_num] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [hN, h.eventually_ge_atTop 0, eventually_gt_atTop 0] with n hn h0 hn0
  refine prob_isJoined_ge_of_le ?_ hn
  have h1 : ((n / 2 : ℕ) : ℝ) ≤ N n := by
    have h2 : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ N n - n / 2 := by
      by_contra hneg
      exact absurd h0 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hneg) h2))
    have h4 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    linarith
  have h1' : n / 2 ≤ N n := by exact_mod_cast h1
  simp only [hs]; omega

/-- If `N(n) = n/2 + O(n^{2/3})`, the probability that `Γ_{n,N(n)}` contains six joined groups of
points has a positive lower limit. -/
theorem liminf_prob_isJoined_pos
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    0 < liminf (fun n => prob n (N n) fun G => ∃ A B : Fin 3 → Set (Fin n), IsJoined G A B)
      atTop := by
  have hn23 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hNa := admissible_of_isBigO hN
  -- the last `9 s` steps
  set s : ℕ → ℕ := fun n => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ with hs
  set N₁ : ℕ → ℕ := fun n => N n - 9 * s n with hN₁
  have hsN : ∀ᶠ n in atTop, 9 * s n ≤ N n := by
    obtain ⟨C, hC, h⟩ := hN.exists_pos
    have h13 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h.bound, h13.eventually_ge_atTop (2 * (C + 9)), eventually_gt_atTop 0]
      with n hn h1 hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
    have h2 : (s n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
    have h3 := (abs_le.1 hn).1
    have h4 : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hn0']; norm_num
    have h5 : 2 * (C + 9) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
      conv_rhs => rw [h4]
      gcongr
    have h6 : (9 * s n : ℝ) ≤ N n := by linarith
    exact_mod_cast h6
  have hN₁' : (fun n => (N₁ n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (fun n => (9 * s n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
      refine IsBigO.of_bound 9 (Eventually.of_forall fun n => ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      gcongr
      exact Nat.floor_le (by positivity)
    refine (hN.sub h1).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsN] with n hn
    rw [hN₁, Nat.cast_sub hn]
    push_cast; ring
  -- for a large `j` there are six trees of order at least `n^{2/3} / j`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ᶠ n in atTop, 1 / 2 ≤ prob n (N₁ n) fun G =>
      6 ≤ treeCountFrom ⌈(n : ℝ) ^ (2 / 3 : ℝ) / (j + 1 : ℕ)⌉₊ G := by
    by_contra hne
    push Not at hne
    obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_frequently hne
    set ω : ℕ → ℝ := Function.extend φ (fun j => ((j + 1 : ℕ) : ℝ)) fun n =>
      (n : ℝ) ^ (2 / 3 : ℝ) with hω
    have hω1 : Tendsto ω atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      filter_upwards [hn23.eventually_ge_atTop M, eventually_ge_atTop (φ ⌈M⌉₊)] with n h1 h2
      by_cases hn : ∃ j, φ j = n
      · obtain ⟨j, rfl⟩ := hn
        rw [hω, hφ.injective.extend_apply]
        have h3 : ⌈M⌉₊ ≤ j := hφ.le_iff_le.1 h2
        exact (Nat.le_ceil M).trans (by exact_mod_cast h3.trans (Nat.le_succ j))
      · rw [hω, Function.extend_apply' _ _ _ hn]
        exact h1
    have h1 := (tendsto_prob_le_treeCountFrom_ceil (admissible_of_isBigO hN₁') hN₁' hω1 6).comp
      hφ.tendsto_atTop
    obtain ⟨j, hj⟩ := (h1.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    simp only [Function.comp_apply] at hj
    rw [hω, hφ.injective.extend_apply] at hj
    exact absurd hj (not_le.2 (hφ' j))
  -- the pairs between two of the trees are met with a probability that is bounded below
  set p : ℝ := 1 - Real.exp (-(1 / ((j + 1 : ℕ) : ℝ) ^ 2)) with hp
  have hp0 : 0 < p := by
    rw [hp, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  refine lt_of_lt_of_le (by positivity : 0 < p ^ 9 * (1 / 2)) (le_liminf_of_le
    (isCoboundedUnder_ge_of_le _ (x := 1) fun n => prob_le_one _) ?_)
  filter_upwards [hj, hsN, hNa, hn23.eventually_ge_atTop 1, eventually_ge_atTop 2]
    with n h1 h2 h3 h4 hn
  refine le_trans ?_ (prob_isJoined_ge_of_le (N₁ := N₁ n) (s := s n)
    (m := ⌈(n : ℝ) ^ (2 / 3 : ℝ) / (j + 1 : ℕ)⌉₊) (by simp only [hN₁]; omega) h3)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : (n : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ s n := by
    have h6 := Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 3 : ℝ))
    have h7 : 1 ≤ s n := Nat.one_le_floor_iff _ |>.2 h4
    have h7' : (1 : ℝ) ≤ s n := by exact_mod_cast h7
    simp only [hs] at h7' ⊢
    linarith
  have h10 : (n.choose 2 : ℝ) ≤ n ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith
  have h11 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have h12 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = n ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h13 : p ≤ 1 - Real.exp (-(s n * (⌈(n : ℝ) ^ (2 / 3 : ℝ) / (j + 1 : ℕ)⌉₊ : ℕ) ^ 2 /
      n.choose 2 : ℝ)) := by
    refine sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) _
    rw [le_div_iff₀ h11]
    have h14 := Nat.le_ceil ((n : ℝ) ^ (2 / 3 : ℝ) / (j + 1 : ℕ))
    set z := (n : ℝ) ^ (2 / 3 : ℝ) with hz
    calc 1 / ((j + 1 : ℕ) : ℝ) ^ 2 * n.choose 2 ≤ 1 / ((j + 1 : ℕ) : ℝ) ^ 2 * (n ^ 2 / 2) := by
          gcongr
      _ = z / 2 * (z / (j + 1 : ℕ)) ^ 2 := by rw [← h12]; field_simp
      _ ≤ _ := by gcongr
  exact mul_le_mul (pow_le_pow_left₀ hp0.le h13 9) h1 (by norm_num)
    (pow_nonneg (hp0.le.trans h13) 9)

/-- A graph with six joined groups of points contains a graph with more edges than points. -/
theorem IsJoined.exists_subgraph {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Fin 3 → Set (Fin n)}
    (h : IsJoined G A B) : ∃ H : G.Subgraph, H.verts.ncard < H.edgeSet.ncard := by
  classical
  -- the six groups, the edges of a connected graph on each of them, and nine other edges
  let C : Fin 3 ⊕ Fin 3 → Finset (Fin n) := Sum.elim (fun i => (A i).toFinset)
    fun i => (B i).toFinset
  have hC : ∀ c, (G.induce (C c : Set (Fin n))).Connected := by
    rintro (i | i)
    · have := h.connected_left i
      rwa [← Set.coe_toFinset (A i)] at this
    · have := h.connected_right i
      rwa [← Set.coe_toFinset (B i)] at this
  have hd : ∀ c c', c ≠ c' → Disjoint (C c) (C c') := by
    rintro (i | i) (j | j) hij
    · exact Set.disjoint_toFinset.2 (h.disjoint_left i j (by simpa using hij))
    · exact Set.disjoint_toFinset.2 (h.disjoint i j)
    · exact Set.disjoint_toFinset.2 (h.disjoint j i).symm
    · exact Set.disjoint_toFinset.2 (h.disjoint_right i j (by simpa using hij))
  choose a ha b hb hab using h.adj
  let W : Finset (Fin n) := Finset.univ.biUnion C
  have hCW : ∀ {c v}, v ∈ C c → v ∈ W := fun {c v} hv =>
    Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, hv⟩
  let E : Fin 3 ⊕ Fin 3 → Finset (Sym2 (Fin n)) := fun c =>
    {e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ C c}
  have hE : ∀ c, (C c).card ≤ (E c).card + 1 := by
    intro c
    have h1 := (hC c).card_vert_le_card_edgeSet_add_one
    have h2 : ((G.induce (C c : Set (Fin n))).edgeFinset.image (Sym2.map Subtype.val)).card ≤
        (E c).card := by
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      clear he
      induction e' with
      | _ u v =>
        refine Finset.mem_filter.2 ⟨by simpa using he', fun w hw => ?_⟩
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [u.2, v.2]
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at h2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
    simp only [SetLike.coe_sort_coe, Fintype.card_coe] at h1
    omega
  let F : Finset (Sym2 (Fin n)) :=
    Finset.univ.image fun p : Fin 3 × Fin 3 => s(a p.1 p.2, b p.1 p.2)
  have hA : ∀ {i v}, v ∈ A i ↔ v ∈ C (.inl i) := by simp [C]
  have hB : ∀ {i v}, v ∈ B i ↔ v ∈ C (.inr i) := by simp [C]
  have huniq : ∀ {c c' v}, v ∈ C c → v ∈ C c' → c = c' := fun {c c' v} hv hv' => by
    by_contra hne
    exact Finset.disjoint_left.1 (hd c c' hne) hv hv'
  have hF : F.card = 9 := by
    rw [Finset.card_image_of_injective]
    · simp
    rintro ⟨i, j⟩ ⟨i', j'⟩ hp
    rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := huniq (hA.1 (ha i j)) (h1 ▸ hA.1 (ha i' j'))
      have h4 := huniq (hB.1 (hb i j)) (h2 ▸ hB.1 (hb i' j'))
      simp only [Sum.inl.injEq, Sum.inr.injEq] at h3 h4
      rw [h3, h4]
    · have h3 := huniq (hA.1 (ha i j)) (h1 ▸ hB.1 (hb i' j'))
      simp at h3
  let H : G.Subgraph := (⊤ : G.Subgraph).induce W
  refine ⟨H, ?_⟩
  have hverts : H.verts.ncard = ∑ c, (C c).card := by
    rw [show H.verts = (W : Set (Fin n)) from rfl, Set.ncard_coe_finset,
      Finset.card_biUnion fun c _ c' _ hcc => hd c c' hcc]
  have hEd : ∀ c c', c ≠ c' → Disjoint (E c) (E c') := by
    intro c c' hcc
    rw [Finset.disjoint_left]
    intro e he he'
    induction e with
    | _ u v => exact hcc (huniq ((Finset.mem_filter.1 he).2 u (by simp))
        ((Finset.mem_filter.1 he').2 u (by simp)))
  have hEF : Disjoint (Finset.univ.biUnion E) F := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨c, -, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 he'
    have h1 := (Finset.mem_filter.1 he).2
    have h2 := huniq (h1 _ (Sym2.mem_mk_left _ _)) (hA.1 (ha i j))
    have h3 := huniq (h1 _ (Sym2.mem_mk_right _ _)) (hB.1 (hb i j))
    simp [h2] at h3
  have hsub : ((Finset.univ.biUnion E ∪ F : Finset _) : Set (Sym2 (Fin n))) ⊆ H.edgeSet := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨c, -, he⟩ := Finset.mem_biUnion.1 he
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      induction e with
      | _ u v => exact ⟨hCW (h2 u (by simp)), hCW (h2 v (by simp)), by simpa using h1⟩
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 he
      exact ⟨hCW (hA.1 (ha i j)), hCW (hB.1 (hb i j)), hab i j⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hEF, hF,
    Finset.card_biUnion fun c _ c' _ hcc => hEd c c' hcc] at hle
  have hsum : ∑ c, (C c).card ≤ ∑ c, ((E c).card + 1) := Finset.sum_le_sum fun c _ => hE c
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul] at hsum
  omega

end Erdos1960
