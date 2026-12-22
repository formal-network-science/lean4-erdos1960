module

public import Erdos1960.Section2.Theorem2b
public import Erdos1960.Section3.Theorem3
public import Erdos1960.Section4.Theorem4d
public import Erdos1960.Section9.NewEdges
public import Erdos1960.Section9.Tools
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Probability.CDF

/-! # Section 9: Theorem 9a

The points that belong to components of more than `A` points at some stage of the evolution are,
except a small proportion, in one component a little later. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

/-! ### Lemma 2 and the division of the points -/

/-- **Lemma 2** (`lem:2`). Let `a_1, …, a_r`, `r ≥ 2`, be positive numbers whose sum is `1`. If
`max a_j ≤ α`, then there can be found a value `k`, `1 ≤ k ≤ r - 1`, such that `a_1 + … + a_k` and
`a_{k+1} + … + a_r` lie between `(1 - α)/2` and `(1 + α)/2`. In (9.8) the paper prints `n` for the
upper index `r` of the second sum. -/
theorem lemma2 {r : ℕ} (hr : 2 ≤ r) {a : ℕ → ℝ} (ha : ∀ j ∈ Icc 1 r, 0 < a j)
    (hsum : ∑ j ∈ Icc 1 r, a j = 1) {α : ℝ} (hα : ∀ j ∈ Icc 1 r, a j ≤ α) :
    ∃ k, 1 ≤ k ∧ k ≤ r - 1 ∧
      ((1 - α) / 2 ≤ ∑ j ∈ Icc 1 k, a j ∧ ∑ j ∈ Icc 1 k, a j ≤ (1 + α) / 2) ∧
      ((1 - α) / 2 ≤ ∑ j ∈ Icc (k + 1) r, a j ∧ ∑ j ∈ Icc (k + 1) r, a j ≤ (1 + α) / 2) := by
  classical
  let S : ℕ → ℝ := fun j => ∑ i ∈ Icc 1 j, a i
  have hS0 : S 0 = 0 := by simp [S]
  have hSr : S r = 1 := hsum
  have hSs : ∀ j, S (j + 1) = S j + a (j + 1) := fun j => sum_Icc_succ_top (by omega) a
  have hrest : ∀ k ≤ r, ∑ j ∈ Icc (k + 1) r, a j = 1 - S k := fun k hk => by
    have h1 : Icc 1 r = Icc 1 k ∪ Icc (k + 1) r := by ext i; simp only [mem_Icc, mem_union]; omega
    have h2 : Disjoint (Icc 1 k) (Icc (k + 1) r) :=
      disjoint_left.2 fun i hi hi' => by rw [mem_Icc] at hi hi'; omega
    rw [h1, sum_union h2] at hsum
    change (S k + _) = 1 at hsum
    linarith
  have hex : ∃ j, 1 / 2 < S j := ⟨r, by rw [hSr]; norm_num⟩
  -- `j₀` is the least integer with `S_{j₀} > 1/2`
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex
    rw [h, hS0] at this
    norm_num at this
  have hj0 : 1 / 2 < S (j + 1) := hj ▸ Nat.find_spec hex
  have hj1 : S j ≤ 1 / 2 := not_lt.1 (Nat.find_min hex (hj ▸ Nat.lt_succ_self j))
  have hjr : j + 1 ≤ r := hj ▸ Nat.find_min' hex (by rw [hSr]; norm_num)
  have haj := hα (j + 1) (mem_Icc.2 ⟨by omega, hjr⟩)
  have haj0 := ha (j + 1) (mem_Icc.2 ⟨by omega, hjr⟩)
  have hS := hSs j
  -- it is enough to have `|S_k - 1/2| ≤ α/2`
  suffices h : ∃ k, 1 ≤ k ∧ k ≤ r - 1 ∧ |S k - 1 / 2| ≤ α / 2 by
    obtain ⟨k, hk1, hkr, hk⟩ := h
    rw [abs_le] at hk
    refine ⟨k, hk1, hkr, ⟨?_, ?_⟩, ?_⟩
    · change _ ≤ S k; linarith
    · change S k ≤ _; linarith
    · rw [hrest k (by omega)]; constructor <;> linarith
  rcases lt_or_ge (1 / 2 - S j) (S (j + 1) - 1 / 2) with h | h
  · refine ⟨j, ?_, by omega, by rw [abs_le]; constructor <;> linarith⟩
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · have h1 : S (0 + 1) ≤ S r :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hjr) fun i hi _ => (ha i hi).le
      rw [hS0] at h; rw [hSr] at h1; linarith
    · exact h0
  · refine ⟨j + 1, by omega, ?_, by rw [abs_le]; constructor <;> linarith⟩
    rcases Nat.lt_or_ge (j + 1) r with h1 | h1
    · omega
    · have h2 : j + 1 = r := le_antisymm hjr h1
      rw [h2, hSr] at h
      have h3 : a 1 ≤ S j := single_le_sum (f := a) (s := Icc 1 j)
        (fun i hi => (ha i (by rw [mem_Icc] at hi ⊢; omega)).le) (mem_Icc.2 ⟨le_rfl, by omega⟩)
      have := ha 1 (mem_Icc.2 ⟨le_rfl, by omega⟩)
      linarith

/-- The points of a graph in which no component has more than the proportion `1 - δ` of the points
can be divided, by Lemma 2 for the sizes of the components, into two sets that no edge joins, each
of them with at least the proportion `δ / 2` of the points. -/
theorem Section9.exists_split_of_components_le {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ C : G.ConnectedComponent, (C.supp.ncard : ℝ) ≤ (1 - δ) * Nat.card V) :
    ∃ s : Set V, (∀ u v, G.Adj u v → (u ∈ s ↔ v ∈ s)) ∧
      (δ / 2 * Nat.card V ≤ s.ncard ∧ (s.ncard : ℝ) ≤ (1 - δ / 2) * Nat.card V) ∧
      δ / 2 * Nat.card V ≤ sᶜ.ncard ∧ (sᶜ.ncard : ℝ) ≤ (1 - δ / 2) * Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have hV : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  let r := Nat.card G.ConnectedComponent
  let e : G.ConnectedComponent ≃ Fin r := Finite.equivFin _
  -- the number of the component of a point
  let i : V → ℕ := fun v => (e (G.connectedComponentMk v)).val + 1
  have hi : ∀ v, i v ∈ Icc 1 r := fun v =>
    mem_Icc.2 ⟨Nat.le_add_left 1 _, (e _).isLt⟩
  let a : ℕ → ℝ := fun j => (#{v | i v = j} : ℝ) / Nat.card V
  have hsupp : ∀ C : G.ConnectedComponent, #{v | i v = (e C).val + 1} = C.supp.ncard := fun C => by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset,
      SimpleGraph.ConnectedComponent.mem_supp_iff, i, Nat.add_right_cancel_iff, Fin.val_inj,
      e.apply_eq_iff_eq]
  have hC : ∀ j ∈ Icc 1 r, ∃ C, j = (e C).val + 1 := fun j hj => by
    rw [mem_Icc] at hj
    exact ⟨e.symm ⟨j - 1, by omega⟩, by simp; omega⟩
  have hsum : ∀ k, ∑ j ∈ Icc 1 k, a j = ({v | i v ≤ k} : Set V).ncard / Nat.card V := fun k => by
    rw [← sum_div, Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise (f := i) (t := Icc 1 k)]
    · push_cast
      congr 1
      refine sum_congr rfl fun j hj => ?_
      congr 2
      ext v
      simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h ▸ (mem_Icc.1 hj).2, h⟩, fun h => h.2⟩
    · intro v hv
      simp only [Set.coe_toFinset, Set.mem_ofPred_eq] at hv
      exact mem_coe.2 (mem_Icc.2 ⟨Nat.le_add_left 1 _, hv⟩)
  have h1 : ∑ j ∈ Icc 1 r, a j = 1 := by
    rw [hsum, show ({v | i v ≤ r} : Set V) = Set.univ from
      Set.eq_univ_of_forall fun v => (mem_Icc.1 (hi v)).2, Set.ncard_univ, div_self hV.ne']
  have hapos : ∀ j ∈ Icc 1 r, 0 < a j := fun j hj => by
    obtain ⟨C, rfl⟩ := hC j hj
    refine div_pos ?_ hV
    rw [hsupp]
    exact_mod_cast (Set.ncard_pos).2 C.nonempty_supp
  have hale : ∀ j ∈ Icc 1 r, a j ≤ 1 - δ := fun j hj => by
    obtain ⟨C, rfl⟩ := hC j hj
    change (#{v | i v = (e C).val + 1} : ℝ) / Nat.card V ≤ _
    rw [hsupp, div_le_iff₀ hV]
    exact h C
  have hr : 2 ≤ r := by
    by_contra hr
    have h2 : r ≤ 1 := by omega
    have h3 : ∑ j ∈ Icc 1 r, a j ≤ 1 - δ := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · have v : V := Classical.arbitrary V
        have := mem_Icc.1 (hi v); omega
      · rw [show r = 1 by omega, Icc_self, sum_singleton]
        exact hale 1 (mem_Icc.2 ⟨le_rfl, h0⟩)
    linarith
  obtain ⟨k, hk1, hkr, ⟨h2, h3⟩, h4, h5⟩ := lemma2 hr hapos h1 hale
  have h6 : (({v | i v ≤ k} : Set V)ᶜ.ncard : ℝ) =
      Nat.card V - ({v | i v ≤ k} : Set V).ncard := by
    have := Set.ncard_add_ncard_compl ({v | i v ≤ k} : Set V)
    have : (({v | i v ≤ k} : Set V).ncard : ℝ) + ({v | i v ≤ k} : Set V)ᶜ.ncard = Nat.card V := by
      exact_mod_cast this
    linarith
  rw [hsum, le_div_iff₀ hV] at h2
  rw [hsum, div_le_iff₀ hV] at h3
  refine ⟨{v | i v ≤ k}, fun u v huv => ?_, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have : i u = i v := by
      simp only [i, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
    simp only [Set.mem_ofPred_eq, this]
  · rw [h6]; linarith
  · rw [h6]; linarith

/-- **(9.10)** (`eq:9.10`), by Lemma 2. Let `Γ*` be the graph formed by the points of
`𝓗_{n,N₁}(A)`, `H` in number, and by the edges of `Γ_{n,N₂}` that connect two such points. If no
component of `Γ*` has more than `(1 - δ) H` points, then the set `𝓗_{n,N₁}(A)` can be split in two
subsets `𝓗'` and `𝓗''` of at least `(δ/2) H` and at most `(1 - δ/2) H` points, such that no point of
`𝓗'` is connected with a point of `𝓗''`, and that each component of `Γ_{n,N₁}` is contained in one
of them or has no point in it. -/
theorem equation9_10 {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h₁₂ : G₁ ≤ G₂) {A δ : ℝ} (hδ : 0 < δ)
    (hH : (largePoints A G₁).Nonempty)
    (hb : ∀ C : (G₂.induce (largePoints A G₁)).ConnectedComponent,
      (C.supp.ncard : ℝ) ≤ (1 - δ) * (largePoints A G₁).ncard) :
    ∃ H' H'' : Set (Fin n), H' ∪ H'' = largePoints A G₁ ∧ Disjoint H' H'' ∧
      (largePoints A G₁).ncard * (δ / 2) ≤ min (H'.ncard : ℝ) H''.ncard ∧
      max (H'.ncard : ℝ) H''.ncard ≤ (largePoints A G₁).ncard * (1 - δ / 2) ∧
      (∀ u ∈ H', ∀ v ∈ H'', ¬ G₂.Adj u v) ∧
      ∀ C : G₁.ConnectedComponent, (C.supp ⊆ H' ∨ Disjoint C.supp H') ∧
        (C.supp ⊆ H'' ∨ Disjoint C.supp H'') := by
  have := hH.to_subtype
  obtain ⟨s, hs, ⟨h1, h2⟩, h3, h4⟩ := Section9.exists_split_of_components_le _ hδ hb
  have hinj : Function.Injective (Subtype.val : largePoints A G₁ → Fin n) :=
    Subtype.val_injective
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj] at h1 h2 h3 h4
  have hadj : ∀ s : Set (largePoints A G₁),
      (∀ u v, (G₂.induce (largePoints A G₁)).Adj u v → (u ∈ s ↔ v ∈ s)) →
        ∀ u v, G₁.Adj u v → u ∈ Subtype.val '' s → v ∈ Subtype.val '' s := by
    rintro s hs u v huv ⟨u, hu, rfl⟩
    have hv : v ∈ largePoints A G₁ := by
      have h : A < (G₁.connectedComponentMk u).supp.ncard := u.2
      rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv] at h
      exact h
    exact ⟨⟨v, hv⟩, (hs u ⟨v, hv⟩ (h₁₂ huv)).1 hu, rfl⟩
  have hcomp : ∀ s : Set (largePoints A G₁),
      (∀ u v, (G₂.induce (largePoints A G₁)).Adj u v → (u ∈ s ↔ v ∈ s)) →
        ∀ C : G₁.ConnectedComponent, C.supp ⊆ Subtype.val '' s ∨
          Disjoint C.supp (Subtype.val '' s) := by
    intro s hs C
    by_cases h : Disjoint C.supp (Subtype.val '' s)
    · exact Or.inr h
    · obtain ⟨u, hu, hus⟩ := Set.not_disjoint_iff.1 h
      refine Or.inl fun v hv => ?_
      obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
      clear hu hv h
      induction p with
      | nil => exact hus
      | cons huv _ ih => exact ih (hadj s hs _ _ huv hus)
  refine ⟨Subtype.val '' s, Subtype.val '' sᶜ, ?_, ?_, ?_, ?_, ?_, fun C => ⟨hcomp s hs C, ?_⟩⟩
  · rw [← Set.image_union, Set.union_compl_self, Set.image_univ, Subtype.range_coe]
  · exact (Set.disjoint_image_iff hinj).2 disjoint_compl_right
  · rw [mul_comm]; exact le_min h1 h3
  · rw [mul_comm]; exact max_le h2 h4
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hv ((hs u v huv).1 hu)
  · exact hcomp sᶜ (fun u v huv => not_congr (hs u v huv)) C

/-- **(9.11)** (`eq:9.11`). When `h = h' + h''` points are divided in two sets of at least `(δ/2) h`
points, the proportion of the pairs that do not join the two sets is at most `1 - δ/2`. -/
theorem equation9_11 {h' h'' : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (h1 : ((h' + h'' : ℕ) : ℝ) * (δ / 2) ≤ min (h' : ℝ) h'') :
    ((h'.choose 2 : ℝ) + h''.choose 2) / (h' + h'').choose 2 ≤ δ ^ 2 / 4 + (1 - δ / 2) ^ 2 ∧
      δ ^ 2 / 4 + (1 - δ / 2) ^ 2 = 1 - δ + δ ^ 2 / 2 ∧ 1 - δ + δ ^ 2 / 2 ≤ 1 - δ / 2 := by
  refine ⟨?_, by ring, by nlinarith⟩
  have hx : (0 : ℝ) ≤ h' := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ h'' := Nat.cast_nonneg _
  obtain ⟨h2, h3⟩ := le_min_iff.1 h1
  push_cast at h2 h3
  rcases Nat.eq_zero_or_pos ((h' + h'').choose 2) with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  have h0' : (0 : ℝ) < (h' + h'').choose 2 := by exact_mod_cast h0
  rw [div_le_iff₀ h0']
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  generalize (h' : ℝ) = x at *
  generalize (h'' : ℝ) = y at *
  have h4 : 0 ≤ (x - (x + y) * (δ / 2)) * (y - (x + y) * (δ / 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have h5 : 1 - δ + δ ^ 2 / 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (add_nonneg hx hy) (sub_nonneg.2 h5)]

/-! ### The function `f` -/

/-- **(9.4)** (`eq:9.4`). `f(A, c) = 1 - (1 / 2c) ∑_{k ≤ A} (k^{k-1} / k!) (2c e^{-2c})^k`. The
paper prints it without the exponent `k`. -/
noncomputable def f (A c : ℝ) : ℝ :=
  1 - 1 / (2 * c) * ∑ k ∈ Icc 1 ⌊A⌋₊, (k : ℝ) ^ (k - 1) / k.factorial *
    (2 * c * Real.exp (-2 * c)) ^ k

private theorem sum_Icc_one_eq_range_succ (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, g k = ∑ k ∈ range K, g (k + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

private theorem series_le_x {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k ≤ x c := by
  rw [sum_Icc_one_eq_range_succ]
  exact sum_le_hasSum _ (fun k _ => by positivity) (hasSum_x hc.le)

/-- **Section 9** (`eq:9.4:giant`). `f(A, c) ≥ G(c)` for every `A`. -/
theorem giant_le_f {A c : ℝ} (hc : 0 < c) : giant c ≤ f A c := by
  have h := mul_le_mul_of_nonneg_left (series_le_x hc ⌊A⌋₊) (by positivity : 0 ≤ 1 / (2 * c))
  rw [giant, f, div_eq_mul_one_div (x c), mul_comm (x c)]
  linarith

/-- `G(c)` is the limit of `f(A, c)` when `A` tends to infinity. -/
theorem Section9.tendsto_f_giant {c : ℝ} (hc : 0 < c) :
    Tendsto (fun A => f A c) atTop (𝓝 (giant c)) := by
  have h := ((hasSum_x hc.le).tendsto_sum_nat.comp
    (tendsto_nat_floor_atTop (α := ℝ))).const_mul (1 / (2 * c))
  have h2 := h.const_sub 1
  rw [giant, div_eq_mul_one_div (x c), mul_comm (x c)]
  refine h2.congr fun A => ?_
  simp only [f, Function.comp_apply, sum_Icc_one_eq_range_succ, Nat.add_sub_cancel]

/-- **(9.4)** (`eq:9.4:pos`). -/
theorem f_pos {A c : ℝ} (hc : 0 < c) : 0 < f A c := by
  rcases lt_or_ge (1 / 2) c with h | h
  · -- `f(A, c) ≥ G(c) > 0`
    refine lt_of_lt_of_le ?_ (giant_le_f hc)
    have := (x_eq_root hc h.ne').1.2.1
    rw [giant, sub_pos, div_lt_one (by linarith)]
    linarith
  · -- the terms of the series after the `A`-th are positive, and its sum is `x(c) = 2c`
    have h1 := series_le_x hc (⌊A⌋₊ + 1)
    rw [sum_Icc_succ_top (by omega), x_eq_two_mul hc.le h] at h1
    have h2 : 0 < ((⌊A⌋₊ + 1 : ℕ) : ℝ) ^ (⌊A⌋₊ + 1 - 1) / (⌊A⌋₊ + 1).factorial *
        (2 * c * Real.exp (-2 * c)) ^ (⌊A⌋₊ + 1) := by positivity
    rw [f, sub_pos, one_div, inv_mul_lt_iff₀ (by linarith), mul_one]
    linarith

/-- `f(A, c)` increases with `c` for `c ≥ 1/2`. -/
theorem Section9.f_mono {A c c' : ℝ} (hc : 1 / 2 ≤ c) (hcc : c ≤ c') : f A c ≤ f A c' := by
  have hc0 : 0 < c := by linarith
  have hc0' : 0 < c' := by linarith
  rw [f, f, sub_le_sub_iff_left, mul_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (mem_Icc.1 hk).1; omega⟩
  have key : ∀ c : ℝ, 0 < c → 1 / (2 * c) * (((j + 1 : ℕ) : ℝ) ^ (j + 1 - 1) / (j + 1).factorial *
      (2 * c * Real.exp (-2 * c)) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) ^ j / (j + 1).factorial *
        ((2 * c) ^ j * Real.exp (-2 * c) ^ (j + 1)) := fun c hc => by
    rw [Nat.add_sub_cancel, mul_pow, pow_succ (2 * c)]
    field_simp
  rw [key c hc0, key c' hc0']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : 2 * c' ≤ 2 * c * Real.exp (2 * c' - 2 * c) := by
    have := Real.add_one_le_exp (2 * c' - 2 * c)
    nlinarith
  have h2 : 1 ≤ Real.exp (2 * c' - 2 * c) := Real.one_le_exp (by linarith)
  have h3 : Real.exp (-2 * c') = Real.exp (-2 * c) / Real.exp (2 * c' - 2 * c) := by
    rw [← Real.exp_sub]; congr 1; ring
  have h4 : 0 < Real.exp (2 * c' - 2 * c) := Real.exp_pos _
  calc (2 * c') ^ j * Real.exp (-2 * c') ^ (j + 1)
      ≤ (2 * c * Real.exp (2 * c' - 2 * c)) ^ j * Real.exp (-2 * c') ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h1 j) (by positivity)
    _ = (2 * c) ^ j * Real.exp (-2 * c) ^ (j + 1) * (1 / Real.exp (2 * c' - 2 * c)) := by
        rw [h3, mul_pow, div_pow, pow_succ (Real.exp (2 * c' - 2 * c))]
        field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one h4).2 h2)

/-- By the formula of Stirling the terms `k^{k-1} / (k! e^k)`, `k ≥ 3`, are greater than
`(1/√(k-1) - 1/√k) / 2`. -/
private theorem half_term_ge {k : ℕ} (hk : 2 ≤ k) :
    1 / (2 * √k) - 1 / (2 * √(k + 1 : ℕ)) ≤
      ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial * Real.exp (-1) ^ (k + 1) := by
  have hs : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 3 :=
    Stirling.stirlingSeq'_antitone hk
  have h3 : Stirling.stirlingSeq 3 * √2 ≤ 8 / 3 := by
    have e1 : Real.exp 1 ^ 3 ≤ 20.0856 := by
      have := Real.exp_one_lt_d9
      calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le this.le 3
        _ ≤ _ := by norm_num
    have e2 : (1.7319 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have e3 : Stirling.stirlingSeq 3 * √2 = 6 * Real.exp 1 ^ 3 / (27 * √3) := by
      rw [Stirling.stirlingSeq]
      push_cast
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : √2 ≠ 0 := by positivity
      field_simp
      norm_num [Nat.factorial]
    rw [e3, div_le_iff₀ (by positivity)]
    nlinarith
  have hj : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hj1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  set s := Stirling.stirlingSeq (k + 1) with hsdef
  have hs0 : 0 < s := Stirling.stirlingSeq'_pos k
  set u := √(k : ℝ) with hu
  set v := √((k + 1 : ℕ) : ℝ) with hv
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hv0 : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = k := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = k + 1 := by rw [hv, Real.sq_sqrt (by positivity), hj1]
  have huv : u ≤ v := Real.sqrt_le_sqrt (by rw [hj1]; linarith)
  have h2 : (0 : ℝ) < √2 := by positivity
  -- the term, in terms of the sequence of Stirling
  have hterm : ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial * Real.exp (-1) ^ (k + 1) =
      1 / (v ^ 3 * (s * √2)) := by
    have e1 : ((k + 1).factorial : ℝ) = s * (√2 * v) * ((k + 1 : ℕ) / Real.exp 1) ^ (k + 1) := by
      rw [hsdef, Stirling.stirlingSeq, hv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_assoc, div_mul_cancel₀]
      positivity
    rw [e1, Real.exp_neg, div_pow, pow_succ ((k + 1 : ℕ) : ℝ), hj1, ← hv2]
    have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ this)]
  have hsq : s * √2 ≤ 8 / 3 := (mul_le_mul_of_nonneg_right hs h2.le).trans h3
  rw [hterm]
  have e4 : 1 / (2 * u) - 1 / (2 * v) = 1 / (2 * u * v * (u + v)) := by
    have : (v - u) * (u + v) = 1 := by nlinarith
    field_simp
    linarith
  rw [e4]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have e5 : 4 * u ^ 2 * v ≤ 2 * u * v * (u + v) := by nlinarith [mul_pos hu0 hv0]
  refine le_trans ?_ e5
  have e6 : v ^ 2 * (s * √2) ≤ 4 * u ^ 2 := by
    rw [hu2, hv2]
    calc ((k : ℝ) + 1) * (s * √2) ≤ (k + 1) * (8 / 3) :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
      _ ≤ 4 * k := by linarith
  nlinarith

/-- **(9.15a)** (`eq:9.15a`), with the value `A₀ = 1`:
`f(A, 1/2) = ∑_{k > A} k^{k-1} / (k! e^k) ≥ 1 / (2√A)` for `A ≥ 1`. -/
theorem Section9.one_div_le_f_half {A : ℝ} (hA : 1 ≤ A) : 1 / (2 * √A) ≤ f A (1 / 2) := by
  let a : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial * Real.exp (-1) ^ (k + 1)
  have ha : HasSum a 1 := by
    have h := hasSum_x (c := 1 / 2) (by norm_num)
    rw [x_eq_two_mul (by norm_num) le_rfl] at h
    norm_num at h
    exact h.congr_fun fun k => by simp [a]
  have hf : ∀ A : ℝ, f A (1 / 2) = 1 - ∑ k ∈ range ⌊A⌋₊, a k := fun A => by
    rw [f, sum_Icc_one_eq_range_succ]
    simp only [a, Nat.add_sub_cancel]
    norm_num
  have hK : 1 ≤ ⌊A⌋₊ := Nat.one_le_floor_iff _ |>.2 hA
  have hKA : ((⌊A⌋₊ : ℕ) : ℝ) ≤ A := Nat.floor_le (by linarith)
  suffices h : 1 / (2 * √(⌊A⌋₊ : ℝ)) ≤ 1 - ∑ k ∈ range ⌊A⌋₊, a k by
    rw [hf]
    refine le_trans ?_ h
    have : (0 : ℝ) < √(⌊A⌋₊ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hK)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKA) (by norm_num))
  generalize ⌊A⌋₊ = K at hK
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · obtain rfl : K = 1 := by omega
    have : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      norm_num at this ⊢; linarith
    norm_num [a]
    linarith
  · have h1 : ∀ m : ℕ, 1 / (2 * √(K : ℝ)) - 1 / (2 * √((K + m : ℕ) : ℝ)) ≤
        ∑ k ∈ range (K + m), a k - ∑ k ∈ range K, a k := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have := half_term_ge (k := K + m) (by omega)
        rw [← add_assoc, sum_range_succ]
        change _ ≤ a (K + m) at this
        linarith
    have h2 : Tendsto (fun m : ℕ => 1 / (2 * √(K : ℝ)) - 1 / (2 * √((K + m : ℕ) : ℝ))) atTop
        (𝓝 (1 / (2 * √(K : ℝ)) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h3 : Tendsto (fun m : ℕ => 2 * √((K + m : ℕ) : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun m => Nat.le_add_left m K) tendsto_id))).const_mul_atTop
            (by norm_num)
      exact h3.inv_tendsto_atTop.congr fun m => by rw [Pi.inv_apply, one_div]
    rw [sub_zero] at h2
    refine le_of_tendsto h2 (Eventually.of_forall fun m => (h1 m).trans ?_)
    have := sum_le_hasSum (range (K + m)) (fun k _ => by positivity) ha
    linarith

/-- **(9.15a)** (`eq:9.15a`). `f(A, 1/2) ≥ 1 / (2√A)` for large `A`. -/
theorem equation9_15a : ∃ A₀ : ℝ, ∀ A ≥ A₀, 1 / (2 * √A) ≤ f A (1 / 2) :=
  ⟨1, fun _ hA => Section9.one_div_le_f_half hA⟩

/-! ### The points of the small components -/

/-- The number `δ_k` of the components with `k` points and `k` edges is smaller than any sequence
that tends to infinity, with probability tending to `1`, by Theorem 3c. -/
private theorem tendsto_prob_componentCount_lt {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (componentCount k k G : ℝ) < g n) atTop (𝓝 1) := by
  have hadm := Section9.admissible_of_tendsto hN
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · -- a graph with one or two points has less edges than points
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hadm, hg.eventually_gt_atTop 0] with n hn hgn
    rw [← prob_true hn]
    refine prob_congr fun G _ => iff_of_true trivial ?_
    have h0 : componentCount k k G = 0 := by
      rw [componentCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro C ⟨h1, h2⟩
      have h3 := Section9.edgesOf_le_choose C
      rw [h1, h2] at h3
      interval_cases k <;> simp at h3
    rw [h0, Nat.cast_zero]; exact hgn
  · set l := unicyclicParameter k c with hl
    have hsum : HasSum (fun j : ℕ => l ^ j * Real.exp (-l) / j.factorial) 1 := by
      have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) l).mul_right (Real.exp (-l))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      exact h.congr_fun fun j => by ring
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (prob_le_one _).trans_lt ha⟩
    obtain ⟨m, hm⟩ := (hsum.tendsto_sum_nat.eventually_const_lt ha).exists
    have h1 : Tendsto (fun n => prob n (N n) fun G => componentCount k k G < m) atTop
        (𝓝 (∑ j ∈ range m, l ^ j * Real.exp (-l) / j.factorial)) := by
      simp only [Section9.prob_lt_eq_sum]
      exact tendsto_finsetSum _ fun j _ => theorem3c hk3 hc hN j
    filter_upwards [h1.eventually_const_lt hm, hg.eventually_ge_atTop (m : ℝ)] with n h2 h3
    refine h2.trans_le (prob_mono fun G _ h => lt_of_lt_of_le ?_ h3)
    exact_mod_cast h

/-- **Section 9** (`s9:unicyclic`), by Theorem 3c. If `N(n) ~ cn` with `c > 0`, the number of points
that belong to components of size at most `A` with exactly one cycle is `o(n)`, with probability
tending to `1`. -/
theorem tendsto_prob_small_unicyclicPoints {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G =>
      ({v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
        edgesOf (G.connectedComponentMk v) = (G.connectedComponentMk v).supp.ncard}.ncard : ℝ) <
          η * n) atTop (𝓝 1) := by
  set K := ⌊A⌋₊
  have hg : Tendsto (fun n : ℕ => η / (K ^ 2 + 1) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  refine Section9.tendsto_prob_one_mono (Section9.tendsto_prob_one_forall (Icc 1 K)
    (Section9.admissible_of_tendsto hN) fun k hk =>
      tendsto_prob_componentCount_lt hc hN (mem_Icc.1 hk).1 hg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn G _ h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : {v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
      edgesOf (G.connectedComponentMk v) = (G.connectedComponentMk v).supp.ncard}.ncard =
      ∑ k ∈ Icc 1 K, k * componentCount k k G := by
    rw [Section9.ncard_points_le_eq_sum G (fun C => edgesOf C = C.supp.ncard) A]
    refine sum_congr rfl fun k _ => ?_
    rw [componentCount]
    congr 2
    ext C
    exact and_congr_right fun hC => by rw [hC]
  rw [h1]
  push_cast
  calc ∑ k ∈ Icc 1 K, (k : ℝ) * componentCount k k G
      ≤ ∑ _k ∈ Icc 1 K, (K : ℝ) * (η / (K ^ 2 + 1) * n) := sum_le_sum fun k hk =>
        mul_le_mul (by exact_mod_cast (mem_Icc.1 hk).2) (h k hk).le (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
    _ = (K : ℝ) ^ 2 / (K ^ 2 + 1) * (η * n) := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ < 1 * (η * n) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [div_lt_one (by positivity)]; linarith
    _ = η * n := one_mul _

/-- **Section 9** (`s9:complex`). If `N(n) ~ cn`, the mean number of components of size at most `A`
that contain more than one cycle is `O(1/n)`. -/
theorem mean_small_complexComponents {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (A : ℝ) :
    (fun n => mean n (N n) fun G => ({C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A ∧
      C.supp.ncard < edgesOf C}.ncard : ℝ)) =O[atTop] fun n : ℕ => 1 / (n : ℝ) := by
  classical
  set K := ⌊A⌋₊
  -- the possible numbers of points and of edges
  let I : Finset (ℕ × ℕ) := (Icc 1 K ×ˢ range (K.choose 2 + 1)).filter fun p => p.1 < p.2
  have h1 : ∀ n, ∀ G : SimpleGraph (Fin n), {C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A ∧
      C.supp.ncard < edgesOf C}.ncard ≤ ∑ p ∈ I, componentCount p.1 p.2 G := fun n G => by
    have := Fintype.ofFinite G.ConnectedComponent
    rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise
      (f := fun C => (C.supp.ncard, edgesOf C)) (t := I)]
    · refine sum_le_sum fun p _ => ?_
      rw [componentCount, Set.ncard_eq_toFinset_card']
      refine card_le_card fun C hC => ?_
      rw [mem_filter] at hC
      rw [Set.mem_toFinset]
      exact ⟨congrArg Prod.fst hC.2, congrArg Prod.snd hC.2⟩
    · intro C hC
      have hC : (C.supp.ncard : ℝ) ≤ A ∧ C.supp.ncard < edgesOf C := by simpa using hC
      have h2 := Section9.ncard_supp_pos C
      have h3 : C.supp.ncard ≤ K := (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.1 h2)).2 hC.1
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨h2, h3⟩, mem_range.2 ?_⟩, hC.2⟩)
      exact Nat.lt_succ_of_le ((Section9.edgesOf_le_choose C).trans (Nat.choose_le_choose 2 h3))
  have h2 : ∀ p ∈ I, (fun n => mean n (N n) fun G => (componentCount p.1 p.2 G : ℝ)) =O[atTop]
      fun n : ℕ => 1 / (n : ℝ) := fun p hp => by
    obtain ⟨k, l⟩ := p
    have hkl : k + 1 ≤ l := (mem_filter.1 hp).2
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (Nat.card (SimpleGraph (Fin k)) : ℝ) := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := hD ▸ Nat.cast_nonneg _
    set b := 4 * (c + 1) with hb
    have hb0 : 0 < b := by positivity
    refine IsBigO.of_bound (D * b ^ (k + 1)) ?_
    have h3 : ∀ᶠ n : ℕ in atTop, (N n : ℝ) / n < c + 1 := hN.eventually_lt_const (by linarith)
    filter_upwards [Section9.admissible_of_tendsto hN, h3, eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with n hn h3 hn2 hnb
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    rw [Real.norm_of_nonneg (mean_nonneg fun _ _ => Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity)]
    refine (Section9.mean_componentCount_le hn k l).trans ?_
    rw [← hD]
    have h4 : (N n : ℝ) / n.choose 2 ≤ b / n := by
      rw [div_lt_iff₀ hn0] at h3
      rw [Nat.cast_choose_two, div_le_div_iff₀ (by nlinarith) hn0]
      nlinarith
    have h5 : ((N n : ℝ) / n.choose 2) ^ l ≤ (b / n) ^ (k + 1) :=
      (pow_le_pow_left₀ (by positivity) h4 l).trans
        (pow_le_pow_of_le_one (by positivity) ((div_le_one hn0).2 hnb) hkl)
    have h6 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
    calc (n.choose k : ℝ) * D * ((N n : ℝ) / n.choose 2) ^ l
        ≤ (n : ℝ) ^ k * D * (b / n) ^ (k + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h6 hD0) h5 (by positivity) (by positivity)
      _ = D * b ^ (k + 1) * (1 / n) := by
          rw [div_pow, pow_succ (n : ℝ)]; field_simp
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) (IsBigO.sum h2)
  rw [one_mul, Finset.sum_apply, Real.norm_of_nonneg (mean_nonneg fun _ _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (sum_nonneg fun _ _ => mean_nonneg fun _ _ => Nat.cast_nonneg _),
    ← mean_sum]
  exact mean_mono fun G _ => by exact_mod_cast h1 n G

/-- `Phi x - Phi (-x)` is near `1` for large `x`. -/
private theorem exists_lt_Phi_sub {a : ℝ} (ha : a < 1) : ∃ x : ℝ, 0 < x ∧ a < Phi x - Phi (-x) := by
  have hcdf : ∀ x, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x = Phi x :=
    fun x => by
      have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      rw [ProbabilityTheory.cdf_eq_real, ← gaussianReal_Iio]
      exact (MeasureTheory.measureReal_congr MeasureTheory.Iio_ae_eq_Iic).symm
  have h1 : Tendsto Phi atTop (𝓝 1) :=
    (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).congr hcdf
  have h2 : Tendsto Phi atBot (𝓝 0) :=
    (ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).congr hcdf
  have h3 := h1.sub (h2.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at h3
  obtain ⟨x, h4, h5⟩ := ((h3.eventually_const_lt ha).and (eventually_gt_atTop 0)).exists
  exact ⟨x, h5, h4⟩

/-- If `N(n) ~ cn` with `c > 0`, the number `τ_k` of the isolated trees of order `k`, divided by
`n`, tends in probability to `m_k(2c)`. By Theorem 2b, `|τ_k - M_{n,N}|` is at most
`x √(s_k² M_{n,N})`, which is of smaller order than `n`, with a probability whose limit
`Phi x - Phi (-x)` is near `1` for large `x`. -/
theorem Section9.tendsto_prob_treeCount {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCount k G : ℝ) / n - m k (2 * c)| < η) atTop
      (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop (𝓝 (2 * c)) :=
    (hN.const_mul 2).congr fun n => by ring
  have hm : Tendsto (fun n => m k (2 * N n / n)) atTop (𝓝 (m k (2 * c))) := by
    have : Continuous (m k) := by unfold m; fun_prop
    exact (this.tendsto _).comp ht
  have hm0 : 0 < m k (2 * c) := by unfold m; positivity
  have hs : Tendsto (fun n => varianceRatio k (2 * N n / n)) atTop
      (𝓝 (varianceRatio k (2 * c))) :=
    (continuousAt_varianceRatio (by positivity)).tendsto.comp ht
  have hs0 : 0 < varianceRatio k (2 * c) := varianceRatio_pos hk (by positivity)
  -- the conditions of Theorem 2b
  have hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop := hn.atTop_mul_pos hm0 hm
  have h20 : Condition2_20 k N := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact (condition_iff_one N).2 hM
    · exact ((conditions_iff h N).2 hM).2
  have h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop) := by
    rcases Nat.lt_or_ge k 3 with h | h
    · refine Or.inr ⟨by omega, ?_⟩
      refine ((Real.tendsto_sqrt_atTop.comp hn).atTop_mul_pos hc hN).congr fun n => ?_
      rw [Function.comp_apply, mul_div_left_comm, Real.sqrt_div_self, ← div_eq_mul_inv]
    · exact Or.inl ⟨h, ((conditions_iff (by omega) N).2 hM).1⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (prob_le_one _).trans_lt ha⟩
  obtain ⟨x, hx, hax⟩ := exists_lt_Phi_sub ha
  have h1 := (theorem2b hk h19 h20 x).sub (theorem2b hk h19 h20 (-x))
  -- the normalization is of smaller order than `n`
  have h2 : Tendsto (fun n : ℕ => x * √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) / n)
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => x * √(varianceRatio k (2 * N n / n) * m k (2 * N n / n) *
        (1 / (n : ℝ)))) atTop (𝓝 0) := by
      have h4 := (hs.mul hm).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [mul_zero] at h4
      simpa using ((Real.continuous_sqrt.tendsto 0).comp h4).const_mul x
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h4 : varianceRatio k (2 * N n / n) * treeMean k n (N n) =
        varianceRatio k (2 * N n / n) * m k (2 * N n / n) * (1 / (n : ℝ)) * (n : ℝ) ^ 2 := by
      rw [treeMean]; field_simp
    rw [h4, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hn0.le, ← mul_assoc,
      mul_div_cancel_right₀ _ hn0.ne']
  have h3 : Tendsto (fun n : ℕ => |m k (2 * N n / n) - m k (2 * c)|) atTop (𝓝 0) := by
    have := (hm.sub_const (m k (2 * c))).abs
    rwa [sub_self, abs_zero] at this
  filter_upwards [h1.eventually_const_lt hax, h2.eventually_lt_const (half_pos hη),
    h3.eventually_lt_const (half_pos hη), eventually_ge_atTop 1, hs.eventually_const_lt hs0,
    hM.eventually_gt_atTop 0] with n h4 h5 h6 hn1 h7 h8
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq : 0 < √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) :=
    Real.sqrt_pos.2 (mul_pos h7 h8)
  refine h4.trans_le (sub_le_iff_le_add'.2 ((prob_mono fun G _ h => ?_).trans (prob_or_le _ _)))
  by_cases h9 : ((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) < -x
  · exact Or.inl h9
  refine Or.inr ?_
  rw [div_lt_iff₀ hq] at h h9
  have h10 : |(treeCount k G : ℝ) - treeMean k n (N n)| ≤
      x * √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) :=
    abs_le.2 ⟨by linarith [not_lt.1 h9], h.le⟩
  have h11 : (treeCount k G : ℝ) / n - m k (2 * c) =
      ((treeCount k G : ℝ) - treeMean k n (N n)) / n + (m k (2 * N n / n) - m k (2 * c)) := by
    rw [treeMean]; field_simp; ring
  rw [h11]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_div, abs_of_pos hn0]
  have h12 := div_le_div_of_nonneg_right h10 hn0.le
  linarith

/-- **Section 9** (`eq:9.5:trees`), by Theorem 2b. If `N(n) ~ cn` with `c > 0`, the number of the
points of `Γ_{n,N(n)}` that belong to trees of order at most `A` is
`n ∑_{k ≤ A} (k^{k-1} / k!) (2c)^{k-1} e^{-2kc} + o(n)`, with probability tending to `1`. The paper
prints the exponential without the factor `k` in its exponent. -/
theorem equation9_5_trees {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G =>
      |({v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
          (G.induce (G.connectedComponentMk v).supp).IsTree}.ncard : ℝ) -
        n * ∑ k ∈ Icc 1 ⌊A⌋₊, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c) ^ (k - 1) *
          Real.exp (-(2 * k * c))| < η * n) atTop (𝓝 1) := by
  set K := ⌊A⌋₊ with hK
  have hη0 : 0 < η / (K ^ 2 + 1) := by positivity
  have h1 := Section9.tendsto_prob_one_forall (Icc 1 K) (Section9.admissible_of_tendsto hN)
    fun k hk => Section9.tendsto_prob_treeCount hc hN (mem_Icc.1 hk).1 hη0
  refine Section9.tendsto_prob_one_mono h1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn G _ h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Section9.ncard_points_le_eq_sum G (fun C => (G.induce C.supp).IsTree) A
  change _ = ∑ k ∈ Icc 1 K, k * treeCount k G at h2
  have h3 : ∀ k ∈ Icc 1 K, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c) ^ (k - 1) *
      Real.exp (-(2 * k * c)) = k * m k (2 * c) := fun k hk => by
    have h4 : (k : ℝ) ^ (k - 1) = k * (k : ℝ) ^ (k - 2) := by
      have := (mem_Icc.1 hk).1
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        simp
      · rw [← pow_succ']; congr 1; omega
    rw [m, h4, show 2 * (k : ℝ) * c = k * (2 * c) by ring]; ring
  rw [h2, sum_congr rfl h3, mul_sum, Nat.cast_sum, ← sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Icc 1 K, |((k * treeCount k G : ℕ) : ℝ) - n * (k * m k (2 * c))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Icc 1 K, (K : ℝ) * (η / (K ^ 2 + 1) * n) := sum_le_sum fun k hk => by
        have h5 : ((k * treeCount k G : ℕ) : ℝ) - n * (k * m k (2 * c)) =
            k * (((treeCount k G : ℝ) / n - m k (2 * c)) * n) := by
          push_cast; field_simp
        rw [h5, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        have h6 : (k : ℝ) ≤ K := by exact_mod_cast (mem_Icc.1 hk).2
        have h7 := (h k hk).le
        gcongr
    _ = (K : ℝ) ^ 2 / (K ^ 2 + 1) * (η * n) := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp
    _ < 1 * (η * n) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [div_lt_one (by positivity)]; linarith
    _ = _ := one_mul _

/-- **(9.5)** (`eq:9.5`). If `N(n) ~ cn` with `c > 0`, then `H_{n,N(n)}(A)`, the number of
points which belong to components of size greater than `A`, satisfies
`|H - n f(A, c)| < τ n f(A, c)` with probability tending to `1`, for any `τ > 0`. -/
theorem equation9_5 {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {A : ℝ} (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => prob n (N n) fun G =>
      |((largePoints A G).ncard : ℝ) - n * f A c| < τ * (n * f A c)) atTop (𝓝 1) := by
  have hadm := Section9.admissible_of_tendsto hN
  have hf := f_pos (A := A) hc
  -- there is no component of at most `A` points with more than one cycle
  have h1 : Tendsto (fun n => prob n (N n) fun G => {C : G.ConnectedComponent |
      (C.supp.ncard : ℝ) ≤ A ∧ C.supp.ncard < edgesOf C}.ncard = 0) atTop (𝓝 1) := by
    rw [Section9.tendsto_prob_one_iff hadm]
    refine squeeze_zero (fun n => prob_nonneg _) (fun n => ?_)
      ((mean_small_complexComponents hc hN A).trans_tendsto tendsto_one_div_atTop_nhds_zero_nat)
    exact (prob_mono fun G _ h => Nat.pos_of_ne_zero h).trans (prob_pos_le_mean _)
  have h2 := equation9_5_trees hc hN A (by positivity : 0 < τ * f A c / 2)
  have h3 := tendsto_prob_small_unicyclicPoints hc hN A (by positivity : 0 < τ * f A c / 2)
  refine Section9.tendsto_prob_one_mono (Section9.tendsto_prob_one_and h1
    (Section9.tendsto_prob_one_and h2 h3 hadm) hadm) ?_
  refine Eventually.of_forall fun n G _ h => ?_
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : {v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
      (G.connectedComponentMk v).supp.ncard < edgesOf (G.connectedComponentMk v)}.ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem] at h1 ⊢
    exact fun v hv => h1 (G.connectedComponentMk v) hv
  have h5 := Section9.card_points_eq G A
  have h6 := Section9.ncard_points_le_eq_sum G (fun C => (G.induce C.supp).IsTree) A
  change _ = ∑ k ∈ Icc 1 ⌊A⌋₊, k * treeCount k G at h6
  rw [h4, add_zero, ← h6] at h5
  set U := {v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
    edgesOf (G.connectedComponentMk v) = (G.connectedComponentMk v).supp.ncard}.ncard
  set T := {v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
    (G.induce (G.connectedComponentMk v).supp).IsTree}.ncard
  have h7 : (n : ℝ) = (largePoints A G).ncard + (T + U) := by exact_mod_cast h5
  have h8 : (n : ℝ) * f A c = n - n * ∑ k ∈ Icc 1 ⌊A⌋₊, (k : ℝ) ^ (k - 1) / k.factorial *
      (2 * c) ^ (k - 1) * Real.exp (-(2 * k * c)) := by
    rw [f, mul_sub, mul_one, mul_sum]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    have h9 : (2 * c) ^ k = 2 * c * (2 * c) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (mem_Icc.1 hk).1]
    rw [mul_pow, h9, ← Real.exp_natCast_mul, show (k : ℝ) * (-2 * c) = -(2 * k * c) by ring]
    field_simp
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have h3' : (U : ℝ) < τ * f A c / 2 * n := h3
  rw [abs_lt] at h2 ⊢
  constructor <;> nlinarith [h2.1, h2.2]

/-! ### The new edges between the points of `𝓗(A)` -/

/-- When `B` is a property of the graphs after `N₁` and after `N₂` steps whose probability is at
most `β` for every graph after `N₁` steps with the property `E`, its probability is at most `β` plus
the probability that `E` does not hold. -/
theorem Section9.probOrder_two_steps_le {n N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    (E : SimpleGraph (Fin n) → Prop) (B : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) {β : ℝ}
    (hβ : 0 ≤ β) (hB : ∀ G ∈ graphs n N₁, E G →
      probNew (N₂ - N₁) G (fun S => B G (G ⊔ SimpleGraph.fromEdgeSet S)) ≤ β) :
    probOrder n (fun σ => B (σ.graph N₁) (σ.graph N₂)) ≤ prob n N₁ (fun G => ¬ E G) + β := by
  classical
  rw [probOrder_two_steps h h₂, prob_eq_mean, ← mean_const (h.trans h₂) β, ← mean_add]
  refine mean_mono fun G hG => ?_
  by_cases hE : E G
  · simpa [hE] using hB G hG hE
  · have := probNew_le_one (N₂ - N₁) G fun S => B G (G ⊔ SimpleGraph.fromEdgeSet S)
    simp only [hE, not_false_eq_true, ite_true]
    linarith

section PairsIn

variable {n : ℕ}

/-- The pairs of points of `W` that are not yet edges of `G`. -/
private noncomputable def newPairsIn (G : SimpleGraph (Fin n)) (W : Set (Fin n)) :
    Finset (Sym2 (Fin n)) := by
  classical exact (newPairs G).filter fun e => ∀ v ∈ e, v ∈ W

private theorem mem_newPairsIn {G : SimpleGraph (Fin n)} {W : Set (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ newPairsIn G W ↔ e ∈ newPairs G ∧ ∀ v ∈ e, v ∈ W := by
  classical simp [newPairsIn]

private theorem newPairsIn_subset (G : SimpleGraph (Fin n)) (W : Set (Fin n)) :
    newPairsIn G W ⊆ newPairs G := fun _ he => (mem_newPairsIn.1 he).1

/-- There are `binom(H, 2)` pairs of points of a set of `H` points. -/
private theorem card_pairs_in [DecidableEq (Sym2 (Fin n))] (W : Set (Fin n))
    [DecidablePred fun e : Sym2 (Fin n) => ∀ v ∈ e, v ∈ W] :
    #{e ∈ pairs n | ∀ v ∈ e, v ∈ W} = W.ncard.choose 2 := by
  classical
  have h1 := card_touching (Wᶜ.toFinset)
  have h2 : n - #(Wᶜ.toFinset) = W.ncard := by
    rw [← Set.ncard_eq_toFinset_card']
    have := Set.ncard_add_ncard_compl W
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  have h3 := card_filter_add_card_filter_not (s := pairs n) fun e : Sym2 (Fin n) => ∀ v ∈ e, v ∈ W
  have h4 : #{e ∈ pairs n | ¬ ∀ v ∈ e, v ∈ W} = #(touching Wᶜ.toFinset) := by
    rw [touching]
    congr 1
    ext e
    simp only [mem_filter, not_forall, Set.mem_toFinset, Set.mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun ⟨v, h, h'⟩ => ⟨v, h', h⟩, fun ⟨v, h, h'⟩ => ⟨v, h', h⟩⟩
  rw [h2] at h1
  rw [h4, card_pairs] at h3
  omega

private theorem card_newPairsIn_le (G : SimpleGraph (Fin n)) (W : Set (Fin n)) :
    #(newPairsIn G W) ≤ W.ncard.choose 2 := by
  classical
  rw [← card_pairs_in]
  refine card_le_card fun e he => ?_
  rw [mem_newPairsIn, mem_newPairs_iff] at he
  exact mem_filter.2 ⟨he.1.1, he.2⟩

/-- At least `binom(H, 2) - N₁` pairs of points of `W` are not yet edges after `N₁` steps. -/
private theorem le_card_newPairsIn {N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N)
    (W : Set (Fin n)) : W.ncard.choose 2 ≤ #(newPairsIn G W) + N := by
  classical
  rw [← card_pairs_in, ← mem_graphs.1 hG, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  rw [mem_filter] at he
  by_cases h : e ∈ G.edgeSet
  · exact mem_union_right _ (SimpleGraph.mem_edgeFinset.2 h)
  · exact mem_union_left _ (mem_newPairsIn.2 ⟨mem_newPairs_iff.2 ⟨he.1, h⟩, he.2⟩)

/-- The new edges that connect two points of `W`. -/
private theorem ncard_new_edges_in [DecidableEq (Sym2 (Fin n))] {G : SimpleGraph (Fin n)}
    {S : Finset (Sym2 (Fin n))} (hS : S ⊆ newPairs G) (W : Set (Fin n)) :
    {e ∈ (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).edgeSet \ G.edgeSet |
      ∀ v ∈ e, v ∈ W}.ncard = #(S ∩ newPairsIn G W) := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_ofPred_eq,
    Set.mem_sdiff, Set.mem_union, mem_coe, mem_inter, mem_newPairsIn, Sym2.mem_diagSet]
  constructor
  · rintro ⟨⟨h | h, h'⟩, h''⟩
    · exact absurd h h'
    · exact ⟨h.1, hS h.1, h''⟩
  · rintro ⟨h, h', h''⟩
    have := mem_newPairs_iff.1 h'
    exact ⟨⟨Or.inr ⟨h, mem_pairs.1 this.1⟩, this.2⟩, h''⟩

end PairsIn

/-- **(9.6), (9.7)** (`eq:9.6`). Let `N₁(n) ~ (c - ε) n` and `N₂(n) ~ cn`, where `ε > 0` and
`c - ε > 0`. The number `ν_n` of those among the `N₂(n) - N₁(n)` new edges which connect two points
of `𝓗_{n,N₁(n)}(A)` is at least `ε (1 - 3τ) f(A, c - ε)² n` with probability tending to `1`, for any
`τ > 0`. The paper says that the new edges are chosen independently from each other and uses the law
of large numbers. They are chosen without repetition, and the inequality of Chebyshev is used here
for the number of the elements of a given set in a random subset (`probNew_card_inter_lt_le`). -/
theorem equation9_6 {c ε A τ : ℝ} (hε : 0 < ε) (hc : 0 < c - ε) (hA : 0 ≤ A) (hτ : 0 < τ)
    {N₁ N₂ : ℕ → ℕ} (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 (c - ε)))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => probOrder n fun σ => ε * (1 - 3 * τ) * f A (c - ε) ^ 2 * n ≤
      {e ∈ (σ.graph (N₂ n)).edgeSet \ (σ.graph (N₁ n)).edgeSet |
        ∀ v ∈ e, v ∈ largePoints A (σ.graph (N₁ n))}.ncard) atTop (𝓝 1) := by
  classical
  have hf := f_pos (A := A) hc
  set φ := f A (c - ε) with hφ
  rcases le_or_gt (1 - 3 * τ) 0 with hτ3 | hτ3
  · refine tendsto_const_nhds.congr fun n => ?_
    refine (le_antisymm (probOrder_le_one _) ?_).symm
    have h1 : probOrder n (fun _ : Order n => ¬ False) = 1 - probOrder n fun _ => False :=
      probOrder_not _
    have h2 : probOrder n (fun _ : Order n => False) = 0 := by simp [probOrder]
    rw [h2, sub_zero] at h1
    refine h1.symm.le.trans (probOrder_mono fun σ _ => le_trans ?_ (Nat.cast_nonneg _))
    have : ε * φ ^ 2 * n * (1 - 3 * τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ3
    linarith
  have hadm₁ := Section9.admissible_of_tendsto h₁
  have hadm₂ := Section9.admissible_of_tendsto h₂
  -- the number of the new edges
  have hs : Tendsto (fun n => ((N₂ n : ℝ) - N₁ n) / n) atTop (𝓝 ε) := by
    have := h₂.sub h₁
    rw [sub_sub_cancel] at this
    exact this.congr fun n => by ring
  -- the mean value of `ν_n`, divided by `n`, is asymptotically at least `ε (1 - τ)² f²`
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hL : Tendsto (fun n : ℕ => ((N₂ n : ℝ) - N₁ n) / n *
      ((1 - τ) ^ 2 * φ ^ 2 - (1 + 2 * ((N₁ n : ℝ) / n)) * (1 / n))) atTop
      (𝓝 (ε * ((1 - τ) ^ 2 * φ ^ 2 - (1 + 2 * (c - ε)) * 0))) :=
    hs.mul (tendsto_const_nhds.sub (((h₁.const_mul 2).const_add 1).mul hinv))
  have hL' : ε * ((1 - 5 / 2 * τ) * φ ^ 2) <
      ε * ((1 - τ) ^ 2 * φ ^ 2 - (1 + 2 * (c - ε)) * 0) := by
    rw [mul_zero, sub_zero]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by nlinarith) (by positivity)) hε
  set a : ℝ := ε * (τ / 2 * φ ^ 2) with ha
  have ha0 : 0 < a := by positivity
  -- the bound for the probability of the contrary event
  have hbound : Tendsto (fun n => prob n (N₁ n) (fun G =>
      ¬ |((largePoints A G).ncard : ℝ) - n * φ| < τ * (n * φ)) + (ε + 1) / a ^ 2 * (1 / n))
      atTop (𝓝 0) := by
    have h5 := (Section9.tendsto_prob_one_iff hadm₁).1 (equation9_5 hc h₁ hA hτ)
    simpa using h5.add (hinv.const_mul ((ε + 1) / a ^ 2))
  have hbad : Tendsto (fun n => probOrder n fun σ => ¬ ε * (1 - 3 * τ) * φ ^ 2 * n ≤
      ({e ∈ (σ.graph (N₂ n)).edgeSet \ (σ.graph (N₁ n)).edgeSet |
        ∀ v ∈ e, v ∈ largePoints A (σ.graph (N₁ n))}.ncard : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => probOrder_nonneg _) ?_ hbound
    filter_upwards [hadm₁, hadm₂, hs.eventually_const_lt hε, hs.eventually_lt_const
      (by linarith : ε < ε + 1), hL.eventually_const_lt hL', eventually_ge_atTop 2]
      with n hn₁ hn₂ hs0 hs1 hLn hn2
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have h12 : N₁ n ≤ N₂ n := by
      rw [lt_div_iff₀ hn0, zero_mul, sub_pos] at hs0
      exact_mod_cast hs0.le
    have hsc : ((N₂ n - N₁ n : ℕ) : ℝ) = N₂ n - N₁ n := Nat.cast_sub h12
    refine Section9.probOrder_two_steps_le h12 hn₂
      (fun G => |((largePoints A G).ncard : ℝ) - n * φ| < τ * (n * φ))
      (fun G G' => ¬ ε * (1 - 3 * τ) * φ ^ 2 * n ≤ ({e ∈ G'.edgeSet \ G.edgeSet |
        ∀ v ∈ e, v ∈ largePoints A G}.ncard : ℝ)) (by positivity) fun G hG hE => ?_
    set s := N₂ n - N₁ n with hsdef
    set P := newPairsIn G (largePoints A G)
    set H := (largePoints A G).ncard with hH
    have hP : P ⊆ newPairs G := newPairsIn_subset _ _
    have hU : #(newPairs G) = n.choose 2 - N₁ n := card_newPairs hG
    have hsU : s ≤ #(newPairs G) := by rw [hU]; omega
    have hs0' : (0 : ℝ) < s := by
      rw [lt_div_iff₀ hn0, zero_mul] at hs0; rw [hsc]; exact hs0
    have hU0 : (0 : ℝ) < #(newPairs G) := by
      have : (s : ℝ) ≤ #(newPairs G) := by exact_mod_cast hsU
      linarith
    -- the lower bound for the mean value
    have hmean : (ε * ((1 - 5 / 2 * τ) * φ ^ 2)) * n ≤ s * #P / #(newPairs G) := by
      have hH1 : (1 - τ) * (n * φ) ≤ H := by linarith [(abs_lt.1 hE).1]
      have hH2 : (H : ℝ) ≤ n := by
        have := Set.ncard_le_card (largePoints A G)
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
        exact_mod_cast this
      have hP1 : (H : ℝ) * (H - 1) / 2 ≤ #P + N₁ n := by
        rw [← Nat.cast_choose_two]; exact_mod_cast le_card_newPairsIn hG (largePoints A G)
      have hUn : (#(newPairs G) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have h7 : (#(newPairs G) : ℝ) ≤ (n.choose 2 : ℕ) := by
          rw [hU]; exact_mod_cast Nat.sub_le _ _
        rw [Nat.cast_choose_two] at h7
        nlinarith
      have hsq : ((1 - τ) * (n * φ)) ^ 2 ≤ (H : ℝ) ^ 2 := by
        refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hH1 2
      have hP2 : (n : ℝ) ^ 2 / 2 * ((1 - τ) ^ 2 * φ ^ 2 - (1 + 2 * ((N₁ n : ℝ) / n)) * (1 / n)) ≤
          #P := by
        have : (n : ℝ) ^ 2 / 2 * ((1 - τ) ^ 2 * φ ^ 2 - (1 + 2 * ((N₁ n : ℝ) / n)) * (1 / n)) =
            ((1 - τ) * (n * φ)) ^ 2 / 2 - n / 2 - N₁ n := by field_simp; ring
        rw [this]
        linarith
      rw [le_div_iff₀ hU0]
      set z := (1 - τ) ^ 2 * φ ^ 2 - (1 + 2 * ((N₁ n : ℝ) / n)) * (1 / n)
      have hs2 : (s : ℝ) = ((N₂ n : ℝ) - N₁ n) / n * n := by
        rw [hsc, div_mul_cancel₀ _ hn0.ne']
      have hl0 : 0 < ε * ((1 - 5 / 2 * τ) * φ ^ 2) :=
        mul_pos hε (mul_pos (by linarith) (by positivity))
      calc ε * ((1 - 5 / 2 * τ) * φ ^ 2) * n * #(newPairs G)
          ≤ ((N₂ n : ℝ) - N₁ n) / n * z * n * ((n : ℝ) ^ 2 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hLn.le hn0.le) hUn (Nat.cast_nonneg _)
              (mul_nonneg (hl0.le.trans hLn.le) hn0.le)
        _ = s * ((n : ℝ) ^ 2 / 2 * z) := by rw [hs2]; ring
        _ ≤ s * #P := mul_le_mul_of_nonneg_left hP2 hs0'.le
    have h3 := Section9.probNew_card_inter_lt_le hP hsU (a := a * n) (by positivity)
    refine ((probNew_mono fun S _ hS h => ?_).trans h3).trans ?_
    · rw [ncard_new_edges_in hS, not_le] at h
      refine h.le.trans ?_
      have : ε * (1 - 3 * τ) * φ ^ 2 * n = ε * ((1 - 5 / 2 * τ) * φ ^ 2) * n - a * n := by
        rw [ha]; ring
      linarith
    · have h4 : (s : ℝ) * #P / #(newPairs G) ≤ (ε + 1) * n := by
        refine (div_le_of_le_mul₀ hU0.le hs0'.le (mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_le_card hP) hs0'.le)).trans ?_
        rw [div_lt_iff₀ hn0] at hs1
        rw [hsc]; exact hs1.le
      calc s * #P / #(newPairs G) / (a * n) ^ 2 ≤ (ε + 1) * n / (a * n) ^ 2 :=
            div_le_div_of_nonneg_right h4 (by positivity)
        _ = (ε + 1) / a ^ 2 * (1 / n) := by field_simp
  have h6 := hbad.const_sub 1
  rw [sub_zero] at h6
  refine h6.congr fun n => ?_
  rw [probOrder_not, sub_sub_cancel]

/-! ### The divisions of `𝓗(A)` -/

/-- The number of the components of more than `A` points is at most `H / A`, and at most `H`, where
`H` is the number of the points of these components. -/
private theorem card_large_components_mul_le {n : ℕ} (G : SimpleGraph (Fin n)) (A : ℝ)
    (𝒞 : Finset G.ConnectedComponent) (h𝒞 : ∀ C, C ∈ 𝒞 ↔ A < C.supp.ncard) :
    (#𝒞 : ℝ) * max 1 A ≤ (largePoints A G).ncard := by
  classical
  have h1 : (largePoints A G).ncard = ∑ C ∈ 𝒞, C.supp.ncard := by
    rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (t := 𝒞)]
    · refine sum_congr rfl fun C hC => ?_
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext v
      simp only [mem_filter, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      change A < (G.connectedComponentMk v).supp.ncard
      rw [h]; exact (h𝒞 C).1 hC
    · intro v hv
      have hv : v ∈ largePoints A G := by simpa using hv
      exact mem_coe.2 ((h𝒞 _).2 hv)
  rw [h1, ← nsmul_eq_mul, ← sum_const]
  push_cast
  exact sum_le_sum fun C hC => max_le (by exact_mod_cast Section9.ncard_supp_pos C)
    ((h𝒞 C).1 hC).le

/-- **(9.12)** (`eq:9.12`). Let `𝓗` be the set of the `H` points of the components of `Γ_{n,N₁}`
with more than `A` points, and let `Γ*` be the graph formed by the points of `𝓗` and by the edges of
`Γ_{n,N₂}` that connect two of them. The probability that at least `m` of the new edges connect two
points of `𝓗`, and that nevertheless no component of `Γ*` has more than `(1 - δ) H` points, is at
most `2^{H/A} (1 - δ/2)^m`. There are at most `2^{H/A}` divisions of `𝓗` of the kind (9.10), and for
each of them (9.11) bounds the probability that no new edge connects its two parts.

The paper has only `H / A` as a bound for the number of the components. For `A < 1` it is replaced
here by `H`: each component has at least one point. -/
theorem equation9_12 {n s : ℕ} (G : SimpleGraph (Fin n)) {A δ m : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hH : (largePoints A G).Nonempty) :
    probNew s G (fun S => m ≤ ({e ∈ (G ⊔ SimpleGraph.fromEdgeSet S).edgeSet \ G.edgeSet |
        ∀ v ∈ e, v ∈ largePoints A G}.ncard : ℝ) ∧
      ∀ C : ((G ⊔ SimpleGraph.fromEdgeSet S).induce (largePoints A G)).ConnectedComponent,
        (C.supp.ncard : ℝ) ≤ (1 - δ) * (largePoints A G).ncard) ≤
      2 ^ ((largePoints A G).ncard / max 1 A) * (1 - δ / 2) ^ m := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  let 𝒞 : Finset G.ConnectedComponent := {C | A < C.supp.ncard}
  have h𝒞 : ∀ C, C ∈ 𝒞 ↔ A < C.supp.ncard := fun C => by simp [𝒞]
  set P := newPairsIn G (largePoints A G)
  set H := (largePoints A G).ncard with hHdef
  -- the two parts of the division that a set `t` of components defines
  let W' : Finset G.ConnectedComponent → Finset (Fin n) := fun t =>
    {v | G.connectedComponentMk v ∈ t}
  let W'' : Finset G.ConnectedComponent → Finset (Fin n) := fun t =>
    {v | G.connectedComponentMk v ∈ 𝒞 \ t}
  let X : Finset G.ConnectedComponent → Finset (Sym2 (Fin n)) := fun t =>
    (W' t ×ˢ W'' t).image fun p => s(p.1, p.2)
  let 𝒯 : Finset (Finset G.ConnectedComponent) :=
    {t ∈ 𝒞.powerset | (H : ℝ) * (δ / 2) ≤ min (#(W' t) : ℝ) #(W'' t)}
  have hq0 : 0 < 1 - δ / 2 := by linarith
  have hdisj : ∀ t, Disjoint (W' t) (W'' t) := fun t => disjoint_left.2 fun v hv hv' => by
    simp only [W', W'', mem_filter, mem_univ, true_and, Finset.mem_sdiff] at hv hv'
    exact hv'.2 hv
  have hlarge : ∀ v, v ∈ largePoints A G ↔ G.connectedComponentMk v ∈ 𝒞 := fun v => (h𝒞 _).symm
  -- for each division, the probability that no new edge connects its parts
  have h1 : ∀ t ∈ 𝒯, probNew s G (fun S => m ≤ #(S ∩ P) ∧ Disjoint S (X t)) ≤
      (1 - δ / 2) ^ m := fun t ht => by
    obtain ⟨ht𝒞, htH⟩ := mem_filter.1 ht
    rw [mem_powerset] at ht𝒞
    have hWH : #(W' t) + #(W'' t) = H := by
      rw [← card_union_of_disjoint (hdisj t), hHdef, Set.ncard_eq_toFinset_card']
      congr 1
      ext v
      simp only [W', W'', mem_union, mem_filter, mem_univ, true_and, Finset.mem_sdiff,
        Set.mem_toFinset, hlarge]
      constructor
      · rintro (h | h)
        · exact ht𝒞 h
        · exact h.1
      · intro h
        by_cases h' : G.connectedComponentMk v ∈ t
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
    have hXP : X t ⊆ P := fun e he => by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 he
      obtain ⟨hu, hv⟩ := mem_product.1 huv
      simp only [W', W'', mem_filter, mem_univ, true_and, Finset.mem_sdiff] at hu hv
      have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v := fun h => hv.2 (h ▸ hu)
      refine mem_newPairsIn.2 ⟨mem_newPairs_iff.2 ⟨mem_pairs.2 fun h => ?_, fun h => ?_⟩, ?_⟩
      · exact hne (congrArg _ (Sym2.mk_isDiag_iff.1 h))
      · exact hne (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (SimpleGraph.mem_edgeSet _ |>.1 h))
      · intro w hw
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact (hlarge _).2 (ht𝒞 hu)
        · exact (hlarge _).2 hv.1
    refine Section9.probNew_card_inter_disjoint_le (newPairsIn_subset _ _) hXP hq0 (by linarith) ?_
    -- the inequality (9.11)
    have h2 := equation9_11 (h' := #(W' t)) (h'' := #(W'' t)) hδ hδ' (by rwa [hWH])
    have h3 : ((#(W' t)).choose 2 : ℝ) + (#(W'' t)).choose 2 ≤
        (1 - δ / 2) * (#(W' t) + #(W'' t)).choose 2 := by
      rcases Nat.eq_zero_or_pos ((#(W' t) + #(W'' t)).choose 2) with h0 | h0
      · have h4 := Nat.choose_le_choose 2 (Nat.le_add_right #(W' t) #(W'' t))
        have h5 := Nat.choose_le_choose 2 (Nat.le_add_left #(W'' t) #(W' t))
        rw [h0] at h4 h5 ⊢
        rw [Nat.le_zero.1 h4, Nat.le_zero.1 h5]; simp
      · rw [← div_le_iff₀ (by exact_mod_cast h0)]
        exact h2.1.trans (h2.2.1.le.trans h2.2.2)
    have h4 : (#P : ℝ) ≤ (#(W' t) + #(W'' t)).choose 2 := by
      rw [hWH]; exact_mod_cast card_newPairsIn_le G (largePoints A G)
    have h5 : (#(X t) : ℝ) = (#(W' t) + #(W'' t)).choose 2 - (#(W' t)).choose 2 -
        (#(W'' t)).choose 2 := by
      rw [Section9.card_pairs_between (hdisj t), Nat.cast_choose_two, Nat.cast_choose_two,
        Nat.cast_choose_two]
      push_cast; ring
    rw [h5]
    nlinarith
  -- each of these events happens for some division
  have h2 : probNew s G (fun S => m ≤ ({e ∈ (G ⊔ SimpleGraph.fromEdgeSet S).edgeSet \ G.edgeSet |
        ∀ v ∈ e, v ∈ largePoints A G}.ncard : ℝ) ∧
      ∀ C : ((G ⊔ SimpleGraph.fromEdgeSet S).induce (largePoints A G)).ConnectedComponent,
        (C.supp.ncard : ℝ) ≤ (1 - δ) * (largePoints A G).ncard) ≤
      probNew s G fun S => ∃ t ∈ 𝒯, m ≤ #(S ∩ P) ∧ Disjoint S (X t) := by
    refine probNew_mono fun S _ hS h => ?_
    obtain ⟨hm, hC⟩ := h
    rw [ncard_new_edges_in hS] at hm
    obtain ⟨H', H'', hun, hdis, hmin, -, hadj, hcomp⟩ := equation9_10 le_sup_left hδ hH hC
    let t : Finset G.ConnectedComponent := {C ∈ 𝒞 | C.supp ⊆ H'}
    have hH' : H' = W' t := by
      ext v
      simp only [W', t, coe_filter, mem_univ, true_and, mem_filter, Set.mem_ofPred_eq]
      constructor
      · intro hv
        refine ⟨(hlarge v).1 (hun ▸ Or.inl hv), (hcomp (G.connectedComponentMk v)).1.resolve_right
          fun h => Set.disjoint_left.1 h rfl hv⟩
      · exact fun h => h.2 rfl
    have hH'' : H'' = W'' t := by
      ext v
      have h1 : v ∈ H'' ↔ v ∈ largePoints A G ∧ v ∉ H' := by
        rw [← hun]
        exact ⟨fun h => ⟨Or.inr h, fun h' => Set.disjoint_left.1 hdis h' h⟩,
          fun h => h.1.resolve_left h.2⟩
      rw [h1, hH', hlarge]
      simp [W', W'']
    refine ⟨t, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩, hm, ?_⟩
    · rwa [hH', hH'', Set.ncard_coe_finset, Set.ncard_coe_finset] at hmin
    · refine disjoint_left.2 fun e he heX => ?_
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 heX
      obtain ⟨hu, hv⟩ := mem_product.1 huv
      refine hadj u (hH' ▸ mem_coe.2 hu) v (hH'' ▸ mem_coe.2 hv) ?_
      rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
      exact Or.inr ⟨mem_coe.2 he, fun h => disjoint_left.1 (hdisj t) hu (h ▸ hv)⟩
  refine h2.trans ((probNew_exists_le _ _ _ _).trans ((sum_le_card_nsmul _ _ _ h1).trans ?_))
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- the number of the divisions
  have h3 : #𝒯 ≤ 2 ^ #𝒞 := (card_filter_le _ _).trans_eq (card_powerset _)
  have h4 : (#𝒞 : ℝ) ≤ H / max 1 A := by
    rw [le_div_iff₀ (lt_max_of_lt_left one_pos)]
    exact card_large_components_mul_le G A 𝒞 h𝒞
  calc (#𝒯 : ℝ) ≤ 2 ^ #𝒞 := by exact_mod_cast h3
    _ = (2 : ℝ) ^ (#𝒞 : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h4

/-- The inequality (9.13) of the paper: when `H` is near `n f`, `f = f(A, c - ε)`, the bound of
(9.12) with `m = ε (1 - 3τ) f² n` is at most
`exp(n f ((1 + τ) (log 2) / A - ε (1 - 3τ) f δ / 2))`. -/
private theorem bound_le_exp {B H n φ ε τ δ : ℝ} (hB : 0 < B) (hδ' : δ < 1)
    (hH : H ≤ (1 + τ) * (n * φ)) (hm : 0 ≤ ε * (1 - 3 * τ) * φ ^ 2 * n) :
    (2 : ℝ) ^ (H / B) * (1 - δ / 2) ^ (ε * (1 - 3 * τ) * φ ^ 2 * n) ≤
      Real.exp (n * φ * ((1 + τ) * Real.log 2 / B - ε * (1 - 3 * τ) * φ * δ / 2)) := by
  have h1 : 1 - δ / 2 ≤ Real.exp (-(δ / 2)) := by
    have := Real.add_one_le_exp (-(δ / 2)); linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (2 : ℝ) ^ (H / B) * (1 - δ / 2) ^ (ε * (1 - 3 * τ) * φ ^ 2 * n)
      ≤ Real.exp (Real.log 2 * ((1 + τ) * (n * φ) / B)) *
          Real.exp (-(δ / 2) * (ε * (1 - 3 * τ) * φ ^ 2 * n)) := by
        refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
        · rw [Real.rpow_def_of_pos (by norm_num)]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hH hB.le) hlog.le)
        · rw [Real.exp_mul]
          exact Real.rpow_le_rpow (by linarith) h1 hm
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The condition (9.14) of the paper for `τ = 1/10`: when `A ≥ 50 / (ε² δ²)`, then
`A ε δ (1 - 3τ) f(A, c - ε) > (1 + τ) log 4`, where `A` is replaced by `1` if it is smaller. By
(9.15a), and because `f(A, c)` increases with `c`, `f(A, c - ε) ≥ f(A, 1/2) ≥ 1 / (2√A)` for
`A ≥ 1`; for `A < 1`, `f(A, c - ε) = 1`. -/
private theorem condition9_14 {c ε δ A : ℝ} (hε : 0 < ε) (hc : 1 / 2 ≤ c - ε) (hδ : 0 < δ)
    (hA : 50 / (ε ^ 2 * δ ^ 2) ≤ A) :
    (1 + 1 / 10) * Real.log 4 < max 1 A * ε * δ * (1 - 3 * (1 / 10)) * f A (c - ε) := by
  have hlog : Real.log 4 < 1.4 := by
    have h1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    rw [h1]; linarith
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  rw [div_le_iff₀ (by positivity)] at hA
  have hA0 : 0 < A := by
    by_contra h
    have : A * (ε ^ 2 * δ ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  rcases lt_or_ge A 1 with h1 | h1
  · -- there is no component of at most `A` points
    have hf : f A (c - ε) = 1 := by rw [f, Nat.floor_eq_zero.2 h1]; simp
    have h7 : 7 ≤ ε * δ := by
      refine abs_le_of_sq_le_sq' ?_ hεδ.le |>.2
      nlinarith [mul_pos (pow_pos hε 2) (pow_pos hδ 2)]
    rw [hf, max_eq_left h1.le]
    nlinarith
  · have hf := (Section9.one_div_le_f_half h1).trans (Section9.f_mono (A := A) le_rfl hc)
    have hs : 0 < √A := Real.sqrt_pos.2 hA0
    have hss : √A * √A = A := Real.mul_self_sqrt hA0.le
    have h7 : 7 ≤ √A * (ε * δ) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      calc (7 : ℝ) ^ 2 ≤ A * (ε ^ 2 * δ ^ 2) := by linarith
        _ = (√A * (ε * δ)) ^ 2 := by rw [mul_pow, pow_two (√A), hss]; ring
    rw [max_eq_right h1]
    calc (1 + 1 / 10) * Real.log 4 < 7 * (1 - 3 * (1 / 10)) / 2 := by linarith
      _ ≤ √A * (ε * δ) * (1 - 3 * (1 / 10)) / 2 := by linarith
      _ = A * ε * δ * (1 - 3 * (1 / 10)) * (1 / (2 * √A)) := by
          nth_rewrite 2 [← hss]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

/-- **Theorem 9a** (`thm:9a`). Let `N₁(n) ~ (c - ε) n` and `N₂(n) ~ cn`, where `ε > 0` and
`c - ε ≥ 1/2`. For any `δ` with `0 < δ < 1`, provided that `A ≥ 50 / (ε² δ²)`, with probability
tending to `1` more than `(1 - δ) H_{n,N₁(n)}(A)` of the points of `𝓗_{n,N₁(n)}(A)` are contained in
the same component of `Γ_{n,N₂(n)}`.

Departure from the paper: for `c - ε > 1/2` the paper takes the condition (9.14) from
`f(A, c - ε) ≥ G(c - ε) > 0`, which does not give it for all `A ≥ 50 / (ε² δ²)`. It is taken here
from (9.15a), because `f(A, c)` increases with `c` for `c ≥ 1/2`. For `A < 1`, where (9.14) can
fail, the bound `H / A` for the number of components in (9.12) is replaced by `H`. -/
theorem theorem9a {c ε δ A : ℝ} (hε : 0 < ε) (hc : 1 / 2 ≤ c - ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (hA : 50 / (ε ^ 2 * δ ^ 2) ≤ A) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 (c - ε)))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => probOrder n fun σ => ∃ C : (σ.graph (N₂ n)).ConnectedComponent,
      (1 - δ) * (largePoints A (σ.graph (N₁ n))).ncard <
        (largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard) atTop (𝓝 1) := by
  classical
  have hcε : 0 < c - ε := by linarith
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hadm₁ := Section9.admissible_of_tendsto h₁
  have hadm₂ := Section9.admissible_of_tendsto h₂
  have hφ0 := f_pos (A := A) hcε
  have h14 := condition9_14 hε hc hδ hA
  set φ := f A (c - ε) with hφ
  set B := max 1 A with hBdef
  have hB : 0 < B := lt_max_of_lt_left one_pos
  -- the exponent in (9.13)
  set κ := φ * ((1 + 1 / 10) * Real.log 2 / B - ε * (1 - 3 * (1 / 10)) * φ * δ / 2) with hκ
  have hκ0 : κ < 0 := by
    refine mul_neg_of_pos_of_neg hφ0 ?_
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4] at h14
    rw [sub_neg, div_lt_iff₀ hB]
    linarith
  let E₁ : ∀ n, SimpleGraph (Fin n) → Prop := fun n G =>
    |((largePoints A G).ncard : ℝ) - n * φ| < 1 / 10 * (n * φ)
  let E₂ : ∀ n, SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop := fun n G G' =>
    ε * (1 - 3 * (1 / 10)) * φ ^ 2 * n ≤
      ({e ∈ G'.edgeSet \ G.edgeSet | ∀ v ∈ e, v ∈ largePoints A G}.ncard : ℝ)
  -- the event contrary to (9.9)
  let E₃ : ∀ n, SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop := fun n G G' =>
    ∀ C : (G'.induce (largePoints A G)).ConnectedComponent,
      (C.supp.ncard : ℝ) ≤ (1 - δ) * (largePoints A G).ncard
  have h5 : Tendsto (fun n => prob n (N₁ n) fun G => ¬ E₁ n G) atTop (𝓝 0) :=
    (Section9.tendsto_prob_one_iff hadm₁).1 (equation9_5 hcε h₁ hA0 (by norm_num))
  have h6 : Tendsto (fun n => probOrder n fun σ => ¬ E₂ n (σ.graph (N₁ n)) (σ.graph (N₂ n))) atTop
      (𝓝 0) := by
    have := (equation9_6 hε hcε hA0 (by norm_num : (0 : ℝ) < 1 / 10) h₁ h₂).const_sub 1
    rw [sub_self] at this
    exact this.congr fun n => (probOrder_not _).symm
  -- the limit (9.15)
  have h15 : Tendsto (fun n : ℕ => Real.exp (n * κ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hκ0)
  have hbad : Tendsto (fun n => probOrder n fun σ => ¬ ∃ C : (σ.graph (N₂ n)).ConnectedComponent,
      (1 - δ) * (largePoints A (σ.graph (N₁ n))).ncard <
        (largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard) atTop (𝓝 0) := by
    have hlim := h6.add (h5.add h15)
    rw [add_zero, add_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => probOrder_nonneg _) ?_ hlim
    filter_upwards [hadm₂, eventually_ge_atTop 1, h₁.eventually_lt_const
      (by linarith : c - ε < c - ε / 2), h₂.eventually_const_lt (by linarith : c - ε / 2 < c)]
      with n hn₂ hn1 hN1 hN2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h12 : N₁ n ≤ N₂ n := by
      have := hN1.trans hN2
      rw [div_lt_div_iff_of_pos_right hn0] at this
      exact_mod_cast this.le
    refine le_trans (probOrder_mono fun σ hσ => ?_) ((probOrder_or_le _ _).trans
      (add_le_add_right (Section9.probOrder_two_steps_le h12 hn₂ (E₁ n)
        (fun G G' => E₂ n G G' ∧ E₃ n G G') (Real.exp_pos _).le fun G hG hE => ?_) _))
    · -- a component of `Γ*` is contained in a component of `Γ_{n,N₂}`
      by_cases h2 : E₂ n (σ.graph (N₁ n)) (σ.graph (N₂ n))
      · refine Or.inr ⟨h2, fun D => ?_⟩
        by_contra hD
        rw [not_le] at hD
        refine hσ ?_
        obtain ⟨w, hw⟩ := D.nonempty_supp
        refine ⟨(σ.graph (N₂ n)).connectedComponentMk w, hD.trans_le ?_⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        norm_cast
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨u.2, ?_⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact (D.reachable_of_mem_supp hu hw).map (SimpleGraph.Embedding.induce _).toHom
      · exact Or.inl h2
    · -- (9.12) and (9.13)
      have hE' := abs_lt.1 hE
      have hnφ : 0 < n * φ := mul_pos hn0 hφ0
      have hH : (largePoints A G).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have : (0 : ℝ) < (largePoints A G).ncard := by linarith [hE'.1]
        exact_mod_cast this
      refine (equation9_12 G hδ hδ' hH).trans ((bound_le_exp hB hδ'
        (by linarith [hE'.2]) (by positivity)).trans_eq ?_)
      rw [hκ]; congr 1; ring
  have h7 := hbad.const_sub 1
  rw [sub_zero] at h7
  refine h7.congr fun n => ?_
  rw [probOrder_not, sub_sub_cancel]

end Erdos1960
