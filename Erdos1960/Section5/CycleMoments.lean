module

public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section3.Moments
public import Erdos1960.Section5.ShortCycles
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 5: the sieve for the cycles of bounded order

For `N ~ cn` the number of the cycles whose order belongs to a finite set `I` has in the limit a
Poisson distribution. Its `r`-th binomial moment is a sum over the sets of `r` cycles. The sets of
cycles without common edges give `λ^r / r!`, and the contribution of the other ones tends to `0`,
because their cycles have together more edges than points. The cycles of order at most `A` are the
case `I = {3, …, A}`. -/

@[expose] public section

namespace Erdos1960.ShortCycles

open Finset Filter Topology Asymptotics

/-! ### Elementary symmetric functions -/

section esymm

variable {ι : Type*} [DecidableEq ι]

/-- The sum of the products of `r` of the numbers `a i`. -/
private noncomputable def symSum (a : ι → ℝ) (S : Finset ι) (r : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard r, ∏ i ∈ T, a i

omit [DecidableEq ι] in
private theorem symSum_zero (a : ι → ℝ) (S : Finset ι) : symSum a S 0 = 1 := by
  simp [symSum]

private theorem symSum_insert (a : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) (r : ℕ) :
    symSum a (insert i S) (r + 1) = symSum a S (r + 1) + a i * symSum a S r := by
  have hT : ∀ T ∈ S.powersetCard r, i ∉ T := fun T hT h => hi ((mem_powersetCard.1 hT).1 h)
  rw [symSum, powersetCard_succ_insert hi, sum_union, sum_image, symSum, symSum, mul_sum]
  · congr 1
    exact sum_congr rfl fun T h => prod_insert (hT T h)
  · intro T h T' h' hTT
    rw [← erase_insert (hT T h), ← erase_insert (hT T' h')]
    exact congrArg (fun U => erase U i) hTT
  · rw [disjoint_left]
    intro T h h'
    obtain ⟨U, -, rfl⟩ := mem_image.1 h'
    exact hi ((mem_powersetCard.1 h).1 (mem_insert_self _ _))

private theorem symSum_erase (a : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) (r : ℕ) :
    symSum a S (r + 1) = symSum a (S.erase i) (r + 1) + a i * symSum a (S.erase i) r := by
  have := symSum_insert a (notMem_erase i S) r
  rwa [insert_erase hi] at this

private theorem succ_mul_symSum (a : ι → ℝ) (S : Finset ι) (r : ℕ) :
    ((r : ℝ) + 1) * symSum a S (r + 1) = ∑ i ∈ S, a i * symSum a (S.erase i) r := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    have : powersetCard (r + 1) (∅ : Finset ι) = ∅ := powersetCard_eq_empty.2 (by simp)
    simp [symSum, this]
  | insert j S hj ih =>
    rw [sum_insert hj, erase_insert hj, symSum_insert a hj]
    have h1 : ∀ i ∈ S, (insert j S).erase i = insert j (S.erase i) := fun i hi =>
      erase_insert_of_ne fun h => hj (h ▸ hi)
    cases r with
    | zero =>
      have := ih 0
      simp only [symSum_zero, mul_one, Nat.cast_zero, zero_add, one_mul] at this ⊢
      linarith
    | succ r =>
      have h2 : ∑ i ∈ S, a i * symSum a ((insert j S).erase i) (r + 1) =
          ∑ i ∈ S, a i * symSum a (S.erase i) (r + 1) +
            a j * ∑ i ∈ S, a i * symSum a (S.erase i) r := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [h1 i hi, symSum_insert a fun h => hj (mem_of_mem_erase h)]
        ring
      rw [h2, ← ih (r + 1), ← ih r]
      push_cast
      ring

private theorem symSum_erase_le {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset ι) (i : ι) (r : ℕ) :
    symSum a (S.erase i) r ≤ symSum a S r :=
  sum_le_sum_of_subset_of_nonneg (powersetCard_mono (erase_subset _ _))
    fun _ _ _ => prod_nonneg fun i _ => ha i

private theorem succ_mul_symSum_le {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset ι) (r : ℕ) :
    ((r : ℝ) + 1) * symSum a S (r + 1) ≤ (∑ i ∈ S, a i) * symSum a S r := by
  rw [succ_mul_symSum, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (symSum_erase_le ha S i r) (ha i)

private theorem le_succ_mul_symSum {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (S : Finset ι) (r : ℕ) :
    (∑ i ∈ S, a i) * symSum a S (r + 1) - (∑ i ∈ S, a i ^ 2) * symSum a S r ≤
      (((r + 1 : ℕ) : ℝ) + 1) * symSum a S (r + 1 + 1) := by
  rw [succ_mul_symSum, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h1 := symSum_erase a hi r
  have h2 : a i ^ 2 * symSum a (S.erase i) r ≤ a i ^ 2 * symSum a S r :=
    mul_le_mul_of_nonneg_left (symSum_erase_le ha S i r) (sq_nonneg _)
  rw [h1] at *
  nlinarith

end esymm

/-- If the sum of the numbers tends to `λ` and the sum of their squares to `0`, the elementary
symmetric function of order `r` tends to `λ^r / r!`. -/
private theorem tendsto_symSum {ι : ℕ → Type*} [∀ n, DecidableEq (ι n)] {a : ∀ n, ι n → ℝ}
    (ha : ∀ n i, 0 ≤ a n i) {S : ∀ n, Finset (ι n)} {l : ℝ}
    (h1 : Tendsto (fun n => ∑ i ∈ S n, a n i) atTop (𝓝 l))
    (h2 : Tendsto (fun n => ∑ i ∈ S n, a n i ^ 2) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun n => symSum (a n) (S n) r) atTop (𝓝 (l ^ r / r.factorial)) := by
  have key : ∀ r, Tendsto (fun n => symSum (a n) (S n) r) atTop (𝓝 (l ^ r / r.factorial)) ∧
      Tendsto (fun n => symSum (a n) (S n) (r + 1)) atTop
        (𝓝 (l ^ (r + 1) / (r + 1).factorial)) := by
    intro r
    induction r with
    | zero =>
      constructor
      · simp [symSum_zero]
      · have : ∀ n, symSum (a n) (S n) 1 = ∑ i ∈ S n, a n i := fun n => by
          have := succ_mul_symSum (a n) (S n) 0
          simpa [symSum_zero] using this
        simpa [this] using h1
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      have hup : Tendsto (fun n => (∑ i ∈ S n, a n i) * symSum (a n) (S n) (r + 1) /
          (((r + 1 : ℕ) : ℝ) + 1)) atTop
          (𝓝 (l * (l ^ (r + 1) / (r + 1).factorial) / (((r + 1 : ℕ) : ℝ) + 1))) :=
        (h1.mul ih.2).div_const _
      have hlo : Tendsto (fun n => ((∑ i ∈ S n, a n i) * symSum (a n) (S n) (r + 1) -
          (∑ i ∈ S n, a n i ^ 2) * symSum (a n) (S n) r) / (((r + 1 : ℕ) : ℝ) + 1)) atTop
          (𝓝 ((l * (l ^ (r + 1) / (r + 1).factorial) - 0 * (l ^ r / r.factorial)) /
            (((r + 1 : ℕ) : ℝ) + 1))) :=
        ((h1.mul ih.2).sub (h2.mul ih.1)).div_const _
      rw [zero_mul, sub_zero] at hlo
      have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
      have hlim : l * (l ^ (r + 1) / (r + 1).factorial) / (((r + 1 : ℕ) : ℝ) + 1) =
          l ^ (r + 1 + 1) / (r + 1 + 1).factorial := by
        rw [Nat.factorial_succ (r + 1)]
        have : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      rw [hlim] at hup hlo
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n => ?_) fun n => ?_
      · rw [div_le_iff₀ hr, mul_comm (symSum _ _ _)]
        exact le_succ_mul_symSum (ha n) (S n) r
      · rw [le_div_iff₀ hr, mul_comm (symSum _ _ _)]
        exact succ_mul_symSum_le (ha n) (S n) (r + 1)
  exact (key r).1

/-! ### The cycles of given orders -/

variable {n N : ℕ}

/-- The cycles whose order belongs to `I`. -/
noncomputable def cyclesOfOrders (n : ℕ) (I : Finset ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  I.biUnion (cycleSets n)

/-- The number of the edges of a cycle is its order. -/
theorem mem_cyclesOfOrders {I : Finset ℕ} {Z : Finset (Sym2 (Fin n))} :
    Z ∈ cyclesOfOrders n I ↔ #Z ∈ I ∧ Z ∈ cycleSets n #Z := by
  rw [cyclesOfOrders, mem_biUnion]
  constructor
  · rintro ⟨k, hk, hZ⟩
    have := card_of_mem_cycleSets hZ
    subst this
    exact ⟨hk, hZ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2⟩

open Classical in
/-- The number of the cycles whose order belongs to `I`. -/
theorem sum_cycleCount_eq_card_of_orders {I : Finset ℕ} (hI : ∀ k ∈ I, 3 ≤ k)
    (G : SimpleGraph (Fin n)) :
    ∑ k ∈ I, cycleCount k G = #((cyclesOfOrders n I).filter fun Z : Finset (Sym2 (Fin n)) =>
      (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
  rw [cyclesOfOrders, filter_biUnion, card_biUnion]
  · exact sum_congr rfl fun k hk => cycleCount_eq_card (hI k hk) G
  · intro k _ k' _ hkk
    rw [Function.onFun, disjoint_left]
    intro Z hZ hZ'
    exact hkk ((card_of_mem_cycleSets (mem_filter.1 hZ).1).symm.trans
      (card_of_mem_cycleSets (mem_filter.1 hZ').1))

/-- The mean number of the cycles whose order belongs to `I`. -/
theorem mean_sum_cycleCount_of_orders (n N : ℕ) {I : Finset ℕ} (hI : ∀ k ∈ I, 3 ≤ k) :
    mean n N (fun G => ((∑ k ∈ I, cycleCount k G : ℕ) : ℝ)) =
      ∑ Z ∈ cyclesOfOrders n I, edgeProb n N #Z := by
  classical
  simp only [sum_cycleCount_eq_card_of_orders hI]
  rw [mean_card]
  exact sum_congr rfl fun Z hZ =>
    prob_subset_eq_edgeProb (subset_pairs_of_mem_cycleSets (mem_cyclesOfOrders.1 hZ).2)

/-! ### Cycles with common edges -/

variable {I : Finset ℕ} {A : ℕ}

private theorem card_endpoints_biUnion_le (hA : ∀ k ∈ I, k ≤ A) {r : ℕ}
    {T : Finset (Finset (Sym2 (Fin n)))} (hT : T ∈ (cyclesOfOrders n I).powersetCard r) :
    #(endpoints (T.biUnion id)) ≤ r * A := by
  obtain ⟨hTC, hTr⟩ := mem_powersetCard.1 hT
  have h1 : endpoints (T.biUnion id) ⊆ T.biUnion endpoints := by
    intro v hv
    obtain ⟨e, he, hv⟩ := mem_endpoints.1 hv
    obtain ⟨Z, hZ, he⟩ := mem_biUnion.1 he
    exact mem_biUnion.2 ⟨Z, hZ, mem_endpoints.2 ⟨e, he, hv⟩⟩
  refine (card_le_card h1).trans ?_
  rw [← hTr]
  refine card_biUnion_le_card_mul _ _ _ fun Z hZ => ?_
  obtain ⟨h2, h3⟩ := mem_cyclesOfOrders.1 (hTC hZ)
  rw [card_endpoints_of_mem_cycleSets h3]
  exact hA _ h2

open Classical in
/-- The contribution of the sets of `r` cycles with orders in `I`, two of which have a common edge,
to the `r`-th binomial moment. The orders in `I` are at most `A`. -/
private theorem sum_overlapping_le (h : N ≤ n.choose 2) (hA : ∀ k ∈ I, k ≤ A) (r : ℕ) :
    ∑ T ∈ (cyclesOfOrders n I).powersetCard r with
        ¬ ∀ Z ∈ T, ∀ Z' ∈ T, Z ≠ Z' → Disjoint Z Z', edgeProb n N #(T.biUnion id) ≤
      ∑ v ∈ range (r * A + 1), 2 ^ 2 ^ ((r * A + 1) * (r * A + 1)) * ((N : ℝ) / n.choose 2) *
        (n * ((N : ℝ) / n.choose 2)) ^ v := by
  set q : ℝ := (N : ℝ) / n.choose 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := div_choose_le_one h
  set R := r * A with hR
  set K : ℝ := 2 ^ 2 ^ ((R + 1) * (R + 1)) with hK
  set F := {T ∈ (cyclesOfOrders n I).powersetCard r |
    ¬ ∀ Z ∈ T, ∀ Z' ∈ T, Z ≠ Z' → Disjoint Z Z'} with hF
  have hle : ∀ T ∈ F, edgeProb n N #(T.biUnion id) ≤ q ^ (#(endpoints (T.biUnion id)) + 1) := by
    intro T hT
    obtain ⟨hT, hd⟩ := mem_filter.1 hT
    push Not at hd
    obtain ⟨Z, hZ, Z', hZ', hne, hd⟩ := hd
    refine (edgeProb_le h _).trans (pow_le_pow_of_le_one hq0 hq1 ?_)
    exact card_endpoints_lt (fun Z hZ => ⟨_, (mem_cyclesOfOrders.1
      ((mem_powersetCard.1 hT).1 hZ)).2⟩) hZ hZ' hne hd
  have hmaps : ∀ T ∈ F, endpoints (T.biUnion id) ∈
      ({W | #W ≤ R} : Finset (Finset (Fin n))) := fun T hT =>
    mem_filter.2 ⟨mem_univ _, card_endpoints_biUnion_le hA (mem_filter.1 hT).1⟩
  -- the sets of cycles with given points
  have hfib : ∀ W ∈ ({W | #W ≤ R} : Finset (Finset (Fin n))),
      ∑ T ∈ F with endpoints (T.biUnion id) = W, edgeProb n N #(T.biUnion id) ≤
        K * q ^ (#W + 1) := by
    intro W hW
    have hW := (mem_filter.1 hW).2
    have hc : #{T ∈ F | endpoints (T.biUnion id) = W} ≤ 2 ^ 2 ^ ((R + 1) * (R + 1)) := by
      calc #{T ∈ F | endpoints (T.biUnion id) = W} ≤ #(W.sym2.powerset.powerset) := by
            refine card_le_card fun T hT => ?_
            have hT := (mem_filter.1 hT).2
            rw [mem_powerset]
            intro Z hZ
            rw [mem_powerset]
            intro e he
            rw [mem_sym2_iff]
            intro v hv
            rw [← hT]
            exact mem_endpoints.2 ⟨e, mem_biUnion.2 ⟨Z, hZ, he⟩, hv⟩
        _ = 2 ^ 2 ^ #W.sym2 := by rw [card_powerset, card_powerset]
        _ ≤ _ := by
            refine Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)
            rw [card_sym2]
            calc (#W + 1).choose 2 ≤ (#W + 1) ^ 2 := Nat.choose_le_pow _ _
              _ ≤ (R + 1) ^ 2 := by gcongr
              _ = _ := sq _
    calc ∑ T ∈ F with endpoints (T.biUnion id) = W, edgeProb n N #(T.biUnion id)
        ≤ ∑ T ∈ F with endpoints (T.biUnion id) = W, q ^ (#W + 1) := by
          refine sum_le_sum fun T hT => ?_
          obtain ⟨hT, hTW⟩ := mem_filter.1 hT
          rw [← hTW]
          exact hle T hT
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hK]
          exact_mod_cast hc
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum hfib).trans ?_
  calc ∑ W : Finset (Fin n) with #W ≤ R, K * q ^ (#W + 1)
      = ∑ W ∈ (univ : Finset (Fin n)).powerset, if #W ≤ R then K * q ^ (#W + 1) else 0 := by
        rw [sum_filter, powerset_univ]
    _ = ∑ v ∈ range (n + 1), (n.choose v : ℝ) * if v ≤ R then K * q ^ (v + 1) else 0 := by
        rw [sum_powerset_apply_card (fun v => if v ≤ R then K * q ^ (v + 1) else 0), card_univ,
          Fintype.card_fin]
        exact sum_congr rfl fun v _ => nsmul_eq_mul _ _
    _ = ∑ v ∈ range (n + 1) with v ≤ R, (n.choose v : ℝ) * (K * q ^ (v + 1)) := by
        rw [sum_filter]
        exact sum_congr rfl fun v _ => by split_ifs <;> simp
    _ ≤ ∑ v ∈ range (R + 1), (n.choose v : ℝ) * (K * q ^ (v + 1)) := by
        refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => by positivity
        exact mem_range.2 (Nat.lt_succ_iff.2 (mem_filter.1 hv).2)
    _ ≤ _ := by
        refine sum_le_sum fun v _ => ?_
        have h1 : (n.choose v : ℝ) ≤ (n : ℝ) ^ v := by exact_mod_cast Nat.choose_le_pow n v
        calc (n.choose v : ℝ) * (K * q ^ (v + 1)) ≤ (n : ℝ) ^ v * (K * q ^ (v + 1)) := by gcongr
          _ = _ := by rw [mul_pow, pow_succ]; ring

/-! ### The binomial moments -/

open Classical in
/-- The `r`-th binomial moment of the number of the cycles whose order belongs to `I`, as a sum over
the sets of `r` cycles. -/
theorem mean_choose_of_orders (n N : ℕ) (hI : ∀ k ∈ I, 3 ≤ k) (r : ℕ) :
    mean n N (fun G => ((∑ k ∈ I, cycleCount k G).choose r : ℝ)) =
      ∑ T ∈ (cyclesOfOrders n I).powersetCard r, edgeProb n N #(T.biUnion id) := by
  simp only [sum_cycleCount_eq_card_of_orders hI]
  rw [mean_choose_card]
  refine sum_congr rfl fun T hT => ?_
  have hTC := (mem_powersetCard.1 hT).1
  rw [← prob_subset_eq_edgeProb (n := n) (N := N) (S := T.biUnion id) (biUnion_subset.2
    fun Z hZ => subset_pairs_of_mem_cycleSets (mem_cyclesOfOrders.1 (hTC hZ)).2)]
  refine prob_congr fun G _ => ?_
  rw [coe_biUnion, Set.iUnion₂_subset_iff]
  rfl

open Classical in
/-- The `r`-th binomial moment of the number of the cycles of order at most `A`, as a sum over the
sets of `r` cycles. -/
theorem mean_choose_short (n N A r : ℕ) :
    mean n N (fun G => ((∑ k ∈ Icc 3 A, cycleCount k G).choose r : ℝ)) =
      ∑ T ∈ (cyclesUpTo n A).powersetCard r, edgeProb n N #(T.biUnion id) :=
  mean_choose_of_orders n N (fun _ hk => (mem_Icc.1 hk).1) r

open Classical in
private theorem mean_choose_of_orders_le (h : N ≤ n.choose 2) (hI : ∀ k ∈ I, 3 ≤ k)
    (hA : ∀ k ∈ I, k ≤ A) (r : ℕ) :
    mean n N (fun G => ((∑ k ∈ I, cycleCount k G).choose r : ℝ)) ≤
      symSum (fun Z => edgeProb n N #Z) (cyclesOfOrders n I) r +
      ∑ v ∈ range (r * A + 1), 2 ^ 2 ^ ((r * A + 1) * (r * A + 1)) * ((N : ℝ) / n.choose 2) *
        (n * ((N : ℝ) / n.choose 2)) ^ v := by
  rw [mean_choose_of_orders n N hI, ← sum_filter_add_sum_filter_not _
    fun T : Finset (Finset (Sym2 (Fin n))) => ∀ Z ∈ T, ∀ Z' ∈ T, Z ≠ Z' → Disjoint Z Z']
  refine add_le_add ?_ (sum_overlapping_le h hA r)
  refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun T _ _ => prod_nonneg fun Z _ => edgeProb_nonneg _ _ _)
  have hc : #(T.biUnion id) = ∑ Z ∈ T, #Z :=
    card_biUnion fun Z hZ Z' hZ' hne => (mem_filter.1 hT).2 Z hZ Z' hZ' hne
  rw [hc]
  exact edgeProb_sum_le h T _

open Classical in
private theorem le_mean_choose_of_orders (h : N ≤ n.choose 2) (hI : ∀ k ∈ I, 3 ≤ k)
    (hA : ∀ k ∈ I, k ≤ A) {r : ℕ} (hN : r * A < N) :
    (1 - ((r * A : ℕ) : ℝ) / N) ^ (r * A) *
        symSum (fun Z => edgeProb n N #Z) (cyclesOfOrders n I) r ≤
      mean n N (fun G => ((∑ k ∈ I, cycleCount k G).choose r : ℝ)) := by
  rw [mean_choose_of_orders n N hI, symSum, mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨hTC, hTr⟩ := mem_powersetCard.1 hT
  set t := ∑ Z ∈ T, #Z with ht
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have htR : t ≤ r * A := by
    rw [ht, ← hTr, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun Z hZ => hA _ (mem_cyclesOfOrders.1 (hTC hZ)).1
  have hbase0 : 0 ≤ 1 - ((r * A : ℕ) : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN0]; exact_mod_cast hN.le
  have hbase1 : 1 - ((r * A : ℕ) : ℝ) / N ≤ 1 := by
    rw [sub_le_self_iff]; positivity
  calc (1 - ((r * A : ℕ) : ℝ) / N) ^ (r * A) * ∏ Z ∈ T, edgeProb n N #Z
      ≤ (1 - ((r * A : ℕ) : ℝ) / N) ^ t * ∏ Z ∈ T, ((N : ℝ) / n.choose 2) ^ #Z := by
        refine mul_le_mul (pow_le_pow_of_le_one hbase0 hbase1 htR) ?_
          (prod_nonneg fun Z _ => edgeProb_nonneg _ _ _) (pow_nonneg hbase0 _)
        exact Finset.prod_le_prod₀ (fun Z _ => edgeProb_nonneg _ _ _) fun Z _ => edgeProb_le h _
    _ = ((1 - ((r * A : ℕ) : ℝ) / N) * ((N : ℝ) / n.choose 2)) ^ t := by
        rw [prod_pow_eq_pow_sum, mul_pow]
    _ ≤ (((N : ℝ) - t) / n.choose 2) ^ t := by
        refine pow_le_pow_left₀ (mul_nonneg hbase0 (by positivity)) ?_ t
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [sub_mul, div_mul_cancel₀ _ hN0.ne', one_mul]
        have : (t : ℝ) ≤ ((r * A : ℕ) : ℝ) := by exact_mod_cast htR
        linarith
    _ ≤ edgeProb n N t := pow_le_edgeProb h (htR.trans hN.le)
    _ ≤ edgeProb n N #(T.biUnion id) := edgeProb_anti h card_biUnion_le

/-! ### The limits for `N ~ cn` -/

section limit

variable {c : ℝ} {N : ℕ → ℕ}

/-- `N(n) ~ cn` is at most `binom(n, 2)` from some point on. -/
theorem admissible_of_tendsto (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Admissible N := by
  have h1 : ∀ᶠ n : ℕ in atTop, (N n : ℝ) / n < c + 1 := hN.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * (c + 1) + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_gt_atTop 0] with n h1 h2 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn0] at h1
  have h3 : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two ℝ]
    nlinarith
  exact_mod_cast h3

/-- If `N(n) ~ cn` with `c > 0`, then `N(n)` tends to infinity. -/
theorem tendsto_atTop_of_tendsto (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) : Tendsto N atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (N n : ℝ) / n * n) atTop atTop :=
    hN.pos_mul_atTop hc tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (N n : ℝ)) atTop atTop := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact tendsto_natCast_atTop_iff.1 h2

/-- If `N(n) ~ cn`, then `n N(n) / binom(n, 2)` tends to `2c`. -/
theorem tendsto_mul_div_choose_two (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((N n : ℝ) / n.choose 2)) atTop (𝓝 (2 * c)) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  have h2 := (hN.const_mul 2).div h1 one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h3 : (1 : ℝ) < n := by exact_mod_cast hn
  have h4 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (n : ℝ) ≠ 0 := by linarith
  simp only [Pi.div_apply]
  rw [Nat.cast_choose_two ℝ]
  field_simp

private theorem tendsto_div_choose_two (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (N n : ℝ) / n.choose 2) atTop (𝓝 0) := by
  have h1 := (tendsto_mul_div_choose_two hN).mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The limit of the mean number of the cycles whose order belongs to `I`, by (3.8). -/
theorem tendsto_mean_of_orders (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (hI : ∀ k ∈ I, 3 ≤ k) :
    Tendsto (fun n => mean n (N n) fun G => ((∑ k ∈ I, cycleCount k G : ℕ) : ℝ)) atTop
      (𝓝 (∑ k ∈ I, (2 * c) ^ k / (2 * k))) := by
  have h1 : ∀ n, mean n (N n) (fun G => ((∑ k ∈ I, cycleCount k G : ℕ) : ℝ)) =
      ∑ k ∈ I, mean n (N n) fun G => (cycleCount k G : ℝ) := fun n => by
    push_cast
    exact mean_sum _ _
  simp only [h1]
  refine tendsto_finsetSum _ fun k hk => ?_
  have hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine isBigO_of_div_tendsto_nhds ?_ c hN
    filter_upwards [eventually_gt_atTop 0] with n hn h0
    exact absurd h0 (by exact_mod_cast hn.ne')
  have h2 := equation3_8 (hI k hk) (admissible_of_tendsto hN)
    (tendsto_atTop_of_tendsto hc hN) hO
  refine h2.symm.tendsto_nhds ?_
  refine Tendsto.div_const (Tendsto.pow ?_ k) _
  have := hN.const_mul 2
  simpa only [mul_div_assoc] using this

/-- The limit of the mean number of the cycles of order at most `A`, by (3.8). -/
theorem tendsto_mean_short (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (A : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => ((∑ k ∈ Icc 3 A, cycleCount k G : ℕ) : ℝ)) atTop
      (𝓝 (∑ k ∈ Icc 3 A, (2 * c) ^ k / (2 * k))) :=
  tendsto_mean_of_orders hc hN fun _ hk => (mem_Icc.1 hk).1

/-- For `N ~ cn` the `r`-th binomial moment of the number of the cycles whose order belongs to a
finite set `I` tends to `λ^r / r!`, with `λ = ∑_{k ∈ I} (2c)^k / 2k`. -/
theorem tendsto_mean_choose_of_orders (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (hI : ∀ k ∈ I, 3 ≤ k) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => ((∑ k ∈ I, cycleCount k G).choose r : ℝ)) atTop
      (𝓝 ((∑ k ∈ I, (2 * c) ^ k / (2 * k)) ^ r / r.factorial)) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, ∀ k ∈ I, k ≤ A := ⟨I.sup id, fun _ hk => le_sup (f := id) hk⟩
  have hadm := admissible_of_tendsto hN
  have hq := tendsto_div_choose_two hN
  have hnq := tendsto_mul_div_choose_two hN
  have h1 := tendsto_mean_of_orders hc hN hI
  simp only [mean_sum_cycleCount_of_orders _ _ hI] at h1
  -- the squares of the probabilities
  have h2 : Tendsto (fun n => ∑ Z ∈ cyclesOfOrders n I, edgeProb n (N n) #Z ^ 2) atTop (𝓝 0) := by
    have h3 := hq.mul h1
    rw [zero_mul] at h3
    refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun _ _ => sq_nonneg _) ?_ h3
    filter_upwards [hadm] with n hn
    rw [mul_sum]
    refine sum_le_sum fun Z hZ => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (edgeProb_nonneg _ _ _)
    have h4 : 1 ≤ #Z := by have := hI _ (mem_cyclesOfOrders.1 hZ).1; omega
    have := edgeProb_anti hn h4
    exact this.trans (by simpa using edgeProb_le hn 1)
  have h3 := tendsto_symSum (a := fun n (Z : Finset (Sym2 (Fin n))) => edgeProb n (N n) #Z)
    (fun n Z => edgeProb_nonneg _ _ _) (S := fun n => cyclesOfOrders n I) h1 h2 r
  -- the cycles with common edges
  have h4 : Tendsto (fun n : ℕ => ∑ v ∈ range (r * A + 1),
      2 ^ 2 ^ ((r * A + 1) * (r * A + 1)) * ((N n : ℝ) / n.choose 2) *
        (n * ((N n : ℝ) / n.choose 2)) ^ v) atTop (𝓝 (∑ v ∈ range (r * A + 1),
          2 ^ 2 ^ ((r * A + 1) * (r * A + 1)) * 0 * (2 * c) ^ v)) :=
    tendsto_finsetSum _ fun v _ => (hq.const_mul _).mul (hnq.pow v)
  simp only [mul_zero, zero_mul, sum_const_zero] at h4
  have h5 : Tendsto (fun n => (1 - ((r * A : ℕ) : ℝ) / N n) ^ (r * A)) atTop
      (𝓝 ((1 - 0) ^ (r * A))) := by
    refine Tendsto.pow (tendsto_const_nhds.sub ?_) _
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_of_tendsto hc hN))
  rw [sub_zero, one_pow] at h5
  have hlo := h5.mul h3
  have hup := h3.add h4
  rw [one_mul] at hlo
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hadm, (tendsto_atTop_of_tendsto hc hN).eventually_gt_atTop (r * A)] with n h h'
    exact le_mean_choose_of_orders h hI hA h'
  · filter_upwards [hadm] with n h
    exact mean_choose_of_orders_le h hI hA r

/-- **(5.7)** (`eq:5.7:moments`). For `N ~ cn` the `r`-th binomial moment of the number of the
cycles of order at most `A` tends to `λ^r / r!`, with `λ = ∑_{3 ≤ k ≤ A} (2c)^k / 2k`. -/
theorem tendsto_mean_choose_short (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (A r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => ((∑ k ∈ Icc 3 A, cycleCount k G).choose r : ℝ)) atTop
      (𝓝 ((∑ k ∈ Icc 3 A, (2 * c) ^ k / (2 * k)) ^ r / r.factorial)) :=
  tendsto_mean_choose_of_orders hc hN (fun _ hk => (mem_Icc.1 hk).1) r

end limit

end Erdos1960.ShortCycles
