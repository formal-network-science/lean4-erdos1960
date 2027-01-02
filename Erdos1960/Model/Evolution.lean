module

public import Erdos1960.Model.Prob
public import NetSciRandomGraphs.UniformGraph.Process

/-! # The evolution of a random graph

The paper's second description of `Γ_{n,N}`: the edges are chosen one after another, each among the
pairs that are not yet edges, all of them equally probable. The process is the uniform law on the
orders in which the `binom(n, 2)` pairs can be chosen; its graph after `N` steps is `Γ_{n,N}`. The
proofs are in the library NetSciRandomGraphs, whose definitions of the orders, of their graphs and
of the probability of an event have the same bodies as those of this paper. -/

@[expose] public section

namespace Erdos1960

open Finset NetSciRandomGraphs

variable {n N : ℕ}

theorem Order.graph_eq (σ : Order n) (N : ℕ) : σ.graph N = UniformGraph.Order.graph σ N := rfl

theorem probOrder_eq (n : ℕ) (A : Order n → Prop) :
    probOrder n A = UniformGraph.probOrder n A := rfl

/-! ### The pairs that are not yet edges -/

/-- The pairs that are not yet edges of `G`. -/
noncomputable abbrev newPairs (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  UniformGraph.newPairs G

theorem card_newPairs {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    #(newPairs G) = n.choose 2 - N :=
  UniformGraph.card_newPairs hG

theorem mem_newPairs_iff {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ newPairs G ↔ e ∈ pairs n ∧ e ∉ G.edgeSet :=
  UniformGraph.mem_newPairs_iff

/-! ### The steps -/

/-- The graph after `b` steps is the graph after `a` steps with the edges of the steps between. -/
theorem Order.graph_eq_sup (σ : Order n) {a b : ℕ} (h : a ≤ b) : σ.graph b = σ.graph a ⊔
    SimpleGraph.fromEdgeSet (UniformGraph.Order.between σ a b : Set (Sym2 (Fin n))) :=
  UniformGraph.Order.graph_eq_sup σ h

/-- **Introduction** (`process:step`). If `k` edges are fixed, each of the remaining
`binom(n, 2) - k` pairs has the same probability to be chosen as the next one. -/
theorem process_step (e : ℕ → Sym2 (Fin n)) {k : ℕ} (hk : k < n.choose 2)
    (he : ∀ i ≤ k, e i ∈ pairs n) (hinj : Set.InjOn e (Set.Iic k)) :
    probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val ≤ k → (σ i : Sym2 (Fin n)) = e i) =
      probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val < k → (σ i : Sym2 (Fin n)) = e i) /
        (n.choose 2 - k : ℕ) :=
  UniformGraph.probOrder_forall_le e hk he hinj

/-- If the graph after `N₁` steps and the set of the pairs of the steps from `N₁ + 1` to `N₂` are
`G` and `S`, all the pairs `(G, S)` are equally probable: a sum over the orders is a sum over these
pairs. -/
theorem sum_order_two_steps {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    (X : SimpleGraph (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    (∑ σ : Order n, X (σ.graph N₁) (UniformGraph.Order.between σ N₁ N₂)) /
        Fintype.card (Order n) =
      mean n N₁ fun G => (∑ S ∈ (newPairs G).powersetCard (N₂ - N₁), X G S) /
        #((newPairs G).powersetCard (N₂ - N₁)) :=
  UniformGraph.sum_order_two_steps h h₂ X

/-- **Introduction** (`process`). After `N` steps the graph of the evolution is the random graph
`Γ_{n,N}`. -/
theorem process (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N)) = prob n N A :=
  UniformGraph.probOrder_graph h A

/-- The graph of the evolution grows. -/
theorem Order.graph_mono (σ : Order n) : Monotone σ.graph := UniformGraph.Order.graph_mono σ

/-! ### The calculus of probabilities in the evolution -/

theorem probOrder_nonneg (A : Order n → Prop) : 0 ≤ probOrder n A :=
  UniformGraph.probOrder_nonneg A

theorem probOrder_le_one (A : Order n → Prop) : probOrder n A ≤ 1 :=
  UniformGraph.probOrder_le_one A

theorem probOrder_mono {A B : Order n → Prop} (h : ∀ σ, A σ → B σ) :
    probOrder n A ≤ probOrder n B :=
  UniformGraph.probOrder_mono h

theorem probOrder_not (A : Order n → Prop) :
    probOrder n (fun σ => ¬ A σ) = 1 - probOrder n A :=
  UniformGraph.probOrder_not A

theorem probOrder_or_le (A B : Order n → Prop) :
    probOrder n (fun σ => A σ ∨ B σ) ≤ probOrder n A + probOrder n B :=
  UniformGraph.probOrder_or_le A B

/-- A property that more edges cannot destroy has a probability that increases with `N`. -/
theorem prob_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {A : SimpleGraph (Fin n) → Prop} (hA : ∀ G H, G ≤ H → A G → A H) :
    prob n N₁ A ≤ prob n N₂ A :=
  UniformGraph.prob_mono_edges h h₂ hA

/-- A number that more edges do not lower has a mean value that increases with `N`. -/
theorem mean_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {X : SimpleGraph (Fin n) → ℝ} (hX : ∀ G H, G ≤ H → X G ≤ X H) :
    mean n N₁ X ≤ mean n N₂ X :=
  UniformGraph.mean_mono_edges h h₂ hX

/-! ### New edges

When the graph after `N₁` steps is known, the edges of the steps from `N₁ + 1` to `N₂` are a set of
`N₂ - N₁` pairs among those that are not yet edges, and all these sets are equally probable. -/

open Classical in
/-- The probability, when `G` is the graph after some steps, that the set `S` of the next `s` edges
has the property `B`. -/
noncomputable def probNew (s : ℕ) (G : SimpleGraph (Fin n))
    (B : Finset (Sym2 (Fin n)) → Prop) : ℝ :=
  (#{S ∈ (newPairs G).powersetCard s | B S} : ℝ) /
    #((newPairs G).powersetCard s)

/-- The joint law of the graphs after `N₁` and after `N₂` steps. -/
theorem probOrder_two_steps {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    (A : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N₁) (σ.graph N₂)) = mean n N₁ fun G =>
      probNew (N₂ - N₁) G fun S => A G (G ⊔ SimpleGraph.fromEdgeSet S) := by
  classical
  have := sum_order_two_steps h h₂ fun G S =>
    if A G (G ⊔ SimpleGraph.fromEdgeSet S) then 1 else 0
  simp only [sum_boole, ← Order.graph_eq_sup _ h] at this
  rw [probOrder, this]
  rfl

theorem probNew_nonneg (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop) :
    0 ≤ probNew s G B := by
  unfold probNew; positivity

theorem probNew_le_one (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop) :
    probNew s G B ≤ 1 := by
  classical
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem probNew_mono {s : ℕ} {G : SimpleGraph (Fin n)} {B C : Finset (Sym2 (Fin n)) → Prop}
    (h : ∀ S : Finset (Sym2 (Fin n)), #S = s → S ⊆ newPairs G → B S → C S) :
    probNew s G B ≤ probNew s G C := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun S hS => by
    rw [mem_filter, mem_powersetCard] at hS ⊢
    exact ⟨hS.1, h S hS.1.2 hS.1.1 hS.2⟩

theorem probNew_exists_le {ι : Type*} (t : Finset ι) (s : ℕ) (G : SimpleGraph (Fin n))
    (B : ι → Finset (Sym2 (Fin n)) → Prop) :
    probNew s G (fun S => ∃ i ∈ t, B i S) ≤ ∑ i ∈ t, probNew s G (B i) := by
  classical
  simp only [probNew]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : {S ∈ (newPairs G).powersetCard s | ∃ i ∈ t, B i S} =
      t.biUnion fun i => {S ∈ (newPairs G).powersetCard s | B i S} := by
    ext S
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨h, i, hi, hB⟩ => ⟨i, hi, h, hB⟩, fun ⟨i, hi, h, hB⟩ => ⟨h, i, hi, hB⟩⟩
  rw [this]
  exact_mod_cast card_biUnion_le

/-- `binom(q - p, s) q^s ≤ binom(q, s) (q - p)^s`. -/
theorem choose_sub_mul_pow_le {p q : ℕ} (hpq : p ≤ q) (s : ℕ) :
    (q - p).choose s * q ^ s ≤ q.choose s * (q - p) ^ s := by
  have h : (q - p).descFactorial s * q ^ s ≤ q.descFactorial s * (q - p) ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : (q - p - s) * q ≤ (q - s) * (q - p) := by
        rcases le_or_gt (q - p) s with hs | hs
        · simp [Nat.sub_eq_zero_of_le hs]
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hs
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpq
          have e1 : p + u - p = u := by omega
          rw [e1] at hr ⊢
          have e2 : u - s = r + 1 := by omega
          have e3 : p + u - s = p + r + 1 := by omega
          rw [e2, e3]
          nlinarith [Nat.zero_le (p * s)]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc (q - p - s) * (q - p).descFactorial s * (q ^ s * q)
          = ((q - p - s) * q) * ((q - p).descFactorial s * q ^ s) := by ring
        _ ≤ ((q - s) * (q - p)) * (q.descFactorial s * (q - p) ^ s) := Nat.mul_le_mul h1 ih
        _ = (q - s) * q.descFactorial s * ((q - p) ^ s * (q - p)) := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h s.factorial_pos

/-- The probability that none of the next `s` edges is in a given set `P` of pairs that are not yet
edges is at most `e^{-s |P| / binom(n, 2)}`. -/
theorem probNew_disjoint_le {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (hP : P ⊆ newPairs G) (s : ℕ) :
    probNew s G (fun S => Disjoint S P) ≤ Real.exp (-(s * #P / n.choose 2 : ℝ)) := by
  classical
  have hset : {S ∈ (newPairs G).powersetCard s | Disjoint S P} =
      (newPairs G \ P).powersetCard s := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  have hcard : probNew s G (fun S => Disjoint S P) =
      ((#(newPairs G) - #P).choose s : ℝ) / (#(newPairs G)).choose s := by
    rw [probNew, card_powersetCard, ← card_sdiff_of_subset hP,
      ← card_powersetCard s (newPairs G \ P), ← hset]
    congr!
  rw [hcard]
  set q := #(newPairs G)
  have hpq : #P ≤ q := card_le_card hP
  have hqn : q ≤ n.choose 2 := by
    rw [← card_pairs]; exact card_le_card fun e he => (mem_newPairs_iff.1 he).1
  rcases Nat.eq_zero_or_pos (q.choose s) with h0 | h0
  · rw [h0]; simpa using Real.exp_nonneg _
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hP0 : #P = 0 := by omega
    have : ((q - #P).choose s : ℝ) / q.choose s = 1 := by
      rw [hP0, Nat.sub_zero, div_self]; exact_mod_cast h0.ne'
    rw [this, hP0]; simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((q - #P).choose s : ℝ) / q.choose s ≤ (((q - #P : ℕ) : ℝ) / q) ^ s := by
    rw [div_pow, div_le_div_iff₀ (by exact_mod_cast h0) (by positivity), mul_comm (_ ^ s)]
    exact_mod_cast choose_sub_mul_pow_le hpq s
  have h2 : (((q - #P : ℕ) : ℝ) / q) ≤ Real.exp (-(#P / n.choose 2 : ℝ)) := by
    have h3 : ((q - #P : ℕ) : ℝ) / q = 1 - #P / q := by
      rw [Nat.cast_sub hpq]; field_simp
    have h4 : (#P : ℝ) / n.choose 2 ≤ #P / q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq' (by exact_mod_cast hqn)
    have h5 := Real.add_one_le_exp (-(#P / n.choose 2 : ℝ))
    linarith
  calc ((q - #P).choose s : ℝ) / q.choose s ≤ (((q - #P : ℕ) : ℝ) / q) ^ s := h1
    _ ≤ Real.exp (-(#P / n.choose 2 : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) h2 s
    _ = Real.exp (-(s * #P / n.choose 2 : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The probability that the next `s` edges contain a given set `T` of pairs is at most
`(s / (binom(n, 2) - N))^{|T|}`, where `N` is the number of edges of `G`. -/
theorem probNew_subset_le {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) {s : ℕ}
    (hs : N + s ≤ n.choose 2) (T : Finset (Sym2 (Fin n))) :
    probNew s G (fun S => T ⊆ S) ≤ ((s : ℝ) / (n.choose 2 - N)) ^ #T := by
  classical
  have hq := card_newPairs hG
  have hNM : (N : ℝ) ≤ n.choose 2 := by exact_mod_cast (Nat.le_add_right N s).trans hs
  have hcast : ((n.choose 2 - N : ℕ) : ℝ) = n.choose 2 - N :=
    Nat.cast_sub ((Nat.le_add_right N s).trans hs)
  have h0 : 0 ≤ ((s : ℝ) / (n.choose 2 - N)) ^ #T :=
    pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) _
  by_cases hT : T ⊆ newPairs G ∧ #T ≤ s
  · obtain ⟨hT, hTs⟩ := hT
    have hcard : #{S ∈ (newPairs G).powersetCard s | T ⊆ S} =
        (n.choose 2 - N - #T).choose (s - #T) := by
      rw [← hq, ← card_sdiff_of_subset hT, ← card_powersetCard]
      refine card_nbij' (fun S => S \ T) (fun U => U ∪ T) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
        simp only [mem_coe, mem_powersetCard]
        exact ⟨sdiff_subset_sdiff hS.1.1 subset_rfl, by
          rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
      · intro U hU
        simp only [mem_coe, mem_powersetCard, subset_sdiff] at hU
        simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
        refine ⟨⟨union_subset hU.1.1 hT, ?_⟩, subset_union_right⟩
        rw [card_union_of_disjoint hU.1.2, hU.2]; omega
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq] at hS
        exact sdiff_union_of_subset hS.2
      · intro U hU
        simp only [mem_coe, mem_powersetCard, subset_sdiff] at hU
        exact union_sdiff_cancel_right hU.1.2
    have hprob : probNew s G (fun S => T ⊆ S) =
        ((n.choose 2 - N - #T).choose (s - #T) : ℝ) / (n.choose 2 - N).choose s := by
      rw [probNew, card_powersetCard, hq, ← hcard]
      congr!
    rw [hprob, ← hcast]
    exact choose_sub_div_choose_le (by omega) hTs
  · have : probNew s G (fun S => T ⊆ S) = 0 := by
      refine le_antisymm ?_ (probNew_nonneg _ _ _)
      refine (probNew_mono (C := fun _ => False) fun S hSc hS hTS =>
        hT ⟨hTS.trans hS, (card_le_card hTS).trans hSc.le⟩).trans (le_of_eq ?_)
      simp [probNew]
    rw [this]; exact h0

end Erdos1960
